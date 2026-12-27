/*
 * ak3223_v100.c —— 好记星 V100（安凯 Anyka AK3223 / ARM926EJ-S）机器模型
 *
 * 设计原则（对标 bbk9588-emulator）：
 *   模拟器只负责"硬件"，固件负责"软件"。不 patch 固件、不 hook 固件函数、
 *   不替换任何一条指令。固件想读 NAND 就读 NAND，想看寄存器就看寄存器。
 *
 * 现有设备模型（逐步补全中）：
 *   0x00000000-0x03FFFFFF  低区 RAM 64MB（DMA / 媒体缓冲 / 应用）
 *   0x20000000-0x2000FFFF  系统控制、中断、DMA、音频等（暂用 unimp 占位）
 *   0x20010000              LCD 控制器（寄存器堆 + 状态位）
 *   0x20060000              UART（真 chardev 输出）
 *   0x20088000              NAND 控制器（芯片 ID + 状态位）
 *   0x20090000              GPIO / 时钟门控
 *   0x200D0000              RTC
 *   0x30000000-0x33FFFFFF  系统 RAM 64MB（固件本体、堆、栈）
 *
 * 启动：固件镜像整块装到 0x30000000，复位后 PC = 0x30000024
 *      （镜像 0x20 起是异常向量表，0x24 是 reset 分支）。
 */
#include "qemu/osdep.h"
#include <unistd.h>
#include <sys/stat.h>

static uint64_t ak_nand_pages, ak_nand_bytes;  /* NAND 读计数：pages=页数 bytes=字节数 */
#ifndef _WIN32
#include <sys/mman.h>   /* 仅诊断窗口用；MinGW 没有这个头，Windows 版跳过该诊断 */
#endif
#include <fcntl.h>
#include "qemu/units.h"
#include "qapi/error.h"
#include "qemu/error-report.h"
#include "qemu/log.h"   /* 仅诊断：运行时切换 exec 轨迹 */
#include "hw/core/boards.h"
#include "hw/arm/machines-qom.h"
#include "hw/core/sysbus.h"
#include "hw/misc/unimp.h"
#include "hw/char/serial.h"
#include "hw/core/loader.h"
#include "system/address-spaces.h"
#include "exec/cpu-common.h"
#include "system/system.h"
#include "system/reset.h"
#include "chardev/char-fe.h"
#include "hw/core/cpu.h"
#include "target/arm/cpu.h"
#include "qemu/timer.h"
#include "hw/core/irq.h"
#include "qemu/units.h"


/* 性能（续五十一）：getenv 在热路径上被调得太频繁（GPIO/触摸/中断挂起字/NAND
   轮询里每读一次寄存器几乎都要查环境）。环境变量在进程生命周期里不会变，
   这里按"名字字符串地址"做一次性缓存：同一字面量第二次起只比一次指针。
   未命中直接回落 getenv，语义完全一致。 */
static const char *ak_env(const char *name)
{
    static const char *kn[256];
    static const char *kv[256];
    static int n;
    int i;
    for (i = 0; i < n; i++) {
        if (kn[i] == name) return kv[i];
    }
    {
        const char *v = getenv(name);
        if (n < 256) { kn[n] = name; kv[n] = v; n++; }
        return v;
    }
}

#define TYPE_AK3223_V100_MACHINE MACHINE_TYPE_NAME("ak3223-v100")
OBJECT_DECLARE_SIMPLE_TYPE(Ak3223V100State, AK3223_V100_MACHINE)

#define AK_LOW_RAM_BASE   0x00000000ULL
#define AK_LOW_RAM_SIZE   (64 * MiB)
#define AK_SYS_RAM_BASE   0x30000000ULL
#define AK_SYS_RAM_SIZE   (64 * MiB)
#define AK_PERIPH_BASE    0x20000000ULL
#define AK_PERIPH_SIZE    (1 * MiB)

#define AK_UART_BASE      0x20060000ULL
#define AK_LCD_BASE       0x20010000ULL
#define AK_NAND_BASE      0x20088000ULL
#define AK_KB_BASE        0x20087000ULL
static void ak_kb_install_stub(void);
#define AK_GPIO_BASE      0x20090000ULL
#define AK_RTC_BASE       0x200D0000ULL

#define AK_IMAGE_LOAD     0x30000000ULL
#define AK_IMAGE_ENTRY    0x30000024ULL

/* ---------------- 通用寄存器堆（大部分外设先按"能读能写"处理） --------- */
typedef struct AkRegFile {
    uint32_t regs[0x400];
} AkRegFile;

static uint64_t ak_reg_read(void *opaque, hwaddr off, unsigned size)
{
    AkRegFile *s = opaque;
    uint32_t v = 0;

    if (off + size <= sizeof(s->regs)) {
        memcpy(&v, (uint8_t *)s->regs + off, size);
    }
    switch (size) {
    case 1: return v & 0xff;
    case 2: return v & 0xffff;
    default: return v;
    }
}

static void ak_reg_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    AkRegFile *s = opaque;

    if (off + size <= sizeof(s->regs)) {
        memcpy((uint8_t *)s->regs + off, &val, size);
    }
}

/* ---- 帧缓冲基址 ----------------------------------------------------------
 * 不同版本固件把帧缓冲放在不同地址：6.1 = 0x3068B9B0，4.0 = 0x302D06E8。
 * 两者都是把基址写进 LCD 的 +0x18 寄存器，所以这里以固件写的值为准，
 * 只有它不在系统 RAM 内（还没被写过）时才回落到 6.1 的固定地址。
 * 这样截图/FBDUMP/校准扫描对两个版本都读对地方，不去猜。 */
static void *ak_lcd_reg_p;
/* 双缓冲：固件把"下一帧要画的目标页"写进 +0x18，写 +0x04 bit0=1 时提交。
 * 提交之后它立刻把 +0x18 预置成另一页，所以直接读 +0x18 拿到的是"还没画的那页"（全黑）。
 * 面板真正显示的是"最后一次提交时 +0x18 的值"，这里记下来。 */
static uint64_t ak_lcd_disp_base;
static uint64_t ak_lcd_fb_base(void)
{
    uint32_t v = ak_lcd_reg_p ? (uint32_t)ak_reg_read(ak_lcd_reg_p, 0x18, 4) : 0;

    /* 有提交记录就用提交页（面板实际显示的内容），没有才用 +0x18（未提交的绘制目标）。 */
    if (ak_lcd_disp_base)
        v = (uint32_t)ak_lcd_disp_base;


    if ((uint64_t)v >= AK_SYS_RAM_BASE &&
        (uint64_t)v + 320u * 240u * 3u <= AK_SYS_RAM_BASE + AK_SYS_RAM_SIZE)
        return v;
    return 0x3068B9B0ULL;
}

/* ---- 双缓冲合成 ----------------------------------------------------------
 * 固件把"下一帧目标页"写进 +0x18 并在两页之间来回切。实际观测量到的分工是：
 * 一页始终是"完整画面"（整页重绘的结果），另一页只画了很小的增量（状态栏/局部），
 * 其余是干净的 0（全黑）。真机是两层叠加显示，模型若只取 +0x18 指向的那页，
 * 切页后的画面就会整片发黑（6.1 关窗后只补一部分、4.0 切 tab 全黑都是这个）。
 * 这里把两页记下来，截图时做"非零像素覆盖"合成，等价于真机的叠加效果。 */
static uint64_t ak_fb_pages[2];
static int ak_fb_npages;

static int ak_fb_is_ram(uint64_t a)
{
    return a >= AK_SYS_RAM_BASE &&
           a + (uint64_t)320 * 240 * 3 <= AK_SYS_RAM_BASE + AK_SYS_RAM_SIZE;
}

static void ak_fb_track_page(uint64_t v)
{
    if (!ak_fb_is_ram(v))
        return;
    if (ak_fb_npages > 0 && ak_fb_pages[0] == v)
        return;
    if (ak_fb_npages > 1 && ak_fb_pages[1] == v) {
        uint64_t t = ak_fb_pages[0];
        ak_fb_pages[0] = ak_fb_pages[1];
        ak_fb_pages[1] = t;
        return;
    }
    if (ak_fb_npages < 2)
        ak_fb_pages[ak_fb_npages++] = v;
    else {
        ak_fb_pages[0] = ak_fb_pages[1];
        ak_fb_pages[1] = v;
    }
}

/* 性能测量：HJX_SHOTSTAT=1 时累计"快照/落盘"耗时，进程退出打印 */
static int64_t ak_shot_t_snap, ak_shot_t_write;
static int ak_shot_n;

static void ak_fb_snapshot(uint8_t *dst)
{
    /* 两个帧缓冲页：一页是"完整画面"，另一页只画了增量（状态栏/局部层）。
     * 之前按"非零覆盖合成"会让局部层的过期内容盖住完整页（校准页被旧的应用画面
     * 顶掉、工具页变黑），改成"非零像素多的那一页才是要显示的画面"：
     * 校准页(全蓝)非零 76800 > 旧应用页 73906 → 取校准页；
     * 工具页 74210 > 状态栏层 5037 → 取工具页。规则单一、可解释。 */
    static uint8_t other[320 * 240 * 3];
    uint64_t base = ak_lcd_fb_base();
    int i;

    cpu_physical_memory_read(base, dst, 320 * 240 * 3);
    if (ak_fb_npages == 2) {
        uint64_t o = (ak_fb_pages[0] == base) ? ak_fb_pages[1] : ak_fb_pages[0];
        if (o != base && ak_fb_is_ram(o)) {
            unsigned n0 = 0, n1 = 0;
            cpu_physical_memory_read(o, other, sizeof(other));
            for (i = 0; i < 320 * 240 * 3; i += 3) {
                if (dst[i] | dst[i + 1] | dst[i + 2]) n0++;
                if (other[i] | other[i + 1] | other[i + 2]) n1++;
            }
            /* 只有"另一页非零像素明显更多"才替换（1.15 倍）：两页数值接近时（桌面 7 万 vs
             * 校准页残影 76851）来回翻会造成整屏闪跳。真机的分工是"当前提交页=完整画面，
             * 另一页只有局部增量"，差距是几十倍，1.15 倍足够区分。 */
            int take = (unsigned long long)n1 * 100u > (unsigned long long)n0 * 115u;
            if (ak_env("HJX_FBTRACE"))
                fprintf(stderr, "[fb] base=%08llx n0=%u n1=%u -> %s\n",
                        (unsigned long long)base, n0, n1, take ? "另一页" : "基址页");
            if (take)
                memcpy(dst, other, sizeof(other));
        }
    }
}

static unsigned ak_ticks_now(void);   /* 定义在 INTC 段，供键盘注入取当前节拍 */
/* ---- 实时控制通道（HJX_CTL=<命令文件>）：外部脚本写一行命令，模型在节拍里读取执行 ----
 *  tap X Y   —— 把触摸原始坐标设为 (X,Y) 并产生一次短按（约 60 个节拍）
 *  key PIN   —— 按一下指定引脚（约 20 个节拍）
 *  shot      —— 立刻把帧缓冲落盘到 HJX_CTLOUT/now.raw
 * 每条命令执行后自动 put_shot 一次，并写 HJX_CTLOUT/now.ok，供外部脚本轮询。 */
/* 诊断辅助：当前 PC/LR（HJX_TSTRACE 用，只读寄存器，不改任何硬件语义） */
static unsigned ak_cur_pc(void)
{
    if (!first_cpu) return 0u;
    return (unsigned)((CPUARMState *)cpu_env(first_cpu))->regs[15];
}
static unsigned ak_cur_lr(void)
{
    if (!first_cpu) return 0u;
    return (unsigned)((CPUARMState *)cpu_env(first_cpu))->regs[14];
}

static int ak_ctl_pen_ticks = 0;
static unsigned ak_ctl_keypin = 0xffffffffu;
static int ak_ctl_key_ticks = 0;
/* 按住不放语义：keyp 拉低引脚直到 keyr，对应真机方向键"按住连按" */
static int ak_ctl_key_hold = 0;
/* 按键最短按住时间（真机手指按下就是几十毫秒，固件按真实时间去抖）。
 * 前端一次"点击"可能把 keyp/keyr 发得相隔不到 1ms，固件一次都没采样到，表现就是
 * "点了没反应"。这里按住时长用虚拟时钟兜底：keyr 只登记"想松手"，引脚到点才真抬起。 */
static int64_t ak_key_press_ns = 0;     /* 本次按下的时刻 */
static int64_t ak_key_low_until_ns = 0; /* 引脚至少保持到这一刻 */
static int ak_key_min_ms(void)
{
    static int v = -1;
    if (v < 0) {
        const char *e = g_getenv("HJX_KEYMIN_MS");
        v = (e && *e) ? atoi(e) : 120;
        if (v < 0) v = 0;
    }
    return v;
}
/* 运行时"长按电源键"：ctl 命令 pwkey <ms> 让 bank0 +0x00C bit11 在这段时间内读高（按下）。
 * 真机上长按电源键会走正常关机流程（固件自行 save configure），用于验证"校准是否在关机时落盘"。 */
static unsigned ak_ctl_pw_until = 0;
static int ak_ctl_pw_hold = 0;      /* ctl pwdown/pwup：电源键按住不放（真机长按开关机） */
/* 拖动（用于在标签栏上做"划动"）：x1,y1 → x2,y2，分 n 步走 */
static int ak_ctl_dx1, ak_ctl_dy1, ak_ctl_dx2, ak_ctl_dy2;
static int ak_ctl_dtot = 0, ak_ctl_ddone = 0;
/* HJX_TOUCH=auto 的"停手"标志：一旦屏幕不再是纯蓝底+单个白十字（即已进入 UI），
 * 就不再伪造笔按下，避免自动点按把界面点乱。 */
static int ak_ts_suppress;
static uint32_t ak_cpu_pc(void);      /* 定义在 INTC 段 */
static unsigned ak_ram8(uint32_t a);  /* 诊断用：读 guest 内存一字节 */

/* GPIO 有外部引脚语义：+0x10C 是引脚状态字，固件在 bit19 上空转等“就绪”。
 * 真机该位由板上外接芯片保持为 1，这里按引脚输入建模（不是改返回值语义造假）。 */
/* ---- HJX_TOUCH=auto 的扫描助手：找出当前帧缓冲里"白色十字"的 bbox 中心 ----
 * 校准界面是纯蓝底 + 单个白十字（51 像素）；一旦白像素数远超 51，说明已经进 UI，
 * 置 ak_ts_suppress 让笔不再按下，避免自动点按把界面点乱。 */
static int ak_ts_tx = -1, ak_ts_ty = -1;
static unsigned ak_ts_last_pid = 0xffffffffu;
static unsigned ak_ts_first_pid = 0;
static int ak_ts_ui_taps = 0;      /* 进 UI 之后已经点了几下（HJX_UI_TAPS 用来限制） */
static int ak_ts_pen_state = 0;
static int ak_shot_pending = 0;
static int ak_ctl_pen_hold = 0;
/* 按命令开关的全量 NAND 写日志：ctl 里发 "nlog 1"/"nlog 0"，用来精确覆盖一次写事务 */
static int ak_nlog = 0;
/* 真机点按语义（用户实测）：落笔只产生"按下态"（按钮变色/凹陷），
 * 真正的功能在抬笔时提交。所以一次点按不能按固定时长抬笔，必须等到
 * 固件真的把"按下"采样走（X 轴 ADC 读满一轮 = 4 次）并且界面已经重绘，
 * 才抬笔；否则就是"按了没反应"。 */
static int ak_ctl_pen_elapsed = 0;   /* 本次点按已按住的节拍数 */
static int ak_ctl_pen_min = 0;       /* 最短按住节拍（按 60ms 折算） */
static int ak_ctl_pen_samples = 0;   /* 按下期间固件读 X(0x50) 的次数 */
static unsigned g_ak_row_last;
static int ak_mkey_hold = 0, ak_mkey_consumed = 0;
static unsigned ak_mkey_gone_at = 0;
static int ak_ctl_mkey = -1, ak_ctl_mkey_ticks = 0, ak_ctl_mkey_t0 = 0;
static int ak_ctl_mkey_down = 0;   /* 1=真按住（mkeydown/mkeyup），0=一次性脉冲 */
#define ak_row_last g_ak_row_last
static uint32_t ak_rtc_epoch = 315532800;   /* 1980-01-01，可运行时改 */
static int ak_rtc_bcd;
static uint32_t ak_rtc_fixed = 0xffffffffu;  /* 固定返回的秒数（探格式用） */
extern uint32_t ak_rtc_set;
static long ak_tz_off(void);
static int ak_kb_code = 0xff, ak_kb_ticks = 0;   /* 键源设备：固件取键函数被改写成从这里读 */
static int ak_wkey_code = -1;
static int ak_vk_code = -1;   /* 直接投递到事件循环的键码槽 0x302a1f50 */              /* 待投递的窗口消息键码（0x100 消息） */
static unsigned ak_wkey_win = 0x307b9250; /* 目标窗口：桌面窗口 */   /* 运行时注入矩阵键（0..5） */   /* 1 = 笔一直按在屏幕上（鼠标左键按住不放） */

static void ak_ts_scan_calib(void)
{
    static uint8_t ab[320 * 240 * 3];
    int minx = 999, miny = 999, maxx = -1, maxy = -1, wcount = 0, x, y;
    ak_fb_snapshot(ab);
    for (y = 0; y < 320; y++) {
        for (x = 0; x < 240; x++) {
            const uint8_t *pp = ab + (y * 240 + x) * 3;
            if (pp[0] > 200 && pp[1] > 200 && pp[2] > 200) {
                wcount++;
                if (x < minx) minx = x;
                if (x > maxx) maxx = x;
                if (y < miny) miny = y;
                if (y > maxy) maxy = y;
            }
        }
    }
    {
        /* 连续两次扫到"非校准画面"才认定进 UI：避免绘制中间态的一次瞬时帧误判 */
        static int ui_hits;
        if (wcount > 3000) {
            if (++ui_hits >= 1) {
                if (!ak_ts_suppress) ak_ts_first_pid = ak_ts_last_pid;
                ak_ts_suppress = 1;
            }
        } else {
            ui_hits = 0;
            ak_ts_suppress = 0;
        }
    }
    /* 续七十七：只有"还在校准"（画面是蓝底白十字）时才让十字搜索改写触点坐标。
     * 一旦进了 UI，满屏白色块的质心会被当成十字（实测 119,158），把前端/ctl
     * 下发的真实落点每拍覆盖掉 —— 表现就是"点哪儿都落在同一点、界面没反应"。 */
    if (maxx >= 0 && !ak_ts_suppress &&
        !(ak_ctl_pen_hold || ak_ctl_pen_ticks > 0))
        { ak_ts_tx = (minx + maxx) / 2; ak_ts_ty = (miny + maxy) / 2; }
    fprintf(stderr, "[tsauto] white=%d cross=(%d,%d) suppress=%d\n",
            wcount, ak_ts_tx, ak_ts_ty, ak_ts_suppress);
}

static FILE *ak_gpio_fp;
static void ak_gpio_log(const char *op, hwaddr off, uint64_t val, unsigned size)
{
    if (!ak_gpio_fp) {
        const char *f = ak_env("HJX_GPIOLOG");
        if (!f || !*f) return;
        ak_gpio_fp = fopen(f, "w");
        if (!ak_gpio_fp) return;
    }
    {
        CPUState *cs = qemu_get_cpu(0);
        unsigned lr = cs ? (unsigned)((CPUARMState *)cpu_env(cs))->regs[14] : 0;
        fprintf(ak_gpio_fp, "%s %03x %08x sz=%u pc=%08x lr=%08x\n", op, (unsigned)off,
                (unsigned)val, size, (unsigned)ak_cpu_pc(), lr);
    }
    fflush(ak_gpio_fp);
}

static unsigned long long ak_hphase;
static FILE *ak_pin_fp;
/* USB 线是否插在电脑上（ctl usb 1/0）：真机上就是 VBUS/D+ 检测脚 bank0 +0x00C bit11 的电平 */
static int ak_usb_conn;
static unsigned long long ak_pin11_hits;
static uint64_t ak_gpio_read(void *opaque, hwaddr off, unsigned size)
{
    {
        CPUState *cs1 = qemu_get_cpu(0);
        if (cs1 && ak_cpu_pc() == 0x3015bb28 &&
            ((uint32_t)((CPUARMState *)cpu_env(cs1))->regs[1] & 0xffffu) == 11u)
            ak_pin11_hits++;
    }
    {
        CPUState *cs0 = qemu_get_cpu(0);
        unsigned pc0 = cs0 ? (unsigned)ak_cpu_pc() : 0;
        if (pc0 == 0x3015bb28 || pc0 == 0x3015bb38) {
            if (!ak_pin_fp) {
                const char *pf = getenv("HJX_PINLOG");
                if (pf && *pf) ak_pin_fp = fopen(pf, "w");
                if (!ak_pin_fp) ak_pin_fp = fopen("/dev/null", "w");
            }
            if (ak_pin_fp) {
                uint32_t pin = cs0 ? (uint32_t)((CPUARMState *)cpu_env(cs0))->regs[1] : 0xffffffff;
                if (pin == 11) ak_pin11_hits++;
                fprintf(ak_pin_fp, "%u %08x\n", pin, (unsigned)(off & 0xfff));
                fflush(ak_pin_fp);
            }
        }
    }
    uint64_t v = ak_reg_read(opaque, off, size);
    /* 按键/滚轮引脚（+0x10C bit10..15，低有效）的空闲态必须是"松开=1"。
     * 这里是所有 +0x10C 处理的入口，先给默认值，后面的按键注入再 &= ~ 拉低有效。
     * （之前这行写在函数末尾，会把刚按下的键又置高，导致虚拟键全部无效。）*/
    if ((off & 0xfff) == 0x10c && size == 4
        && !(ak_env("HJX_PINIDLE") && ak_env("HJX_PINIDLE")[0] == '0'))
        v |= 0xFC00;
    const char *q = ak_env("HJX_GPIO_PIN");
    /* 默认不注入：实测引脚 0x33 是“写 0 后读回应为 0”的回路自检，
     * 强制置 1 会被判为异常并走 0x3015BAE4 的掉电时序。需要时 HJX_GPIO_PIN=1 打开。 */
    if ((off & 0xfff) == 0x10c && size == 4 && q && *q == '1')
        v |= (1u << 19);
    /* ---- 电源/供电检测脚（bank0 +0x00C bit10 = 引脚 0x0A）----
     * 实证（续八十二）：这一位读到 0 时，固件的电源模块会在开机约 8s 判"电压低"，
     * 打印 " SysLowerPowerCallBack / Voltage Lower"，随即走 SysAutoTurnOff 自动关机
     * （关背光 → 锁窗口 → System Power Off）。表面症状就是"九宫格画完画面不再刷新、
     * 点按全无反应、过一会像死机"——不是消息队列坏了，也不是部署问题。
     * 真机调试时设备插着 USB（USB 供电），该板级引脚为高电平；这里按引脚输入建模，
     * 默认置高。HJX_PWRDET=0 可关掉，用于模拟"纯电池"状态做反向验证。 */
    if ((off & 0xfff) == 0x00c && size == 4) {
        const char *pd = ak_env("HJX_PWRDET");
        int hi = !(pd && *pd == '0');
        /* 诊断用时序开关（不改默认语义）：HJX_PWRDET_AT=<ms> 之前读低、之后读高；
         * HJX_PWRDET_MS=<ms> 之前读高、之后读低。用于 A/B 该脚电平对固件分支的影响。 */
        {
            const char *at = ak_env("HJX_PWRDET_AT");
            const char *ms = ak_env("HJX_PWRDET_MS");
            unsigned long nowms = (unsigned long)ak_ticks_now() * 10ul;
            if (at && *at && nowms < strtoul(at, NULL, 0)) hi = 0;
            if (ms && *ms && nowms >= strtoul(ms, NULL, 0)) hi = 0;
        }
        if (hi) v |= (1u << 10);
        if (ak_usb_conn) v |= (1u << 11);   /* USB 线插在电脑上：检测脚为高 */
    }
    {   /* 引脚 0x0B（bank0 bit11）：0x30069650 这个取引脚函数在 0x3009D538 处是“等到它变高才继续”，
         * 即真机上该脚在启动过程中必为高（否则任何机器都起不来）→ 按板级引脚输入默认置高。
         * HJX_GPIO_PIN2=0 可关掉，用于反向验证。 */
        const char *qi = ak_env("HJX_GPIO_IN");
    if ((off & 0xfff) == 0x00c && size == 4 && qi && *qi)
        v |= (uint32_t)strtoul(qi, NULL, 0);
    const char *q2 = ak_env("HJX_GPIO_PIN2");
        if ((off & 0xfff) == 0x00c && size == 4 && !(q2 && *q2 == '0')) {
            /* 4.0 实测：0x3009F434 是个"等引脚 0x0B 变高 → 再去等它变低"的开机键等待环。
             * 真机上开关机键按一下就松开，这里必须给"脉冲"而不是常高：
             * 常高会一直卡在释放等待，常低会卡在按下等待（黑屏的真正原因）。
             * HJX_PWRPULSE=毫秒（默认 800）控制"按住"时长。 */
            const char *pp = ak_env("HJX_PWRPULSE");
            unsigned long pw = pp ? strtoul(pp, NULL, 0) : 800UL;
            if ((unsigned long)(ak_hphase * 10) < pw)
                v |= (1u << 11);
            if (ak_ctl_pw_hold || (ak_ctl_pw_until && ak_ticks_now() < ak_ctl_pw_until))
                v |= (1u << 11);
        }
    }
    /* ---- 键盘扫描引脚（bank0 +0x0C 读、+0x10 行驱动）----
     * 固件 0x3014E860 的扫描法：行线在 +0x10（位 0x7/0x8），列线在 +0x0C 读（位 0x4/0x5/0x6），
     * 空闲时列线被外部上拉为 1；某行被驱动（+0x10 该行位为 1）且该行该列的键按下时，列线读到 0。
     * 键位与固件表 0x3024C674 一一对应（返回值是"按下键"的位掩码）：
     *   0x1=行0x7列0x4  0x2=行0x8列0x4  0x4=行0x8列0x6  0x8=行0x8列0x5  0x10=行0x7列0x6  0x20=行0x7列0x5
     * HJX_KEY=位掩码 指定按下的键；HJX_KEY_MS=每次按住时长(默认120ms)；
     * HJX_KEY_PERIOD_MS=按下周期(默认1200ms)，即"人反复点这个键"。 */
    if ((off & 0xfff) == 0x00c && size == 4) {
        /* 只在"正在扫键"时才动列线：键扫描会把 +0x10 的行位驱动成 0x80 或 0x100 单独一个，
         * 其它时候 +0x0C 保持原值，避免影响引导里的其它引脚等待。 */
        uint32_t out0 = (uint32_t)ak_reg_read(opaque, 0x10, 4) & 0x180u;
        if (ak_env("HJX_KEYTRACE"))
            fprintf(stderr, "[kpin] R +0c pc=%08x v=%08x out10=%08x\n",
                    (unsigned)ak_cpu_pc(), (unsigned)v,
                    (unsigned)ak_reg_read(opaque, 0x10, 4));
        /* 矩阵语义（0x3014E884 / 0x30158A94 反汇编印证）：列线空闲读 0（悬空），
         * 某键按下时该列 = 它连着的行的电平。所以列位只由"注入的键 + 行驱动状态"决定。 */
        (void)out0;
        const char *k = ak_env("HJX_KEY");
        if (k && *k) {
            static const uint8_t krow[6] = {0x7, 0x8, 0x7, 0x8, 0x7, 0x8};
            static const uint8_t kcol[6] = {0x4, 0x4, 0x5, 0x5, 0x6, 0x6};
            /* 位序：bit0..bit5 对应上表 0x1,0x2,0x4,0x8,0x10,0x20 */
            static const uint8_t kbit[6] = {0x01, 0x02, 0x04, 0x08, 0x10, 0x20};
            unsigned mask = (unsigned)strtoul(k, NULL, 0);
            int hold = 120, period = 1200;
            const char *hm = ak_env("HJX_KEY_MS"), *pm = ak_env("HJX_KEY_PERIOD_MS");
            if (hm && *hm) hold = atoi(hm);
            if (pm && *pm) period = atoi(pm);
            uint32_t out = (uint32_t)ak_reg_read(opaque, 0x10, 4);   /* 行驱动 */
            int active = 1;
            { unsigned now = ak_ticks_now();
              int kat2 = -1;
              const char *ka2 = ak_env("HJX_KEY_AT");
              if (ka2 && *ka2) kat2 = atoi(ka2);
              if (period > 0 && now) active = ((int)(now % (unsigned)period) < hold);
              if (kat2 >= 0 && (int)now < kat2) active = 0;
              if (ak_env("HJX_KEY_AFTERUI") && !ak_ts_suppress) active = 0; }
            if (active)
                for (int i = 0; i < 6; i++)
                    if ((mask & kbit[i]) && (out & (1u << krow[i])))
                        v |= (uint32_t)kcol[i];
        }
        /* 运行时矩阵键注入（前端按钮）。
         * 硬件语义（两套扫描器 0x3014E884 / 0x30158A94 共同印证）：
         *   列线 = 它所连接的行的驱动电平：没按键时悬空读 0；键按下且该行被驱动高时读 1。
         * 关键：固件扫描是**低频**的（实测几十毫秒到几百毫秒才转一圈），
         * 所以不能"按下固定几十毫秒就松"，必须一直按住，直到扫描真的把它读走，
         * 读走后再保持 2 拍再松，避免同一次按键被连续识别成多次。 */
        if (!ak_mkey_hold) { const char *h = ak_env("HJX_MKHOLD");
            ak_mkey_hold = (h && *h) ? atoi(h) : 300; }   /* 单位：节拍(10ms)，即最长按住 3s */
        if (ak_ctl_mkey >= 0 && ak_ctl_mkey < 6 && (ak_ctl_mkey_t0 || ak_ctl_mkey_down)) {
            static const uint8_t mr[6] = {0x7, 0x8, 0x7, 0x8, 0x7, 0x8};
            static const uint8_t mc[6] = {0x4, 0x4, 0x5, 0x5, 0x6, 0x6};
            unsigned now = ak_ticks_now();
            int row = mr[ak_ctl_mkey], col = mc[ak_ctl_mkey];
            /* 真按住语义：引脚（矩阵行-列）一直保持按下，由固件自己的连按逻辑产生重复，
             * 前端不再自己编节奏。松手由 mkeyup 负责。 */
            if (ak_ctl_mkey_down) {
                if (g_ak_row_last & (1u << row)) {
                    v |= (1u << col);
                    if (!ak_mkey_consumed) {
                        ak_mkey_consumed = 1;
                        if (ak_env("HJX_MKEYTRACE"))
                            fprintf(stderr, "[mkeyhold] key=%d row=%d col=%d out10=%08x pc=%08x\n",
                                    ak_ctl_mkey, row, col, (unsigned)g_ak_row_last,
                                    (unsigned)ak_cpu_pc());
                    }
                } else {
                    v &= ~(1u << col);
                }
                goto mkey_done;
            }
            int single = ((g_ak_row_last & 0x180u) == 0x80u ||
                          (g_ak_row_last & 0x180u) == 0x100u);
            if (ak_mkey_consumed && now >= ak_mkey_gone_at) {
                ak_ctl_mkey = -1; ak_ctl_mkey_t0 = 0; ak_mkey_consumed = 0;   /* 松开 */
            } else if (now - ak_ctl_mkey_t0 < (unsigned)ak_mkey_hold) {
                int hit = single && (g_ak_row_last & (1u << row));
                if (hit || (!ak_mkey_consumed && (g_ak_row_last & (1u << row)))) {
                    v |= (1u << col);
                    if (hit && !ak_mkey_consumed) {
                        ak_mkey_consumed = 1;
                        ak_mkey_gone_at = now + 2;
                        if (ak_env("HJX_MKEYTRACE"))
                            fprintf(stderr, "[mkey] key=%d row=%d col=%d HIT out10=%08x pc=%08x\n",
                                    ak_ctl_mkey, row, col, (unsigned)g_ak_row_last,
                                    (unsigned)ak_cpu_pc());
                    }
                } else {
                    v &= ~(1u << col);
                }
            } else {
                ak_ctl_mkey = -1; ak_ctl_mkey_t0 = 0; ak_mkey_consumed = 0;   /* 超时 */
                v &= ~(1u << col);
            }
mkey_done: ;
        }
    }
    /* ---- 按键引脚注入（bank1 +0x10C，低有效）----
     * 实证：事件循环 0x3015B5FC → 取键函数 0x30158A70 直接按引脚判键（引脚号 >=0x20 走 +0x10C）：
     *   引脚 0x2D(bit13) 低 → 键 0x21   引脚 0x2F(bit15) 低 → 键 0x22
     *   引脚 0x2E(bit14) 低 → 键 0x0D   引脚 0x2C(bit12) 低 → 键 0x1B(ESC)
     *   引脚 0x2A(bit10) 低 → 键 0x29
     * HJX_KEYPIN=引脚号（如 0x2C）即为"按这个键"；HJX_KEY_MS 按住时长、HJX_KEY_PERIOD_MS 周期。 */
    /* ---- 触摸采样寄存器（同块 0x20090050 = X、0x20090054 = Y）----
     * 实证：触摸任务 0x3015B260 反复读 [+0x50]/[+0x54]，每读一次做"高低 16 位一致"校验，
     * 4 次取样后再做平均；触摸任务入口 0x3015B330 先等 pin 0x37（+0x10C bit23）为 1
     * 才认为"有笔按下"。HJX_TOUCH="x,y" 给出原始采样值（高低 16 位相同），
     * HJX_TSPEN=1 让 pin 0x37 恒为 1（笔一直按着）。 */
    if (((off & 0xfff) == 0x50 || (off & 0xfff) == 0x54) && size == 4) {
        /* 笔按着的时候数 X 轴采样次数：够 4 次 = 固件完成一轮触摸采样，可以抬笔提交 */
        if ((off & 0xfff) == 0x50 && (ak_ctl_pen_hold || ak_ctl_pen_ticks > 0))
            ak_ctl_pen_samples++;
        if (ak_env("HJX_TSTRACE")) {
            CPUARMState *e = first_cpu ? (CPUARMState *)cpu_env(first_cpu) : NULL;
            fprintf(stderr, "[tsr] %03x pc=%08x pen=%d r4=%08x r5=%08x r6=%08x r7=%08x\n",
                    (unsigned)(off & 0xfff), (unsigned)ak_cpu_pc(), ak_ctl_pen_ticks,
                    e ? (unsigned)e->regs[4] : 0u, e ? (unsigned)e->regs[5] : 0u,
                    e ? (unsigned)e->regs[6] : 0u, e ? (unsigned)e->regs[7] : 0u);
        }
        int ctl_press = (ak_ctl_pen_hold || ak_ctl_pen_ticks > 0) && ak_ts_tx >= 0 && ak_ts_ty >= 0;
        const char *t = ak_env("HJX_TOUCH");
        if (ctl_press && !ak_env("HJX_TSMAP_OFF")) {
            /* 换算口径实证（[tsr] 现场 r4/r5 增量）：固件把 0x54 当 X（px=239-X）、
             * 0x50 当 Y（py=319-Y）。ctl 下发的是"屏幕像素"坐标，这里如实翻成
             * 控制器原始值上报，点击才落在手指位置（此前 0x50←sx、0x54←sy 语义相反）。*/
            int val = ((off & 0xfff) == 0x54) ? (239 - ak_ts_tx) : (319 - ak_ts_ty);
            if (val < 0) val = 0;
            if (val > 0xffff) val = 0xffff;
            if (ak_env("HJX_TSTRACE"))
                fprintf(stderr, "[tsv] pc=%08x lr=%08x %03x(ctl raw) sx=%d sy=%d raw=%d\n",
                        ak_cur_pc(), ak_cur_lr(), (unsigned)(off & 0xfff), ak_ts_tx, ak_ts_ty, val);
            v = (uint32_t)((val & 0xffff) | ((val & 0xffff) << 16));
        } else if (t && *t) {
            static int tx = -1, ty = -1, auto_mode = -1;
            const char *txy = ak_env("HJX_TAP_XY");
            if (auto_mode < 0) auto_mode = (strcmp(t, "auto") == 0);
            if (txy && *txy && ak_ts_suppress) {
                /* HJX_TAP_XY="x,y"：固定坐标点按（用于界面里点具体控件） */
                static int fixed_read;
                if (!fixed_read) { sscanf(txy, "%d,%d", &ak_ts_tx, &ak_ts_ty); fixed_read = 1; }
                tx = ak_ts_tx; ty = ak_ts_ty;
            } else if (ak_env("HJX_TAP_SEQ") && ak_ts_suppress) {
                tx = ak_ts_tx; ty = ak_ts_ty;
            } else if (auto_mode) {
                tx = ak_ts_tx; ty = ak_ts_ty;
            } else if (tx < 0) sscanf(t, "%d,%d", &tx, &ty);
            int val = ((off & 0xfff) == 0x50) ? tx : ty;
            if (ak_env("HJX_TSTRACE"))
                fprintf(stderr, "[tsv] pc=%08x lr=%08x %03x tx=%d ty=%d\n", ak_cur_pc(), ak_cur_lr(), (unsigned)(off & 0xfff), tx, ty);
            v = (uint32_t)((val & 0xffff) | ((val & 0xffff) << 16));
        } else {
            /* 没有 HJX_TOUCH 时，若笔正被按下（ctl 的 pen/tap 或 TSPEN 脉冲），
             * ADC 必须返回那支笔的坐标，否则固件读到默认值 → 四点全落在同一个
             * 无意义位置 → 4.0 校准数据被判无效、"第 4 点之后退回左上角重校"。
             * 这里只是把"已经下发的笔位置"如实上报给 ADC，不是伪造。 */
            const char *tp3 = ak_env("HJX_TSPEN");
            int pressed = ak_ctl_pen_hold || ak_ctl_pen_ticks > 0 || (tp3 && *tp3 == '1');
            if (pressed && ak_ts_tx >= 0 && ak_ts_ty >= 0) {
                int val = ((off & 0xfff) == 0x50) ? ak_ts_tx : ak_ts_ty;
                /* HJX_TSMUL：把"屏幕像素"按倍数放大成 ADC 原始值（模拟真机 ADC 位宽，
                 * 例如 10 位 = 4、12 位 = 17 倍）。只是把同一位置换算成器件量程，
                 * 不改变笔的位置语义；校准时固件按同一量程反算，落点不变。 */
                {
                    const char *mu = ak_env("HJX_TSMUL");
                    if (mu && *mu) {
                        int k = atoi(mu);
                        if (k > 0) { val *= k; if (val > 0xfff) val = 0xfff; }
                    }
                }
                if (ak_env("HJX_TSTRACE"))
                    fprintf(stderr, "[tsv] pc=%08x lr=%08x %03x(ctl) tx=%d ty=%d\n", ak_cur_pc(), ak_cur_lr(), (unsigned)(off & 0xfff), ak_ts_tx, ak_ts_ty);
                v = (uint32_t)((val & 0xffff) | ((val & 0xffff) << 16));
            }
        }
    }
    if ((off & 0xfff) == 0x10c && size == 4) {
        /* 实时控制通道下发的"一次点按 / 一次按键" */
        if (ak_ctl_pen_hold) { v |= (1ull << 23); }
        else if (ak_ctl_pen_ticks > 0) {
            v |= (1ull << 23);
            ak_ctl_pen_ticks--;
            ak_ctl_pen_elapsed++;
            /* 抬笔条件：已按住 >= 最短时长(60ms) 且固件把本轮"按下"采样走（>=4 次 X 采样）。
             * 这样按下态一定会被画出来，动作由抬笔提交，和真机一致。 */
            if (ak_ctl_pen_elapsed >= ak_ctl_pen_min && ak_ctl_pen_samples >= 4) {
                ak_ctl_pen_ticks = 0;
                if (ak_env("HJX_PENTRACE"))
                    fprintf(stderr, "[pen] tap release: %d ticks, %d samples\n",
                            ak_ctl_pen_elapsed, ak_ctl_pen_samples);
            }
        }
        if (ak_ctl_key_ticks > 0 || ak_ctl_key_hold ||
            (ak_key_low_until_ns &&
             qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) < ak_key_low_until_ns)) {
            v &= ~(1ull << (ak_ctl_keypin & 0x1f));
            if (ak_ctl_key_ticks > 0) ak_ctl_key_ticks--;
        }
        const char *tp = ak_env("HJX_TSPEN");
        /* HJX_PENOFF_AFTER_UI=1：一旦进入 UI，就彻底停掉"常按笔"的自动脉冲，
         * 只留 HJX_CTL 下发的点按。否则笔一直按着，固件会把每次采样当点击，
         * 表现出来就是"没人点它自己一直切标签"。*/
        if (tp && *tp == '1' && ak_env("HJX_PENOFF_AFTER_UI") && ak_ts_suppress)
            tp = NULL;
        if (tp && *tp == '1') {
            /* 模拟"点一下"：按下 HJX_TS_MS（默认 150ms），松开到 HJX_TS_PERIOD_MS（默认 900ms） */
            int hold = 150, period = 900;
            const char *hm2 = ak_env("HJX_TS_MS"), *pm2 = ak_env("HJX_TS_PERIOD_MS");
            unsigned now2 = ak_ticks_now();
            if (hm2 && *hm2) hold = atoi(hm2);
            if (pm2 && *pm2) period = atoi(pm2);
            {
                /* 每次新脉冲开始先看屏幕：还在校准界面就跟着十字点，进了 UI 就收手 */
                unsigned pid2 = period > 0 ? now2 / (unsigned)period : now2;
                if (pid2 != ak_ts_last_pid) {
                    const char *t4 = ak_env("HJX_TOUCH");
                    const char *seq = ak_env("HJX_TAP_SEQ");
                    ak_ts_last_pid = pid2;
                    if (t4 && strcmp(t4, "auto") == 0)
                        ak_ts_scan_calib();
                    /* HJX_TAP_SEQ="x1,y1;x2,y2;..."：进入 UI 后按顺序点这些坐标（第 n 次点第 n 个） */
                    if (seq && *seq && ak_ts_suppress) {
                        static int pts[32][2]; static int np = -1;
                        if (np < 0) {
                            char buf[512]; char *tok;
                            np = 0;
                            snprintf(buf, sizeof(buf), "%s", seq);
                            for (tok = strtok(buf, ";"); tok && np < 32; tok = strtok(NULL, ";"))
                                if (sscanf(tok, "%d,%d", &pts[np][0], &pts[np][1]) == 2) np++;
                        }
                        if (np > 0) {
                            int k = (int)(pid2 - ak_ts_first_pid - 1);
                            if (k < 0) k = 0;
                            if (k >= np) k = np - 1;
                            ak_ts_tx = pts[k][0]; ak_ts_ty = pts[k][1];
                            fprintf(stderr, "[tapseq] #%d -> (%d,%d)\n", k, ak_ts_tx, ak_ts_ty);
                        }
                    }
                }
            }
            /* HJX_TAPN=<n>：只点 n 次就"收手"，之后不再产生按下沿（避免 auto 模式自己乱点页面） */
            int tapn = -1;
            const char *tn = ak_env("HJX_TAPN");
            if (tn && *tn) tapn = atoi(tn);
            {
                int window = (period > 0 && now2 && ((int)(now2 % (unsigned)period) < hold));
                int maxui = -1;
                const char *mu = ak_env("HJX_UI_TAPS");
                if (mu && *mu) maxui = atoi(mu);
                if (window && ak_ts_suppress && maxui >= 0 && ak_ts_ui_taps >= maxui)
                    window = 0;
                if (window && (tapn < 0 || (int)(now2 / (unsigned)period) < tapn)
                    && (ak_env("HJX_TAP_XY") || ak_env("HJX_TAP_SEQ") || !ak_ts_suppress)) {
                    v |= (1ull << 23);
                    if (!ak_ts_pen_state) { ak_ts_pen_state = 1;
                        if (ak_ts_suppress) ak_ts_ui_taps++; }
                } else {
                    ak_ts_pen_state = 0;
                }
            }
        }
    }
    /* 引脚 0x33 单次"按一下"：HJX_PULSE_AT=<拍-ms>、HJX_PULSE_MS=<宽度>，
     * 只在 [AT, AT+MS) 这段拉高，避免像 HJX_VSYNC_MS 那样"一直按住电源键"被关机逻辑接走。 */
    if ((off & 0xfff) == 0x10c && size == 4) {
        const char *pa = ak_env("HJX_PULSE_AT");
        if (pa && *pa) {
            long at = atol(pa), w = 200;
            const char *pw = ak_env("HJX_PULSE_MS");
            if (pw && *pw) w = atol(pw);
            long now = (long)ak_ticks_now();
            if (now >= at && now < at + w) v |= (1ull << 19);
        }
    }
    /* 引脚 0x35（+0x10C bit21）= SD 卡座检测开关，低有效（低=插了卡）。
     * _SDDetect（0x30145A24）先读它：读到"插卡"才去 0x30145778 做卡初始化，
     * 初始化失败就打印 "have something"，之后磁盘层仍按"有卡"去读块 →
     * 卡在 0x30145548 的数据阶段轮询里出不来。
     * 本机没插卡：默认把它按"无卡"（高）建模，HJX_SDCD=0 可模拟插卡。 */
    if ((off & 0xfff) == 0x10c && size == 4) {
        const char *cd = ak_env("HJX_SDCD");
        if (!(cd && *cd == '0')) v |= (1ull << 21);
    }
    /* 引脚 0x33（+0x10C bit19）是界面事件循环的"周期性唤醒源"：0x3015B5FC 里
     * 它每来一次把倒计时 r4 减 1，减到 0 就返回"超时事件"。真机上应是周期脉冲
     * （刷新/定时那类外部信号）。HJX_VSYNC_MS=<ms> 打开，按周期一半高一半低。 */
    if ((off & 0xfff) == 0x10c && size == 4) {
        const char *vm = ak_env("HJX_VSYNC_MS");
        if (vm && *vm) {
            int ms = atoi(vm);
            unsigned now = ak_ticks_now();
            /* 语义修正（续八十四）：原来是 50% 占空，固件每拍都读到高，事件循环被
             * "超时事件"淹掉 → 整屏冻结、点击无效。真机是窄脉冲：这里按"每 ms 毫秒
             * 只高一个节拍（10ms）"建模，占空比 10/ms。 */
            if (ms > 0 && now && (((now * 10u) % (unsigned)ms) < 10u))
                v |= (1ull << 19);
        }
    }
    if ((off & 0xfff) == 0x10c && size == 4 && ak_env("HJX_KEYTRACE") && first_cpu) {
        CPUARMState *e = (CPUARMState *)cpu_env(first_cpu);
        fprintf(stderr, "[pin16] pc=%08x lr=%08x r7=%08x pin=%08x now=%u\n",
                (unsigned)ak_cpu_pc(), (unsigned)e->regs[14], (unsigned)e->regs[7],
                (unsigned)v, ak_ticks_now());
    }
    if ((off & 0xfff) == 0x10c && size == 4) {
        const char *kp = ak_env("HJX_KEYPIN");
        if (kp && *kp) {
            int hold = 120, period = 1200;
            const char *hm = ak_env("HJX_KEY_MS"), *pm = ak_env("HJX_KEY_PERIOD_MS");
            unsigned now = ak_ticks_now();
            if (hm && *hm) hold = atoi(hm);
            if (pm && *pm) period = atoi(pm);
            int kat = -1;
            const char *ka = ak_env("HJX_KEY_AT");
            if (ka && *ka) kat = atoi(ka);
            /* HJX_KEY_MAX=<n>：只按 n 次（按"按下沿"计数），之后不再按，用于确定性的按键次数控制 */
            static int kpulse_last = -1, kpulse_cnt = 0;
            int kmax = -1;
            const char *km2 = ak_env("HJX_KEY_MAX");
            if (km2 && *km2) kmax = atoi(km2);
            int kwin = period > 0 && now && ((int)(now % (unsigned)period) < hold)
                && (kat < 0 || (int)now >= kat)
                && (!ak_env("HJX_KEY_AFTERUI") || ak_ts_suppress);
            if (kwin) {
                int pid = (int)(now / (unsigned)period);
                if (pid != kpulse_last) {
                    kpulse_last = pid;
                    kpulse_cnt++;
                    if (ak_env("HJX_KEYTRACE"))
                        fprintf(stderr, "[kmax] pulse=%d\n", kpulse_cnt);
                }
            }
            if (kwin && (kmax < 0 || kpulse_cnt <= kmax)) {
                unsigned pin = (unsigned)strtoul(kp, NULL, 0) & 0x1f;
                v &= ~(1ull << pin);
                if (ak_env("HJX_KEYTRACE"))
                    fprintf(stderr, "[kpin1] press pin=%02x pc=%08x v=%08x\n",
                            pin, (unsigned)ak_cpu_pc(), (unsigned)v);
            }
        }
    }
    ak_gpio_log("R", off, v, size);
    return v;
}
static void ak_gpio_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    ak_gpio_log("W", off, val, size);
    if ((off & 0xfff) == 0x010 && size == 4) ak_row_last = (uint32_t)val;
    if (ak_env("HJX_GWTRACE") && (off & 0xfff) < 0x20) {
        static unsigned long long n;
        if (n++ < 5000)
            fprintf(stderr, "[gw] W %03x = %08x pc=%08x\n",
                    (unsigned)(off & 0xfff), (unsigned)val, (unsigned)ak_cpu_pc());
    }
    ak_reg_write(opaque, off, val, size);
}

static const MemoryRegionOps ak_gpio_ops = {
    .read = ak_gpio_read,
    .write = ak_gpio_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};

/* ---- 诊断（续八十二）：0x70000000 区块（blk7）的读写日志 ----
 * 这块原来是 AkRegFile 兜底：没写过的偏移读出来恒为 0。
 * 如果固件的电源/ADC 落在这里，读到的就永远是 0 → 判"电压低"。
 * HJX_BLK7LOG=<文件> 打开逐次日志（只用于定位，不影响任何语义）。 */
static uint64_t ak_blk7_read(void *opaque, hwaddr off, unsigned size)
{
    uint64_t v = ak_reg_read(opaque, off, size);
    const char *lg = ak_env("HJX_BLK7LOG");
    if (lg && *lg) {
        FILE *f = fopen(lg, "a");
        if (f) { fprintf(f, "R %05x %08x pc=%08x\n", (unsigned)off, (unsigned)v, (unsigned)ak_cpu_pc()); fclose(f); }
    }
    return v;
}
static void ak_blk7_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    const char *lg = ak_env("HJX_BLK7LOG");
    if (lg && *lg) {
        FILE *f = fopen(lg, "a");
        if (f) { fprintf(f, "W %05x %08x pc=%08x\n", (unsigned)off, (unsigned)val, (unsigned)ak_cpu_pc()); fclose(f); }
    }
    ak_reg_write(opaque, off, val, size);
}
static const MemoryRegionOps ak_blk7_ops = {
    .read = ak_blk7_read,
    .write = ak_blk7_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};
static const MemoryRegionOps ak_reg_ops = {
    .read = ak_reg_read,
    .write = ak_reg_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};



/* ------------------------- 中断控制器 + 节拍定时器 ------------------------
 * 寄存器语义由固件行为实证反推：
 *   +0x14  中断挂起位图（固件读-改-写，把对应位写 0 = 确认/清挂起）
 *   +0x18  中断屏蔽字（1=屏蔽）。复位后 0xFFFFFFFF；
 *          0x3015AE74 把它清成 0xFFFFFDFF，即只放开 IRQ9 → 节拍源就是 IRQ9
 *   +0x1C  第二屏蔽字（复位 0xFFFFFFFF）
 *   n<32 走 +0x18，n>=32 走 +0x1C —— 正是 0x3015B824(irq_enable) 的两条分支
 * 定时器寄存器基址没有实证（引导 512KB 缺失、固件里也没搜到编程序列），
 * 因此这里按「SoC 里自由运行的 system timer」建模：按 HJX_TICK_MS 周期把
 * IRQ9 打进挂起位图，等价于硬件到期中断。属于硬件模型，不改固件。 */
typedef struct AkIntc {
    int phase_us;          /* 首次节拍的相位偏移（真实自由运行定时器不会与代码对齐） */
    uint32_t pending;
    uint32_t mask;
    uint32_t mask2;
    QEMUTimer *tick;
    qemu_irq irq;
    uint64_t ticks;
    int bit;
    int bit2;   /* 续六十九：与 bit 同拍再举一位（4.0 的 IRQ9 快路径要求 pending bit24 同时置位） */
    int ms;
} AkIntc;

static AkIntc ak_intc;
/* 续一百一十四（实验）：音频 DSP "缓冲空/要数据" 请求中断。
 * 假设 B：DSP 不自己取数，而是举一个中断喊饿，ARM 在 ISR 里推块。
 * 固件在每次 DSP 访问前后把 0x20000018 从 0xFFFFFDFF 改成 0xFFFFFDDF
 * （即额外放开 bit5），bit5 是最可能的音频源。HJX_AUIRQ=<ms> 打开后，
 * 播放启动（写 0x7659=1）期间每 <ms> 毫秒把 pending bit5 举起一次，
 * 由固件自己的挂起字轮询分发——只置位、不抬 IRQ 线，不改变别的语义。
 * 这是判据实验：若 ARM 随后开始往 0x20050024 推数据，假设 B 成立。 */
static int ak_auirq_ms;
static int ak_auirq_on;
static uint32_t ak_auirq_bits = 1u << 5;
static uint32_t ak_dsp_lastaddr;
/* 音频 DSP 的 32KB 字节寻址空间（0x0000-0x7FFF）镜像。
 * 实测接口：0x20050020 写地址（bit22=1 表示读模式），0x20050024 自增数据口；
 * 地址 >=0x4000 走 16 位通道（每元素 2 字节），<0x4000 走 24 位通道（3 字节），
 * 地址 0 是"定位跳过 count*3 字节"的伪操作。
 * 这里只做"忠实落地"——把下载流按上述规则写进 32KB 镜像，供 HJX_DSPRAM 转储分析，
 * 不解释、不执行微码，也不伪造任何回读语义。 */
static uint8_t ak_dsp_ram[0x10000];
static uint32_t ak_dsp_ptr;
static int ak_dsp_phase;   /* 0=等半个元素(16位) 1=等低字节 */
static int ak_dsp_rd;

static unsigned ak_ticks_now(void)
{
    return (unsigned)(ak_intc.ticks * (ak_intc.ms > 0 ? ak_intc.ms : 1));
}

static void ak_intc_update(void)
{
    /* 挂起字 32 位 → 只有 mask(0..31) 参与；mask2 管 32..63，暂未建模 */
    int level;
    if (ak_env("HJX_MASKINV"))
        level = (ak_intc.pending & ak_intc.mask) ? 1 : 0;   /* 1=使能 语义（续七十八试验） */
    else
        level = (ak_intc.pending & ~ak_intc.mask) ? 1 : 0;
    if (ak_intc.irq) {
        qemu_set_irq(ak_intc.irq, level);
    }
    if (ak_env("HJX_INTC_TRACE")) {
        fprintf(stderr, "[intc] 电平=%d pending=%08x mask=%08x/%08x\n",
                level, ak_intc.pending, ak_intc.mask, ak_intc.mask2);
    }
}


/* 续四十一：直接用固件窗口消息入口 0x30002b40 投递按键事件。
 * 参数约定（旧版实证）：r0=窗口, r1=0x100(消息), r2=r3=键码<<16；
 * 调用后固件自己 pop 返回，LR 指回原 PC。这样任意键码（方向键 0x25~0x28、
 * OK 0x29、翻页 0x12、ESC 0x1b）都能送到前台窗口，不依赖 GPIO 引脚。 */
static int ak_wkey_icon = -1;   /* >=0 时先把桌面状态块的"当前图标"改成它 */

static void ak_wkey_inject(void)
{
    if (ak_wkey_code < 0 || !first_cpu) return;
    CPUARMState *e = (CPUARMState *)cpu_env(first_cpu);
    unsigned pc = (unsigned)e->regs[15];
    unsigned mode = e->uncached_cpsr & 0x1f;
    /* 只在空闲循环（0x30157d18 附近）插队，那里寄存器都是死的，最安全 */
    /* 4.0 idle 0x30157c00.. ；6.1 idle 0x3015baf0..0x3015bb10（续七十七） */
    if (!((pc >= 0x30157c00u && pc < 0x30157f00u) ||
          (pc >= 0x3015baf0u && pc < 0x3015bb10u))) return;
    if (mode != 0x10 && mode != 0x13 && mode != 0x1f) return;
    /* 桌面状态块：+4 = 分类 tab，+8 = 图标序号。打开应用前先写图标序号 */
    if (ak_wkey_icon >= 0) {
        uint32_t ds = 0;
        cpu_physical_memory_read(0x30331900ULL, &ds, 4);
        if (ds >= 0x30000000u && ds < 0x31100000u) {
            uint32_t icon = (uint32_t)ak_wkey_icon;
            cpu_physical_memory_write(ds + 8, &icon, 4);
            fprintf(stderr, "[ctl] desk state +8 = %u\n", icon);
        }
        ak_wkey_icon = -1;
    }
    unsigned win = ak_wkey_win;
    {   /* 固件全局控制块 0x300040e0 -> +0xc 是当前活动窗口，优先用它 */
        uint32_t g = 0, cur = 0;
        cpu_physical_memory_read(0x300040e0ULL, &g, 4);
        if (g >= 0x30000000u && g < 0x31100000u) {
            cpu_physical_memory_read((uint64_t)g + 0xc, &cur, 4);
            if (cur >= 0x30000000u && cur < 0x31100000u) win = cur;
        }
    }
    unsigned lr = pc | (e->thumb ? 1u : 0u);
    e->regs[0] = win;
    e->regs[1] = 0x100;
    e->regs[2] = ((unsigned)ak_wkey_code) << 16;
    e->regs[3] = ((unsigned)ak_wkey_code) << 16;
    e->regs[14] = lr;
    e->regs[15] = 0x30002b40u;
    e->thumb = false;
    fprintf(stderr, "[ctl] wkey %02x -> thunk win=%08x (pc=%08x)\n", ak_wkey_code, win, pc);
    ak_wkey_code = -1;
}

/* 前端/harness（截图、注入触摸与按键、帧导出）必须与"固件节拍"解耦：
 * 4.0 里 ak_intc.ms 默认是 0（不关节拍），整个 ak_tick_cb 只跑一次就停，
 * 于是网页端抓不到帧、发不进命令，表现成"点在页面上没反应"。
 * 这里给 harness 单独一个 10ms 定时器，复用同一段代码，但用独立相位计数，
 * 并且完全不动模拟的 pending/ticks——不影响被模拟的硬件时序。 */
static int ak_in_harness;
static unsigned long long ak_hphase;
static QEMUTimer *ak_harness_timer;

/* ---- 板级：键盘灯（按键灯）控制器模型 ----
 * 事实（p60/p61/p62/p63 实测）：固件里只有一路可控灯 —— bank1 输出 +0x100 的 bit18
 * （引脚 0x32 = 屏背光），且它在电池态/充电态/按键期间始终保持高电平，从不到时熄灭；
 * GPIO 与 LCD 的全量写日志里也不存在第二条"灯"通道。固件的设置菜单里确有
 * "按键灯光："这一项（字符串在 0x30246cfc），但它不驱动任何可观测引脚。
 * 结论：真机"按一下亮几秒就灭"是**板上的硬件定时**做的（键盘灯控制器），不是固件 GPIO。
 * 所以这里按硬件语义补一个最小控制器：任意按键/触屏输入 → 灯亮 HJX_KEYLIGHT_MS 毫秒 → 自动灭。
 * 它只模拟板级行为，不改固件、不改固件可见的任何寄存器。 */
static int64_t ak_light_until_ms;
static int ak_light_state = -1;      /* -1=未初始化，0=灭，1=亮 */
static int ak_light_ms = 5000;

static void ak_light_touch(void)
{
    const char *m = ak_env("HJX_KEYLIGHT_MS");
    if (m && *m) ak_light_ms = atoi(m);
    if (ak_light_ms < 0) ak_light_ms = 0;
    ak_light_until_ms = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL) + ak_light_ms;
}

/* 状态变化时把灯态写到 HJX_CTLOUT/keylight.state（给前端读，只读文件，不碰固件） */
static void ak_light_poll(void)
{
    const char *od = ak_env("HJX_CTLOUT");
    int on = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL) < ak_light_until_ms;
    if (on == ak_light_state) return;
    ak_light_state = on;
    if (od && *od) {
        char path[512];
        FILE *f;
        snprintf(path, sizeof(path), "%s/keylight.state", od);
        f = fopen(path, "w");
        if (f) { fputs(on ? "1\n" : "0\n", f); fclose(f); }
    }
}
#define AKHT (ak_in_harness ? ak_hphase : ak_intc.ticks)

/* 提前声明：ctl 命令 nandreload 要在 tick 回调里用；实现在 NAND 段（结构体之后） */
struct AkNandFwd;
static void ak_nand_reload_fwd(void);

static void ak_tick_cb(void *opaque)
{
    /* 性能（续五十一）：这个回调每秒跑几百次，原来每一拍都在 getenv()。
       环境变量在进程生命周期里不会变，启动后只查一次，热路径只剩分支判断。
       数值门控（节拍周期/相位/断点位）仍在复位时按原逻辑读取，语义不变。 */
    static int env_ready;
    static int e_daifsync, e_trace, e_irqtrace, e_kb, e_shotfast;
    static int e_shotstat, ak_shot_strict;
    static const char *e_ctl;
    static const char *e_od;
    if (!env_ready) {
        env_ready = 1;
        e_daifsync = ak_env("HJX_DAIFSYNC") != NULL;
        e_trace    = ak_env("HJX_TRACE") != NULL;
        e_irqtrace = ak_env("HJX_IRQTRACE") != NULL;
        e_kb       = (ak_env("HJX_KB") && ak_env("HJX_KB")[0] == '1');
        e_shotfast = (ak_env("HJX_SHOT_FAST") && ak_env("HJX_SHOT_FAST")[0] == '1');
        ak_shot_strict = (ak_env("HJX_SHOT_STRICT") && ak_env("HJX_SHOT_STRICT")[0] == '1');
        e_shotstat = (ak_env("HJX_SHOTSTAT") && ak_env("HJX_SHOTSTAT")[0] == '1');
        e_ctl      = ak_env("HJX_CTL");
        e_od       = ak_env("HJX_CTLOUT");
    }
    ak_light_poll();
    /* 续六十八：4.0 的向量表（低地址 0x0）是引导之后才由固件自己装好的，
     * 节拍如果太早开始，IRQ 会 vector 到还没填好的槽里，直接飞进数据区。
     * HJX_TICK_DELAY_MS 让节拍在这么多虚拟毫秒之后才开始真正发 IRQ。 */
    {
        static int64_t td_ns = -2;
        if (td_ns == -2) {
            const char *d = ak_env("HJX_TICK_DELAY_MS");
            td_ns = d && *d ? (int64_t)atoi(d) * 1000000 : 0;
        }
        if (td_ns > 0 && qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) < td_ns) {
            timer_mod(ak_intc.tick, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) +
                      (int64_t)(ak_intc.ms > 0 ? ak_intc.ms : 10) * 1000000);
            return;
        }
    }
    /* 续九十：固件"自动关机"的最后一步是拉引脚 0x32 通知 PMU 断电，然后 b . 死等
     * （0x3015BB00..0x3015BB30）。真机此刻 PMU 真的切电；模拟器不做，固件就永远停在
     * 那条死循环里 —— 外部看到的就是"十几分钟后画面不动、点按全无反应"。
     * 这里按硬件语义补上：PC 连续落在关机等待段满 1 秒（200 拍 × 5ms）→ 认为 PMU 已断电，
     * 写 shutdown.flag 交给前端停 VM（前端置关机态、显示黑屏，按电源键可再开机）。 */
    {
        static int sd_hits;
        static int sd_en = -1;
        if (sd_en < 0) {
            const char *e = ak_env("HJX_SHUTDET");
            sd_en = !(e && *e == '0');
        }
        if (sd_en) {
            uint32_t pc0 = (uint32_t)ak_cpu_pc();
            /* 只认真正的"断电死等"：0x3015bb0c 是一条 `b 0x3015bb0c` 自跳。
               原来是整段 0x3015bb00..0x3015bb40，把紧随其后的取引脚函数 0x3015bb10
               也圈进去了 —— 固件正常轮询引脚时 PC 常驻这一段（比如开机等某个引脚），
               于是被误判成"自动关机"，表现为刚进桌面就自己断电。 */
            if (pc0 == 0x3015bb0cu) {
                if (++sd_hits == 200) {
                    fprintf(stderr, "[pwr] 固件进入关机等待（自动关机），通知前端断电\n");
                    if (e_od && *e_od) {
                        char sp[600];
                        snprintf(sp, sizeof(sp), "%s/shutdown.flag", e_od);
                        FILE *f = fopen(sp, "w");
                        if (f) { fputs("1\n", f); fclose(f); }
                    }
                }
            } else {
                sd_hits = 0;
            }
        }
    }
    if (!ak_in_harness) {
    /* 实证（续二十六）：AArch32 下 QEMU 的 env->daif 在异常进入时被置位、异常返回时
     * 不从 SPSR 恢复，于是"任务 cpsr 已 I=0 却永远收不到 IRQ"。每个节拍把 daif
     * 与 cpsr 的屏蔽位同步一次（只同步屏蔽位，不碰其它任何状态）。 */
    if (e_daifsync && first_cpu) {
        CPUARMState *e = (CPUARMState *)cpu_env(first_cpu);
        e->daif = e->uncached_cpsr & (CPSR_A | CPSR_I | CPSR_F);
    }
    if (ak_vk_code >= 0) {
        uint32_t cur = 0;
        cpu_physical_memory_read(0x302a1f50ULL, &cur, 4);
        if (cur == 0xFFFFFFFFu) {
            uint32_t code = (uint32_t)ak_vk_code;
            cpu_physical_memory_write(0x302a1f50ULL, &code, 4);
            fprintf(stderr, "[vk] 投递键码 %02x\n", (unsigned)ak_vk_code);
            ak_vk_code = -1;
        }
    }
    ak_intc.pending |= (1u << ak_intc.bit);
    if (ak_auirq_on && ak_auirq_ms > 0) {
        unsigned period = (unsigned)(ak_intc.ms > 0 ? ak_intc.ms : 5);
        if (((ak_intc.ticks * period) % (unsigned)ak_auirq_ms) == 0)
            ak_intc.pending |= ak_auirq_bits;
    }
    if (ak_intc.bit2 >= 0 && ak_intc.bit2 < 32)
        ak_intc.pending |= (1u << ak_intc.bit2);   /* 续六十九 */
    ak_intc.ticks++;
    if (ak_env("HJX_IRQDBG") && ak_intc.ticks <= 3 && first_cpu) {
        uint32_t v0 = 0, v18 = 0, ve = 0;
        CPUARMState *e = (CPUARMState *)cpu_env(first_cpu);
        cpu_physical_memory_read(0x0ULL, &v0, 4);
        cpu_physical_memory_read(0x18ULL, &v18, 4);
        ve = v18;
        fprintf(stderr, "[irqdbg] tick#%llu v0=%08x v18=%08x ve=%08x pc=%08x cpsr=%08x\n",
                (unsigned long long)ak_intc.ticks,
                v0, v18, ve, (unsigned)e->regs[15],
                (unsigned)cpsr_read(e));
    }
    /* RTC 秒脉冲：固件在 0x3015AC0C 处把掩码再放开 bit7（mask=0xfffffd7f），
     * 说明秒中断挂在 IRQ7 上；模型每秒举一次 bit7，作为走时的时间基。 */
    {
        static int64_t last_sec = -1;
        int64_t sec = (int64_t)time(NULL) + ak_tz_off();
        if (last_sec < 0) last_sec = sec;
        if (sec != last_sec) {
            last_sec = sec;
            if (!(ak_intc.mask & (1u << 7))) ak_intc.pending |= (1u << 7);
        }
    }
    /* 实证：固件 0x30000018 处不是合法 IRQ 向量，抬起 IRQ 线会直接跑飞黑屏；
     * 它靠轮询 0x14 挂起字自取节拍（约 110 次/秒），因此只置挂起位、不抬 IRQ。 */
    if (e_trace && (ak_intc.ticks % 50) == 0) {
        fprintf(stderr, "[intc] tick %llu pending=%08x\n",
                (unsigned long long)ak_intc.ticks, ak_intc.pending);
    }
    if (e_irqtrace) {
        /* 诊断：每次节拍打印 CPU 现场，确认 I/F 位与模式（判断 IRQ 是否可能被接受） */
        CPUARMState *e = first_cpu ? (CPUARMState *)cpu_env(first_cpu) : NULL;
        if (e) {
            static unsigned long long n;
            if ((n++ % 20) == 0) {
                fprintf(stderr, "[tick] #%llu pc=%08x cpsr=%08x mode=%02x I=%d F=%d\n",
                        (unsigned long long)ak_intc.ticks, (unsigned)e->regs[15],
                        (unsigned)e->uncached_cpsr, (unsigned)(e->uncached_cpsr & 0x1f),
                        (e->uncached_cpsr >> 7) & 1, (e->uncached_cpsr >> 6) & 1);
            }
        }
    }
    }
    /* 引脚 11 的轮询速率 → usbwait.txt：固件停在 U 盘页"等插线"时会紧循环读它，
     * 前端据此判断"用户已经在设备里点开了 U 盘"，不需要任何前端按钮。 */
    if ((AKHT % 20) == 0) {
        static unsigned long long last_ht, last_hits;
        if (AKHT != last_ht) {
            unsigned long long d = ak_pin11_hits - last_hits;
            char pp2[600];
            FILE *fp2;
            last_ht = AKHT;
            last_hits = ak_pin11_hits;
            snprintf(pp2, sizeof(pp2), "%s/usbwait.txt", e_od ? e_od : "/tmp");
            fp2 = fopen(pp2, "w");
            if (fp2) {
                fprintf(fp2, "%llu %d\n", d, ak_usb_conn);
                fclose(fp2);
            }
        }
    }
    /* 重载请求（文件触发）：宿主把卷写回后放一个 nandreload.req，这里看到就重读镜像。
     * 用文件而不是 ctl 命令，避免与 ctl 分发顺序纠缠，且宿主侧只需 unlink。 */
    if ((AKHT % 20) == 0) {
        static int seen;
        char rq[600];
        snprintf(rq, sizeof(rq), "%s/nandreload.req", e_od ? e_od : "/tmp");
        if (access(rq, F_OK) == 0) {
            unlink(rq);
            seen++;
            fprintf(stderr, "[nand] 收到重载请求 #%d，重新从磁盘装载镜像\n", seen);
            ak_nand_reload_fwd();
        }
    }
    /* ---- 实时控制通道：读 HJX_CTL 命令文件，执行 tap / key / shot ---- */
    {
        const char *ctl = e_ctl;
        if (ctl && *ctl && (AKHT % 3) == 0) {
            /* 续四十六（重要）：原来每读一次就把整个命令文件 unlink 掉。
             * 前端把"抓帧"和"落笔/抬笔"都写进同一个文件，一旦抓帧刷得勤，
             * 落笔那一行就会正好落在"已读完、还没删完"的空档被一起删掉，
             * 表现为触控整个失灵。改成按偏移量只读新增内容、绝不删文件。 */
            static long ctl_off = 0;
            long ctl_end = ctl_off;
            /* 性能（续五十一）：命令文件平时不变，每拍 fopen 一次纯属浪费。
               先用 stat 看大小，没变化就跳过整段；大小变了才真正开文件读。
               语义等价：只在"文件变长/被重建"时才去读新增的完整行。 */
            static long ctl_stat_size = -1;
            struct stat cst;
            FILE *cf = NULL;
            if (stat(ctl, &cst) == 0 && (long)cst.st_size != ctl_stat_size) {
                ctl_stat_size = (long)cst.st_size;
                cf = fopen(ctl, "r");
            }
            if (cf) {
                long ctl_sz;
                fseek(cf, 0, SEEK_END);
                ctl_sz = ftell(cf);
                if (ctl_sz < ctl_off) ctl_off = 0;   /* 前端重建了文件，从头读 */
                fseek(cf, ctl_off, SEEK_SET);
                char line[128];
                int had_in = 0;   /* 本批 ctl 里是否夹带了输入事件（决定 shot 要不要顺延一拍） */
                while (fgets(line, sizeof(line), cf)) {
                    if (strchr(line, '\n')) ctl_end = ftell(cf);  /* 只提交完整行 */
                    /* 板级键盘灯：任何一次按键/触屏输入都让灯重新亮几秒（硬件定时，不是固件引脚） */
                    if (!strncmp(line, "tap", 3) || !strncmp(line, "pen", 3) ||
                        !strncmp(line, "drag", 4) || !strncmp(line, "key", 3) ||
                        !strncmp(line, "mkey", 4) || !strncmp(line, "wkey", 4) ||
                        !strncmp(line, "pwdown", 6) || !strncmp(line, "pwup", 4))
                        ak_light_touch();
                    int x, y, hd = 1, x2h = 0, y2h = 0; unsigned pin; char nm[64]; unsigned long rl = 0;
                    if (sscanf(line, "tap %d %d %d", &x, &y, &hd) >= 2) {
                        had_in = 1;
                        /* 触摸屏镜像修正：校准后固件的系数是 px=239-rawx / py=319-rawy
                         * （因为校准时我们把像素坐标当成 ADC 原始值喂进去了），
                         * 所以这里先把"屏幕像素"翻成 raw 再进控制器，点击才会落在手指位置。*/
                        ak_ts_tx = x; ak_ts_ty = y;
                        /* 落笔时长一律按"至少 60ms"折算成节拍：节拍周期可调（HJX_TICK_MS），
                         * 固定按节拍数算会让节拍变快时点击短到固件采样不到。 */
                        if (hd < 1) hd = 1;
                        {
                            int need = (ak_intc.ms > 0) ? (60 / ak_intc.ms + 1) : hd;
                            if (hd < need) hd = need;
                        }
                        ak_ctl_pen_ticks = hd * 6;   /* 兜底上限：固件万一不采样，6 倍最短时长后强制抬笔 */
                        ak_ctl_pen_min = hd;
                        ak_ctl_pen_elapsed = 0;
                        ak_ctl_pen_samples = 0;
                        fprintf(stderr, "[ctl] tap %d,%d (min %d ticks)\n", x, y, hd);
                    } else if (sscanf(line, "fbreg %x", &x) == 1) {
                        if (ak_lcd_reg_p) ak_reg_write(ak_lcd_reg_p, 0x18, (uint32_t)x, 4);
                        fprintf(stderr, "[ctl] fbreg %08x\n", x);
                    } else if (sscanf(line, "pwkey %d", &x) == 1) {
                        /* 节拍长度取 HJX_TICK_MS（默认 10ms）：之前硬按 10ms 算，
                         * TICK_MS=5 时"长按 6 秒"实际只按了 3 秒，永远到不了关机阈值。 */
                        int tm = 10;
                        const char *ts = ak_env("HJX_TICK_MS");
                        if (ts && *ts) tm = atoi(ts);
                        if (tm <= 0) tm = 10;
                        if (x > 0) ak_ctl_pw_until = ak_ticks_now() + (unsigned)(x / tm + 1);
                        fprintf(stderr, "[ctl] pwkey %d ms (tick=%dms -> %u 拍)\n", x, tm, (unsigned)(x / tm + 1));
                    } else if (sscanf(line, "mkeydown %d", &x) == 1) {
                        had_in = 1;
                        if (x >= 0 && x < 6) { ak_ctl_mkey = x; ak_ctl_mkey_down = 1;
                                               ak_mkey_consumed = 0; ak_ctl_mkey_t0 = ak_ticks_now(); }
                        fprintf(stderr, "[ctl] mkeydown %d\n", x);
                    } else if (!strncmp(line, "mkeyup", 6)) {
                        had_in = 1;
                        fprintf(stderr, "[ctl] mkeyup %d consumed=%d\n", ak_ctl_mkey, ak_mkey_consumed);
                        if (ak_mkey_consumed || ak_ctl_mkey < 0) {
                            ak_ctl_mkey = -1; ak_ctl_mkey_t0 = 0; ak_ctl_mkey_down = 0; ak_mkey_consumed = 0;
                        } else {
                            /* 还没被扫到就松手（快速点按）：退回脉冲模式，按住直到固件读到，避免丢键 */
                            ak_ctl_mkey_down = 0; ak_mkey_consumed = 0;
                            ak_ctl_mkey_t0 = ak_ticks_now();
                        }
                    } else if (sscanf(line, "mkey %d", &x) == 1) {
                        had_in = 1;
                        if (x >= 0 && x < 6) { ak_ctl_mkey = x; ak_ctl_mkey_t0 = ak_ticks_now(); }
                        fprintf(stderr, "[ctl] mkey %d\n", x);
                    } else if (sscanf(line, "pen down %d %d", &x, &y) == 2) {
                        had_in = 1;
                        ak_ts_tx = x; ak_ts_ty = y;
                        ak_ctl_pen_hold = 1; ak_ctl_pen_ticks = 0;
                        fprintf(stderr, "[ctl] pen down %d,%d\n", x, y);
                    } else if (sscanf(line, "pen move %d %d", &x, &y) == 2) {
                        had_in = 1;
                        ak_ts_tx = x; ak_ts_ty = y;
                        fprintf(stderr, "[ctl] pen move %d,%d\n", x, y);
                    } else if (strstr(line, "pen up")) {
                        had_in = 1;
                        ak_ctl_pen_hold = 0; ak_ctl_pen_ticks = 0;
                        fprintf(stderr, "[ctl] pen up\n");
                    } else if (sscanf(line, "nlog %d", &x) == 1) {
                        ak_nlog = x ? 1 : 0;
                        fprintf(stderr, "[ctl] nlog %d\n", ak_nlog);
                    } else if (sscanf(line, "rtcep %d", &x) == 1) {
                        ak_rtc_epoch = (uint32_t)x; ak_rtc_set = (uint32_t)x; ak_rtc_bcd = 0;
                        fprintf(stderr, "[ctl] rtcep %u\n", ak_rtc_epoch);
                    } else if (sscanf(line, "rtcset %d", &x) == 1) {
                        ak_rtc_fixed = (uint32_t)x;
                        fprintf(stderr, "[ctl] rtcset %u\n", ak_rtc_fixed);
                    } else if (sscanf(line, "rtcbcd %d", &x) == 1) {
                        ak_rtc_bcd = x;
                        fprintf(stderr, "[ctl] rtcbcd %d\n", x);
                    } else if (sscanf(line, "vk %x", &x) == 1) {
                        ak_vk_code = x;
                        fprintf(stderr, "[ctl] vk %02x\n", x);
                    } else if (sscanf(line, "execlog %d", &x) == 1) {
                        /* 纯诊断：运行时开/关 exec 轨迹（日志项由 -d 预置，这里只切换开关） */
                        {
                            extern unsigned qemu_loglevel;
                            extern bool qemu_set_log(int, Error **);
                            Error *e = NULL;
                            unsigned cur = qemu_loglevel;
                            int nv = x ? (int)(cur | CPU_LOG_EXEC)
                                       : (int)(cur & ~CPU_LOG_EXEC);
                            qemu_set_log(nv, &e);
                            fprintf(stderr, "[ctl] execlog %d (0x%x -> 0x%x)%s\n",
                                    x, cur, qemu_loglevel, e ? " ERR" : "");
                        }
                    } else if (sscanf(line, "memsave %x %d %511s", &x, &y, nm) == 3) {
                        /* 纯诊断：把一段客户机物理内存原样存到宿主文件（只读，不改客户机状态） */
                        if (y > 0 && y <= (64 << 20)) {
                            uint8_t *b = g_malloc((size_t)y);
                            cpu_physical_memory_read((hwaddr)x, b, (size_t)y);
                            FILE *of = fopen(nm, "wb");
                            if (of) {
                                size_t wr = fwrite(b, 1, (size_t)y, of);
                                fclose(of);
                                fprintf(stderr, "[ctl] memsave %08x %d -> %s (%zu)\n",
                                        (unsigned)x, y, nm, wr);
                            } else {
                                fprintf(stderr, "[ctl] memsave 打开失败 %s\n", nm);
                            }
                            g_free(b);
                        }
                    } else if (sscanf(line, "dump %x %d", &x, &y) == 2) {
                        uint32_t buf[8];
                        for (int q = 0; q + 4 <= y && q < 32; q += 4) {
                            cpu_physical_memory_read((hwaddr)(x + q), &buf[q/4], 4);
                        }
                        fprintf(stderr, "[dump] %08x:", (unsigned)x);
                        for (int q = 0; q + 4 <= y && q < 32; q += 4)
                            fprintf(stderr, " %08x", (unsigned)buf[q/4]);
                        fprintf(stderr, "\n");
                    } else if (sscanf(line, "poke %x %x", &x, &y) == 2) {
                        /* 纯诊断用：把一个 32 位字写进指定物理地址，只在调试实例里试假设用，
                         * 不作为交付特性（交付仍要求不 patch 固件/不改客户机状态）。*/
                        uint32_t dv = (uint32_t)y;
                        cpu_physical_memory_write((hwaddr)x, &dv, 4);
                        fprintf(stderr, "[ctl] poke %08x <- %08x\n", (unsigned)x, (unsigned)dv);
                    } else if (sscanf(line, "keyp %x", &pin) == 1) {
                        had_in = 1;
                        ak_ctl_keypin = pin; ak_ctl_key_hold = 1; ak_ctl_key_ticks = 0;
                        ak_key_press_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
                        ak_key_low_until_ns = 0;
                        fprintf(stderr, "[ctl] keyp %02x (按住)\n", pin);
                    } else if (strstr(line, "keyr")) {
                        int64_t now = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
                        int64_t need = ak_key_press_ns + (int64_t)ak_key_min_ms() * 1000000LL;
                        ak_ctl_key_hold = 0; ak_ctl_key_ticks = 0;
                        /* 按得太短：先把引脚继续拉低到最短按住时间，避免固件一次都没采样到 */
                        ak_key_low_until_ns = (now < need) ? need : 0;
                        fprintf(stderr, "[ctl] keyr (松开, 补 %" PRId64 "ms)\n",
                                ak_key_low_until_ns ? (ak_key_low_until_ns - now) / 1000000 : 0);
                    } else if (sscanf(line, "key %x", &pin) == 1) {
                        had_in = 1;
                        ak_ctl_keypin = pin; ak_ctl_key_hold = 0; ak_ctl_key_ticks = 0;
                        ak_key_low_until_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) +
                                              (int64_t)ak_key_min_ms() * 1000000LL;
                        fprintf(stderr, "[ctl] key %02x\n", pin);
                    } else if (sscanf(line, "wkey %x %x", &pin, &x2h) >= 1) {
                        ak_wkey_code = (int)pin;
                        ak_wkey_icon = x2h ? (int)x2h - 1 : -1;   /* 第二个参数 = 图标序号+1 */
                        fprintf(stderr, "[ctl] wkey %02x icon=%d win=%08x\n",
                                pin, ak_wkey_icon, ak_wkey_win);
                    } else if (sscanf(line, "drag %d %d %d %d %d", &x, &y, &hd, &x2h, &y2h) >= 4) {
                        had_in = 1;
                        ak_ctl_dx1 = x; ak_ctl_dy1 = y;
                        ak_ctl_dx2 = hd; ak_ctl_dy2 = x2h;
                        /* 第 5 个数可指定插值步数（拍），不传就按 8 拍≈80ms，拖动更跟手 */
                        ak_ctl_dtot = (y2h > 0 && y2h <= 60) ? y2h : 8;
                        ak_ctl_ddone = 0;
                        fprintf(stderr, "[ctl] drag %d,%d -> %d,%d steps=%d\n", x, y, hd, x2h, ak_ctl_dtot);
                    } else if (strstr(line, "stat")) {
                        /* 诊断（续五十一）：打印"来宾虚拟时间 / 宿主真实时间"，
                           用来量化模拟器跑得快不快（与画面停在哪个页面无关）。 */
                        static int64_t sv0, sr0;
                        int64_t v = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
                        int64_t r = qemu_clock_get_ns(QEMU_CLOCK_REALTIME);
                        if (!sv0) { sv0 = v; sr0 = r; }
                        {
                            double vs = (double)(v - sv0) / 1e9;
                            double rs = (double)(r - sr0) / 1e9;
                            fprintf(stderr, "[stat] virt=%.3fs real=%.3fs speed=%.3fx ticks=%llu\n",
                                    vs, rs, rs > 0 ? vs / rs : 0.0,
                                    (unsigned long long)AKHT);
                            fprintf(stderr, "[nand] pages=%llu bytes=%llu\n",
                                    (unsigned long long)ak_nand_pages,
                                    (unsigned long long)ak_nand_bytes);
                        }
                    } else if (strcmp(line, "pwdown") == 0) {
                        ak_ctl_pw_hold = 1;
                        fprintf(stderr, "[ctl] 电源键按住\n");
                    } else if (strcmp(line, "nandreload") == 0) {
                        ak_nand_reload_fwd();
                    } else if (strncmp(line, "usb", 3) == 0 &&
                               (line[3] == 0 || line[3] == ' ')) {
                        ak_usb_conn = atoi(line + 3) ? 1 : 0;
                        fprintf(stderr, "[ctl] USB %s\n", ak_usb_conn ? "插上（检测脚=高）" : "拔下");
                    } else if (strcmp(line, "pwup") == 0) {
                        ak_ctl_pw_hold = 0;
                        ak_ctl_pw_until = 0;
                        fprintf(stderr, "[ctl] 电源键松开\n");
                    } else if (strncmp(line, "fbraw ", 6) == 0 &&
                               sscanf(line, "fbraw %x %63s %lx", &x, nm, &rl) >= 2) {
                        unsigned long ln = rl ? rl : 320ul * 240ul * 3;
                        uint8_t *b;
                        char pp[600];
                        if (ln > (32ul << 20)) ln = 32ul << 20;
                        b = g_malloc(ln);
                        cpu_physical_memory_read((hwaddr)(uint32_t)x, b, ln);
                        snprintf(pp, sizeof(pp), "%s/%s.raw", e_od ? e_od : "/tmp", nm);
                        {
                            FILE *o = fopen(pp, "wb");
                            if (o) { fwrite(b, 1, ln, o); fclose(o); }
                        }
                        g_free(b);
                        rl = 0;
                        fprintf(stderr, "[ctl] fbraw %08x len=%lu -> %s\n", x, ln, pp);
                    } else if (strstr(line, "shot")) {
                        /* 输入 + 取帧同批到达时，本拍先把输入生效、下一拍再拍快照，
                         * 否则会拍到"点击之前"的那一帧（旧实现靠前端 sleep 120ms 掩盖）。 */
                        ak_shot_pending = had_in ? 2 : 1;
                    }
                }
                fclose(cf);
                ctl_off = ctl_end;   /* 记住已消费到的位置，不删文件 */
            }
            if (!e_kb) ak_wkey_inject();
            if (e_kb && AKHT < 40) ak_kb_install_stub();
            if (ak_kb_ticks > 0 && --ak_kb_ticks <= 0) ak_kb_code = 0xff;
            /* 取帧触发：默认"收到就拍"，不再等奇偶拍、不再要求连续两拍一致
             * （旧行为 = HJX_SHOT_STRICT=1，仅用于取证/复现历史现象）。
             * 两拍一致是调试用的启发式，不是 LCD 硬件语义，放到正常路径上白等 10 ms。 */
            if (ak_shot_pending == 2) {
                ak_shot_pending = 1;      /* 让输入先在本拍生效，下一拍再取 */
            } else if (ak_shot_pending && (ak_shot_strict ? ((AKHT % 2) == 1) : 1)) {
        const char *od = e_od;
        static uint8_t cb_prev[320 * 240 * 3], cb_cur[320 * 240 * 3];
        static int have_prev = 0;
        int64_t t_snap0 = qemu_clock_get_ns(QEMU_CLOCK_REALTIME);
        ak_fb_snapshot(cb_cur);
        if (e_shotstat) ak_shot_t_snap += qemu_clock_get_ns(QEMU_CLOCK_REALTIME) - t_snap0;
        /* HJX_SHOT_FAST=1：不等"两拍一致"，这拍直接落盘。
           时钟页/滚动这类每秒都在变的画面，等稳定会拖到 0.3~1 秒才出一帧，
           前端看起来就是"秒数不是每秒都刷新"。 */
        if (od && *od && (e_shotfast || !ak_shot_strict)) {
            char p2[600];
            int64_t tw0 = qemu_clock_get_ns(QEMU_CLOCK_REALTIME);
            snprintf(p2, sizeof(p2), "%s/now.raw", od);
            FILE *o = fopen(p2, "wb");
            if (o) { fwrite(cb_cur, 1, sizeof(cb_cur), o); fclose(o); }
            if (e_shotstat) {
                ak_shot_t_write += qemu_clock_get_ns(QEMU_CLOCK_REALTIME) - tw0;
                ak_shot_n++;
                if ((ak_shot_n % 40) == 0)
                    fprintf(stderr, "[shotstat] n=%d 快照均 %.2f ms 落盘均 %.2f ms\n",
                            ak_shot_n, ak_shot_t_snap / 1e6 / ak_shot_n,
                            ak_shot_t_write / 1e6 / ak_shot_n);
            }
            snprintf(p2, sizeof(p2), "%s/now.ok", od);
            o = fopen(p2, "w");
            if (o) { fputs("ok\n", o); fclose(o); }
            ak_shot_pending = 0; have_prev = 0;
        } else if (have_prev && memcmp(cb_prev, cb_cur, sizeof(cb_cur)) == 0 && od && *od) {
            char p2[600];
            snprintf(p2, sizeof(p2), "%s/now.raw", od);
            FILE *o = fopen(p2, "wb");
            if (o) { fwrite(cb_cur, 1, sizeof(cb_cur), o); fclose(o); }
            snprintf(p2, sizeof(p2), "%s/now.ok", od);
            o = fopen(p2, "w");
            if (o) { fputs("ok\n", o); fclose(o); }
            fprintf(stderr, "[ctl] shot\n");
            ak_shot_pending = 0; have_prev = 0;
        } else {
            memcpy(cb_prev, cb_cur, sizeof(cb_cur));
            have_prev = 1;
        }
    }
    if (ak_ctl_dtot > 0) {
                ak_ctl_ddone++;
                int t100 = ak_ctl_ddone * 100 / ak_ctl_dtot;
                ak_ts_tx = ak_ctl_dx1 + (ak_ctl_dx2 - ak_ctl_dx1) * t100 / 100;
                ak_ts_ty = ak_ctl_dy1 + (ak_ctl_dy2 - ak_ctl_dy1) * t100 / 100;
                ak_ctl_pen_ticks = 6;
                if (ak_ctl_ddone >= ak_ctl_dtot) ak_ctl_dtot = 0;
            }
        }
    }
    /* HJX_TCALOFF=1：周期性把触摸校准系数块（0x306DFFB4, 32 字节）清零，
     * 固件换算函数 0x3015B188 在 k[0x18]==0 时直接返回"不换算"，等价于原样当坐标。*/
    /* HJX_TCALID=1：把校准系数块改成"恒等映射"（px=raw, py=raw），
     * 这样注入的像素坐标就是屏幕坐标，不需要用户自己猜镜像。*/
    if (ak_env("HJX_TCALID") && (AKHT % 5) == 0) {
        uint32_t k[7] = {65536, 0, 0, 0, 65536, 0, 65536};
        for (int i = 0; i < 7; i++)
            cpu_physical_memory_write(0x306DFFB4ULL + i * 4, &k[i], 4);
    }
    if (ak_env("HJX_TCALOFF") && (AKHT % 5) == 0) {
        static const uint32_t zero32 = 0;
        for (int i = 0; i < 8; i++)
            cpu_physical_memory_write(0x306DFFB4ULL + i * 4, &zero32, 4);
    }
    /* 调试：周期把 LCD 帧缓冲（0x3068B9B0, 320x240 RGB888）落盘，用来"看屏幕"。
     * HJX_FBDUMP=<目录> 时每 20 个节拍写一次 fb.<n>.raw。 */
    {
        const char *fd = ak_env("HJX_FBDUMP");
        if (fd && *fd && (AKHT % 10) == 0) {
            static uint8_t fbuf[320 * 240 * 3], prev[320 * 240 * 3];
            static int frames;
            char path[512];
            ak_fb_snapshot(fbuf);
            if (memcmp(fbuf, prev, sizeof(fbuf)) != 0 && frames < 400) {
                memcpy(prev, fbuf, sizeof(fbuf));
                snprintf(path, sizeof(path), "%s/frame%03d.raw", fd, frames++);
                FILE *f = fopen(path, "wb");
                if (f) { fwrite(fbuf, 1, sizeof(fbuf), f); fclose(f); }
            }
        }
    }
    /* 调试：周期把一段 RAM 落盘。HJX_MEMDUMP="addr:len:path"，如 0x306DFFB4:64:work/cal.bin */
    {
        const char *md = ak_env("HJX_MEMDUMP");
        if (md && *md && (AKHT % 20) == 0) {
            static uint64_t a; static int len; static char path[256];
            if (!path[0]) {
                char buf[512]; snprintf(buf, sizeof(buf), "%s", md);
                char *c1 = strchr(buf, ':'), *c2 = c1 ? strchr(c1 + 1, ':') : NULL;
                if (c1 && c2) { *c1 = 0; *c2 = 0; a = strtoull(buf, NULL, 0); len = atoi(c1 + 1);
                                snprintf(path, sizeof(path), "%s", c2 + 1); }
            }
            if (len > 0 && len <= 4096) {
                static uint8_t mb[4096];
                cpu_physical_memory_read(a, mb, len);
                FILE *f = fopen(path, "wb");
                if (f) { fwrite(mb, 1, len, f); fclose(f); }
            }
        }
    }
    if (!ak_in_harness) ak_intc_update();
    /* HJX_PCSP="lo:hi"：PC 落在该区间时打印 SP 附近的几个字（不用 GDB 也能抓到固件栈里的值） */
    {
        const char *ps = ak_env("HJX_PCSP");
        if (ps && *ps && first_cpu) {
            CPUARMState *e = (CPUARMState *)cpu_env(first_cpu);
            unsigned pc = (unsigned)e->regs[15];
            static unsigned lo, hi;
            if (!lo) { char b[64]; snprintf(b, sizeof(b), "%s", ps); char *c = strchr(b, ':');
                       if (c) { *c = 0; lo = strtoul(b, NULL, 0); hi = strtoul(c + 1, NULL, 0); } }
            if (pc >= lo && pc < hi) {
                static unsigned long long n2;
                if ((n2++ % 4) == 0) {
                    uint32_t w[8];
                    unsigned sp = (unsigned)e->regs[13];
                    cpu_physical_memory_read(sp, w, sizeof(w));
                    fprintf(stderr, "[pcsp] pc=%08x sp=%08x | %08x %08x %08x %08x %08x %08x\n",
                            pc, sp, w[0], w[1], w[2], w[3], w[4], w[5]);
                }
            }
        }
    }

    if (ak_in_harness) return;
    if (ak_intc.ms > 0) {
        int64_t next = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + (int64_t)ak_intc.ms * SCALE_MS;
        if (ak_intc.ticks == 1) {
            next += (int64_t)ak_intc.phase_us * 1000;   /* 首次节拍加相位偏移 */
        }
        timer_mod(ak_intc.tick, next);
    }
}

/* ---- 调试：播放启动后延时转储 DSP 镜像（HJX_DSPRAM2=<文件> + HJX_DSPRAM2_MS=<毫秒>）
 * HJX_DSPRAM 是在 0x7659←1 那一瞬间转储，此时数据流还没开始灌；
 * 想在"放了一会儿"之后看 DSP 内存里到底进了什么，用这一组。 */
static char ak_dspram2_path[256];
static int ak_dspram2_ms, ak_dspram2_done;
static int64_t ak_dspram2_t0 = -1;

/* ---- 调试：DSP 内存时间序列（HJX_DSPSEQ=<前缀> + HJX_DSPSEQ_MS=<间隔ms> +
 * HJX_DSPSEQ_N=<帧数，默认 40>）。与 HJX_DSPRAM2 不同，它不依赖"启动"事件，
 * 从上电就开始按固定间隔整块转储，用来观察数据区随时间的逐帧变化。 */
static char ak_dspseq_prefix[256];
static int ak_dspseq_ms, ak_dspseq_n = 40, ak_dspseq_i;
static int64_t ak_dspseq_next = -1;

static void ak_harness_cb(void *opaque)
{
    ak_in_harness = 1;
    ak_hphase++;
    ak_tick_cb(opaque);
    ak_in_harness = 0;
    if (ak_dspseq_prefix[0] && ak_dspseq_n > 0) {
        int64_t now = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL);
        if (ak_dspseq_next < 0) {
            ak_dspseq_next = now + ak_dspseq_ms;
        } else if (now >= ak_dspseq_next && ak_dspseq_i < ak_dspseq_n) {
            char p[300];
            FILE *sf;
            snprintf(p, sizeof(p), "%s-%03d.bin", ak_dspseq_prefix, ak_dspseq_i);
            sf = fopen(p, "wb");
            if (sf) {
                fwrite(ak_dsp_ram, 1, sizeof(ak_dsp_ram), sf);
                fclose(sf);
            }
            fprintf(stderr, "[dspseq] #%d t=%lld ms -> %s (ptr=%04x)\n",
                    ak_dspseq_i, (long long)now, p, (unsigned)ak_dsp_ptr);
            ak_dspseq_i++;
            ak_dspseq_next += ak_dspseq_ms;
        }
    }
    if (ak_dspram2_path[0] && !ak_dspram2_done && ak_dspram2_t0 > 0) {
        int64_t now = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL);
        if (now - ak_dspram2_t0 >= ak_dspram2_ms) {
            FILE *rf = fopen(ak_dspram2_path, "wb");
            if (rf) {
                fwrite(ak_dsp_ram, 1, sizeof(ak_dsp_ram), rf);
                fclose(rf);
            }
            ak_dspram2_done = 1;
            fprintf(stderr, "[dspram2] 已转储 %s（启动后 %d ms，ptr=%04x）\n",
                    ak_dspram2_path, ak_dspram2_ms, (unsigned)ak_dsp_ptr);
        }
    }
    timer_mod(ak_harness_timer,
              qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + (int64_t)10 * SCALE_MS);
}

/* ---- 调试：周期性 PC 采样（HJX_PCSAMPLE=<ms>），用来抓“卡在哪” ---- */
static QEMUTimer *ak_pcsamp;
static int ak_pcsamp_ms;
static void ak_pcsamp_cb(void *opaque)
{
    CPUState *cs = qemu_get_cpu(0);
    if (cs) {
        CPUARMState *e = (CPUARMState *)cpu_env(cs);
        static unsigned long long n;
        fprintf(stderr, "[pcs] #%llu pc=%08x cpsr=%08x mode=%02x lr=%08x sp=%08x r0=%08x\n",
                n++, (unsigned)e->regs[15], (unsigned)e->uncached_cpsr,
                (unsigned)(e->uncached_cpsr & 0x1f), (unsigned)e->regs[14],
                (unsigned)e->regs[13], (unsigned)e->regs[0]);
    }
    if (ak_pcsamp_ms > 0) {
        timer_mod(ak_pcsamp, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL)
                  + (int64_t)ak_pcsamp_ms * SCALE_MS);
    }
}

/* ---- 调试：内存写观察（HJX_MEMWATCH="addr:len:path[:us]"）
 * 用虚拟时钟轮询比对，发现内容变化就记下偏移/新旧值/当前 PC。
 * 只做观察，不改变固件任何行为。 */
static QEMUTimer *ak_memwt;
static hwaddr ak_memwt_a;
static int ak_memwt_len, ak_memwt_us;
static char ak_memwt_path[256];
static uint8_t *ak_memwt_prev, *ak_memwt_cur;
static void ak_memwt_cb(void *opaque)
{
    if (ak_memwt_len > 0 && ak_memwt_prev && ak_memwt_cur) {
        cpu_physical_memory_read(ak_memwt_a, ak_memwt_cur, ak_memwt_len);
        if (memcmp(ak_memwt_prev, ak_memwt_cur, ak_memwt_len) != 0) {
            CPUState *cs = qemu_get_cpu(0);
            CPUARMState *e = cs ? (CPUARMState *)cpu_env(cs) : NULL;
            FILE *f = fopen(ak_memwt_path, "a");
            if (f) {
                int i, n = 0;
                fprintf(f, "t=%" PRId64 "us", qemu_clock_get_us(QEMU_CLOCK_VIRTUAL));
                for (i = 0; i < ak_memwt_len && n < 4; i++) {
                    if (ak_memwt_prev[i] != ak_memwt_cur[i]) {
                        fprintf(f, " [%04x]%02x->%02x", i, ak_memwt_prev[i], ak_memwt_cur[i]);
                        n++;
                    }
                }
                fprintf(f, " pc=%08x lr=%08x\n",
                        e ? (unsigned)e->regs[15] : 0U, e ? (unsigned)e->regs[14] : 0U);
                fclose(f);
            }
            memcpy(ak_memwt_prev, ak_memwt_cur, ak_memwt_len);
        }
    }
    if (ak_memwt_us > 0) {
        timer_mod(ak_memwt, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + (int64_t)ak_memwt_us * 1000);
    }
}

/* 把 0x30158A94（取键函数入口）改成：
 *   ldr r0, =MAGIC ; ldr r0,[r0] ; bx lr
 * 于是固件的取键路径不再依赖 GPIO 引脚，任意键码都能送进去。 */
static void ak_kb_install_stub(void)
{
    static int done;
    uint8_t code[20];
    uint32_t w;
    unsigned pg = 0;
    if (done) return;
    done = 1;
    w = 0xE59F0004u; memcpy(code +  0, &w, 4);   /* ldr r0, [pc, #4] */
    w = 0xE5900000u; memcpy(code +  4, &w, 4);   /* ldr r0, [r0]     */
    w = 0xE12FFF1Eu; memcpy(code +  8, &w, 4);   /* bx lr            */
    w = (uint32_t)AK_KB_BASE; memcpy(code + 12, &w, 4);
    code[16] = 0; code[17] = 0; code[18] = 0; code[19] = 0;
    cpu_physical_memory_write(0x30158A94ULL, code, 20);
    cpu_physical_memory_read(0x30158A94ULL, code, 4);
    memcpy(&pg, code, 4);
    fprintf(stderr, "[kb] stub @30158a94 = %08x (期望 e59f0004)\n", pg);
}

static void ak_intc_reset_state(void)
{
    ak_intc.pending = 0;
    ak_intc.mask = 0xFFFFFFFFu;
    ak_intc.mask2 = 0xFFFFFFFFu;
    ak_intc.ticks = 0;
    ak_intc.bit = 9;
    ak_intc.ms = 0;   /* 默认不起节拍：节拍是前沿实验项，用 HJX_TICK_MS=10 打开 */
    ak_intc.phase_us = 3700;   /* 首拍相位：真实自由运行定时器不会和代码对齐 */
    {
        const char *b = ak_env("HJX_TICK_BIT");
        const char *m = ak_env("HJX_TICK_MS");
        if (b && *b) ak_intc.bit = atoi(b);
    {
        const char *a = ak_env("HJX_AUIRQ");
        ak_auirq_ms = (a && *a) ? atoi(a) : 0;
        {
            const char *bb = ak_env("HJX_AUIRQBITS");
            if (bb && *bb) ak_auirq_bits = (uint32_t)strtoul(bb, NULL, 0);
        }
    }
        if (m && *m) ak_intc.ms = atoi(m);
        const char *ph = ak_env("HJX_TICK_PHASE_US");
        if (ph && *ph) ak_intc.phase_us = atoi(ph);
    }
    if (ak_intc.irq) {
        qemu_set_irq(ak_intc.irq, 0);
    }

}

/* ---------------- 通用外设寄存器堆（记录访问画像，写入可回读） ---------- */
static uint32_t ak_pio_regs[AK_PERIPH_SIZE / 4];
static uint16_t ak_pio_seen[AK_PERIPH_SIZE / 4];

static FILE *ak_mmio_fp;
static int ak_hdr(void)
{
    const char *s = ak_env("HJX_HDRSTRIP");   /* 默认开：头 0x24 是真实装载器语义 */
    return !(s && *s == '0');
}
static uint32_t ak_cpu_pc(void)
{
    CPUState *cs = qemu_get_cpu(0);
    if (!cs) return 0;
    return (uint32_t)((CPUARMState *)cpu_env(cs))->regs[15];
}
static uint32_t ak_cpu_lr(void)
{
    CPUState *cs = qemu_get_cpu(0);
    if (!cs) return 0;
    return (uint32_t)((CPUARMState *)cpu_env(cs))->regs[14];
}
static uint32_t ak_cpu_cpsr(void)
{
    CPUState *cs = qemu_get_cpu(0);
    if (!cs) return 0;
    return (uint32_t)((CPUARMState *)cpu_env(cs))->uncached_cpsr;
}
static uint32_t ak_cpu_reg(int n)
{
    CPUState *cs = qemu_get_cpu(0);
    if (!cs || n < 0 || n > 15) return 0;
    return (uint32_t)((CPUARMState *)cpu_env(cs))->regs[n];
}
static void ak_mmio_log(const char *op, hwaddr off, uint64_t val, unsigned size)
{
    if (!ak_mmio_fp) {
        const char *f = ak_env("HJX_MMIO_LOG");
        if (!f || !*f) return;
        ak_mmio_fp = fopen(f, "w");
        if (!ak_mmio_fp) return;
    }
    fprintf(ak_mmio_fp, "%s %08x %08x pc=%08x\n", op, (unsigned)off,
            (unsigned)val, (unsigned)ak_cpu_pc());
    fflush(ak_mmio_fp);
}

static uint64_t ak_pio_read(void *opaque, hwaddr off, unsigned size)
{
    uint32_t idx = (uint32_t)(off & (AK_PERIPH_SIZE - 1)) / 4;
    uint32_t v = 0;

    if (size == 4 && (off == 0x14 || off == 0x18 || off == 0x1c)) {
        v = (off == 0x14) ? ak_intc.pending
          : (off == 0x18) ? ak_intc.mask : ak_intc.mask2;
        /* 读值必须在算出之后再记日志，否则 MMIO 日志里所有读都显示 0
         * （历史上的“固件从没看到挂起位”就是这个假象）。 */
        if (ak_env("HJX_MMIO_LOG")) {
            ak_mmio_log("R", off, v, size);
        }
        memcpy((uint8_t *)&ak_pio_regs[idx], &v, 4);
        /* 试验开关：挂起字“读清”（部分 INTC 就这么做；也用来验证节拍是否会
         * 因为没人 ack 而变成中断风暴） */
        if (off == 0x14 && ak_env("HJX_INTC_RC")) {
            ak_intc.pending = 0;
            ak_intc_update();
        }
        return v;
    }
    if (ak_env("HJX_MMIO_LOG")) {
        ak_mmio_log("R", off, 0, size);
    }
    memcpy(&v, (uint8_t *)&ak_pio_regs[idx], size);
    if (ak_env("HJX_TRACE") && ak_pio_seen[idx] < 2) {
        fprintf(stderr, "PIO R %06x %u = %08x can_io=%d\n", (unsigned)off, size,
                (unsigned)v, first_cpu ? (int)first_cpu->neg.can_do_io : -1);
        ak_pio_seen[idx]++;
    }
    switch (size) {
    case 1: return v & 0xff;
    case 2: return v & 0xffff;
    default: return v;
    }
}

static void ak_pio_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    uint32_t idx = (uint32_t)(off & (AK_PERIPH_SIZE - 1)) / 4;

    if (ak_env("HJX_MMIO_LOG")) {
        ak_mmio_log("W", off, val, size);
    }
    /* HJX_DSPREG=1：在写 DSP 地址口（0x20050000+0x20）时打印下载流解析器
     * （0x3018CA90，r4=缓冲基址、r5=段内偏移）的寄存器值与该段数据头 16 字节，
     * 用来判断"送到 DSP 的数据为什么是零"到底是缓冲区本身为 0 还是别的环节。
     * 只在显式开启时输出，默认完全不影响行为。 */
    if (off == 0x50020 && ak_env("HJX_DSPREG")) {
        uint32_t r4 = ak_cpu_reg(4), r5 = ak_cpu_reg(5), r6 = ak_cpu_reg(6);
        uint8_t pb[16];
        int k;
        if (address_space_rw(&address_space_memory, r4 + r5,
                             MEMTXATTRS_UNSPECIFIED, pb, sizeof(pb), false) != MEMTX_OK)
            memset(pb, 0xcc, sizeof(pb));
        {
            uint32_t ret = 0, spv = ak_cpu_reg(13);
            /* 0x301924AC 用 mov lr,#0x20000000 当暂存，LR 已被破坏；
             * 真正返回地址压在栈上（0x301924A8 起手 str lr,[sp,#-4]!）。 */
            if (address_space_rw(&address_space_memory, spv,
                                 MEMTXATTRS_UNSPECIFIED, (uint8_t *)&ret, 4, false) != MEMTX_OK)
                ret = 0xdeadbeef;
            fprintf(stderr, "[dspseg] pc=%08x ret=%08x addr=%04x src=%08x len=%u head=",
                    (unsigned)ak_cpu_pc(), (unsigned)ret, (unsigned)val,
                    (unsigned)(r4 + r5), (unsigned)r6);
        }
        for (k = 0; k < (int)sizeof(pb); k++) fprintf(stderr, "%02x", pb[k]);
        fprintf(stderr, "\n");
        /* HJX_DSPDUMP=<文件>：把 0x400E（PCM 段）在下载那一刻的源数据整段落盘，
         * 用来判断"固件当时喂给 DSP 的到底是零还是正弦波"。 */
        {
            const char *dp = ak_env("HJX_DSPDUMP");
            if (dp && *dp && val == 0x400e) {
                static uint8_t big[40960];
                FILE *df = fopen(dp, "wb");
                if (df) {
                    uint32_t n = 27152;
                    if (n > sizeof(big)) n = sizeof(big);
                    if (address_space_rw(&address_space_memory, r4 + r5 + 4,
                                         MEMTXATTRS_UNSPECIFIED, big, n, false) == MEMTX_OK)
                        fwrite(big, 1, n, df);
                    fclose(df);
                }
            }
        }
    }

    if (off == 0x50020) {
        ak_dsp_lastaddr = (uint32_t)val;
        ak_dsp_rd = (val & 0x400000u) != 0;
        if (!ak_dsp_rd) {
            ak_dsp_ptr = (uint32_t)val & 0xffff;
            ak_dsp_phase = 0;
        }
    } else if (off == 0x50024 && !ak_dsp_rd) {
        /* 下载流落地（只镜像，不参与行为）
         * 语义按固件下载例程 0x3018CA90 逐条还原（见排障记录续一百一十七）：
         *   - 地址寄存器写 0x4000 以上：每次数据写 = 1 个 16 位元素（2 字节，高字节在前）
         *   - 地址寄存器写 0x4000 以下：每个元素 = 先写 16 位（2 字节，高字节在前）、
         *     再写 1 个字节，共 3 字节；用 ak_dsp_phase 记住当前在半个元素的位置
         *   - 地址 0 是"定位跳过"伪操作：跳过 (val&0xffff)*3 字节 */
        if (ak_dsp_lastaddr == 0) {
            ak_dsp_ptr += (uint32_t)(val & 0xffff) * 3u;   /* 定位跳过 */
        } else if (ak_dsp_ptr >= 0x4000) {
            ak_dsp_ram[ak_dsp_ptr & 0xffff] = (uint8_t)((val >> 8) & 0xff);
            ak_dsp_ram[(ak_dsp_ptr + 1) & 0xffff] = (uint8_t)(val & 0xff);
            ak_dsp_ptr += 2;
        } else if (ak_dsp_phase == 0) {
            ak_dsp_ram[ak_dsp_ptr & 0xffff] = (uint8_t)((val >> 8) & 0xff);
            ak_dsp_ram[(ak_dsp_ptr + 1) & 0xffff] = (uint8_t)(val & 0xff);
            ak_dsp_ptr += 2;
            ak_dsp_phase = 1;
        } else {
            ak_dsp_ram[ak_dsp_ptr & 0xffff] = (uint8_t)(val & 0xff);
            ak_dsp_ptr += 1;
            ak_dsp_phase = 0;
        }
        ak_dsp_ptr &= 0xffff;
        if (ak_env("HJX_DSPDBG") && (ak_dsp_lastaddr <= 0x4010 || ak_dsp_lastaddr == 0x7514)) {
            fprintf(stderr, "[dspdbg] W addr=%04x val=%08x size=%u -> ptr now=%04x\n",
                    (unsigned)ak_dsp_lastaddr, (unsigned)val, size, (unsigned)ak_dsp_ptr);
        }
    }
    if (off == 0x50024 && ak_dsp_lastaddr == 0x7659) {
        int on = (int)(val & 1);
        if (on != ak_auirq_on) {
            ak_auirq_on = on;
            fprintf(stderr, "[auirq] 播放%s（7659<-%u）\n", on ? "启动" : "停止", (unsigned)val);
        }
        /* HJX_DSPRAM=<文件>：启动/停止那一刻把 32KB DSP 镜像整块转储 */
        {
            const char *dr = ak_env("HJX_DSPRAM");
            if (dr && *dr && on) {   /* 只在启动那一刻转储，停止会把 0x4000 段清回 0 */
                FILE *rf = fopen(dr, "wb");
                if (rf) {
                    fwrite(ak_dsp_ram, 1, sizeof(ak_dsp_ram), rf);
                    fclose(rf);
                }
                fprintf(stderr, "[dspram] 已转储 %s（ptr=%04x）\n", dr, (unsigned)ak_dsp_ptr);
            }
            if (on) {
                const char *dr2 = ak_env("HJX_DSPRAM2");
                const char *ms2 = ak_env("HJX_DSPRAM2_MS");
                if (dr2 && *dr2) {
                    pstrcpy(ak_dspram2_path, sizeof(ak_dspram2_path), dr2);
                    ak_dspram2_ms = ms2 && *ms2 ? atoi(ms2) : 3000;
                    ak_dspram2_t0 = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL);
                    ak_dspram2_done = 0;
                }
            }
        }
    }
    memcpy((uint8_t *)&ak_pio_regs[idx], &val, size);
    if (size == 4 && off == 0x14) {
        /* 实证（续二十六）：固件 ISR 在 0x3015ADA4→0x3015ADD0 把读到的挂起字
         * 原样写回 0x14（W 000014 = 00000200），这是 W1C（写 1 清）语义，
         * 不是"写入即成为新的挂起字"。按写值覆盖会让 bit9 永挂 → 中断风暴。
         * 需要旧行为（写值即挂起字）时设 HJX_INTC_SET=1。 */
        if (ak_env("HJX_INTC_SET")) {
            ak_intc.pending = (uint32_t)val;
        } else {
            ak_intc.pending &= ~(uint32_t)val;
        }
        ak_intc_update();
    } else if (size == 4 && off == 0x18) {
        uint32_t oldmask = ak_intc.mask;
        ak_intc.mask = (uint32_t)val;
        ak_intc_update();
        /* 器件语义：中断源被放行（mask 位 1→0）后，自由运行定时器才开始计数 */
        if (ak_intc.tick && ak_intc.ms > 0 &&
            (oldmask & (1u << ak_intc.bit)) && !(ak_intc.mask & (1u << ak_intc.bit))) {
            int64_t first = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) +
                            (int64_t)ak_intc.phase_us * 1000;
            timer_mod(ak_intc.tick, first);
            if (ak_env("HJX_TRACE")) {
                fprintf(stderr, "[intc] 节拍源放行 → 首次 %d us 后，周期 %d ms / IRQ%d\n",
                        ak_intc.phase_us, ak_intc.ms, ak_intc.bit);
            }
        }
    } else if (size == 4 && off == 0x1c) {
        ak_intc.mask2 = (uint32_t)val;
        ak_intc_update();
    }
    if (ak_env("HJX_INTC_TRACE") &&
        (off == 0x14 || off == 0x18 || off == 0x1c || off == 0x04)) {
        fprintf(stderr, "INTC W %06x = %08x  pc=%08x mode=%02x\n", (unsigned)off,
                (unsigned)val,
                first_cpu ? (unsigned)((CPUARMState *)cpu_env(first_cpu))->regs[15] : 0,
                first_cpu ? (unsigned)(((CPUARMState *)cpu_env(first_cpu))->uncached_cpsr & 0x1f) : 0);
    }
    if (ak_env("HJX_TRACE") && ak_pio_seen[idx] < 2) {
        fprintf(stderr, "PIO W %06x %u = %08x\n", (unsigned)off, size, (unsigned)val);
        ak_pio_seen[idx]++;
    }
}

static const MemoryRegionOps ak_pio_ops = {
    .read = ak_pio_read,
    .write = ak_pio_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};

/* ---------------------------------- UART -------------------------------- */
typedef struct AkUart {
    MemoryRegion iomem;
    CharFrontend chr;
} AkUart;

static uint64_t ak_uart_read(void *opaque, hwaddr off, unsigned size)
{
    /* +0x00 数据 / +0x0C 状态：状态恒 0 = 发送就绪，固件不会卡在轮询 */
    return 0;
}

static void ak_uart_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    AkUart *s = opaque;
    uint8_t ch = val & 0xff;

    if (off == 0 && size <= 1 && ch) {
        qemu_chr_fe_write_all(&s->chr, &ch, 1);
    }
}

static const MemoryRegionOps ak_uart_ops = {
    .read = ak_uart_read,
    .write = ak_uart_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};

/* ------------------------------ NAND 控制器 ------------------------------ */
/* 几何 / 编码实测定稿（见排障记录续十三）：
 *   页 = 2048 数据 + 64 OOB = 2112 字节；4 片 CE0..3；转储内为加密载荷，原样返回。
 *   0x000 忙位 bit29（自清）；0x014 数据口；0x150 每片 ID；0x158 启动/握手。
 *   0x104/0x108 = col 低/高；0x10C/0x110/0x114 = row 字节0/1/2；
 *   地址字低 8 位=0x62，地址字节在 bit11~18。
 *   启动字 0x158：bit30=启动，bit9=0x200，bit10/bit15=CE 掩码，bit31=完成。 */
#define AK_NAND_PAGE_DATA   2048
#define AK_NAND_PAGE_OOB    64
#define AK_NAND_PAGE_STRIDE (AK_NAND_PAGE_DATA + AK_NAND_PAGE_OOB)

typedef struct AkNand {
    AkRegFile reg;
    MemoryRegion iomem;
    uint8_t *img;
    long nlen;
    int ce;
    uint32_t row;
    uint32_t col;
    long pos;
    uint32_t fifo[8];   /* 0x100..0x11C */
    int ready;          /* 同步完成：页操作已就绪（0x90 bit6 状态位） */
    long burst_pos;     /* 同页重复 arm（多段续流）时保持页内读指针 */
    int burst_row, burst_col, burst_ce, burst_valid;
    uint32_t cmd;       /* +0x100 命令字：0x64=读页，0x19=读 spare(OOB)，0x28/0x29 待定 */
    int spare;          /* 本次启动读的是 OOB（cmd 0x19）→ 偏移 +2048 */
    int idmode;         /* 本次事务是"读芯片 ID"（地址字不符合 0x62 规律） */
    int idpos;          /* ID 字节流的输出位置 */
    int addr_marked;     /* 本次事务里已出现"页访问标志"地址字（低 8 位 0x62/0x64） */
    int wr_active;      /* 本次启动前有数据口写入 → 视为 program */
    long wstart;        /* 本次 program 事务在镜像里的起始偏移（数据口第一次写时记录） */
    FILE *wf;           /* 可写句柄：program/erase 直接落盘 */
    int dirty;          /* 有未落盘的写入 */
    /* 描述符控制器（续一百）：固件不写"命令字寄存器"，而是把 32 位描述字写进
     * 0x20088100 起的描述区：字 = tag(低 8 位) | 值<<11。
     *   tag 0x62 = 地址字节（0x62|byte<<11）、tag 0x64/0x65 = 命令（值=真命令码）
     *   实测：0x00040064→0x80(编程)、0x00030064→0x60(擦除)、0x00068464→0xD0(擦除确认)、
     *        0x00008065→0x10(编程确认)、0x00000064→0x00(读)
     * 页数据在命令之后按 4 字节写进 +0x010（0x30155DE0 的 DMA 助手），必须在
     * 启动位（+0x158 bit30）时把攒下的数据真正落到镜像里。 */
    uint32_t dcmd;      /* 最近一条命令描述符解出的真命令码 */
    int prog_pending;   /* 已见 0x80 编程命令：之后的 +0x010 写入算页数据 */
    uint8_t pgbuf[2112];
    long pglen;
    uint32_t pg_row;    /* 正在攒数据的页号：同一页会分 4 段(每段 512B)各起一次启动位 */
    int pg_have;
    long pg_hi;          /* pgbuf 已写到的右端（数据 2048 / 带 spare 2112） */
    uint8_t chunk[2112]; /* 一次编程命令之前推出的原始字节，等地址字到达后按列摆放 */
    long chunklen;
} AkNand;

/* 片描述符表 0x3024C6A4 内实测的 4 片 ID */
/* 4.0 的合法芯片表在 0x301E7720（4 项：F1EC/DAEC/DAAD/DCAD，按"每片"计几何：
 * F1EC = 0x400 块 × 64 页 = 0x10000 页/片，正好是我们 528MB 镜像的布局）；
 * 6.1 的表在 0x3024C6A4（5 项：9551D3EC/2514D3EC/A514D3AD/2584DCAD/9580DCAD，
 * 几何是"4 片叠起来"的整机容量）。两套表只有 0x9580DCAD 一项交集，而 4.0 拿
 * DCAD 会算成 0x1000 块/片（4 倍几何）→ 卷边界错位、死读 row 0。
 * 所以默认用 4.0 这套（与 12-25 13:27 之前的行为一致）；跑 6.1 时设
 * HJX_IDFAM=61 换成 6.1 认的 DCAD，避免把两套几何混在一起。 */
static uint32_t ak_nand_id[4] = {
    0x1580F1EC, 0x1580F1EC, 0x1580F1EC, 0x1580F1EC
};

/* 诊断：HJX_ID0=<hex> 覆写第 0 片的 ID 字，用来对照"固件按哪个 ID 项取几何" */
static void ak_nand_id_init(void)
{
    static int done;
    const char *v;
    if (done) return;
    done = 1;
    {
        const char *fam = ak_env("HJX_IDFAM");
        if (fam && *fam == '6') {
            /* 6.1 固件只认它自己那张表 0x3024C6A4。实测这台机器四片各是一种芯片，
             * 正对应该表的前 4 项（0/1/2/3 项）：9551D3EC / 2514D3EC / A514D3AD / 2584DCAD。
             * 四片若统一报同一项（例如 DCAD），6.1 算出的整机块数偏小（0x4000 块），
             * 块表扫描起点落在 0x3FFC0，读不到完整卷区 → 一直停在"系统资料升级"页。 */
            ak_nand_id[0] = 0x9551D3EC;
            ak_nand_id[1] = 0x2514D3EC;
            ak_nand_id[2] = 0xA514D3AD;
            ak_nand_id[3] = 0x2584DCAD;
            fprintf(stderr, "[nid] IDFAM=61：四片 ID = 9551D3EC 2514D3EC A514D3AD 2584DCAD\n");
        }
    }
    v = ak_env("HJX_ID0");
    if (v && *v) {
        ak_nand_id[0] = (uint32_t)strtoul(v, NULL, 16);
        fprintf(stderr, "[nid] HJX_ID0 覆写片0 ID = %08x\n", ak_nand_id[0]);
    }
    /* 诊断：HJX_IDS="id0,id1,id2,id3" 逐片指定 ID（十六进制），
     * 用来对照"每片各自一套 ID 时固件算出的几何"。 */
    v = ak_env("HJX_IDS");
    if (v && *v) {
        int i;
        const char *p = v;
        for (i = 0; i < 4 && p && *p; i++) {
            char *e;
            ak_nand_id[i] = (uint32_t)strtoul(p, &e, 16);
            p = (*e == ',') ? e + 1 : NULL;
        }
        fprintf(stderr, "[nid] HJX_IDS：%08x %08x %08x %08x\n",
                ak_nand_id[0], ak_nand_id[1], ak_nand_id[2], ak_nand_id[3]);
    }
}

static void ak_nand_img_open(AkNand *s)
{
    ak_nand_id_init();
    const char *p;
    FILE *f;
    if (s->img) return;
    p = ak_env("HJX_NANDIMG");
    if (!p || !*p) p = "nand/V100_nand.bin";
    f = fopen(p, "rb");
    if (!f) { fprintf(stderr, "[ak3223] NAND 镜像打不开: %s\n", p); return; }
    fseek(f, 0, SEEK_END); s->nlen = ftell(f); fseek(f, 0, SEEK_SET);
    s->img = malloc(s->nlen);
    if (!s->img || fread(s->img, 1, s->nlen, f) != (size_t)s->nlen) {
        fclose(f); free(s->img); s->img = NULL; return;
    }
    fclose(f);
    /* 写句柄：program/erase 直接落盘，重启后不回退（HJX_NANDRO=1 强制只读，便于对照实验） */
    if (!(ak_env("HJX_NANDRO") && ak_env("HJX_NANDRO")[0] == '1'))
        s->wf = fopen(p, "r+b");
    fprintf(stderr, "[ak3223] NAND 镜像 %ld 字节（%d+%d 布局）%s\n", s->nlen,
            AK_NAND_PAGE_DATA, AK_NAND_PAGE_OOB, s->wf ? " rw" : " ro");
}

/* 让模型重新从磁盘镜像装载一遍：模拟器把 C: 卷交给宿主写入后，必须让模型丢掉
 * 启动时读进内存的旧副本，否则固件看到的还是旧数据（表现为"拔线后要重启才看见新文件"）。
 * 只在 CPU 已经冻结/停在安全点时才允许调用。 */
static void ak_nand_reload(AkNand *s)
{
    const char *p;
    FILE *f;
    size_t rd;
    if (!s->img) { fprintf(stderr, "[nand] 重载跳过：img 为空\n"); return; }
    p = ak_env("HJX_NANDIMG");
    if (!p || !*p) p = "nand/V100_nand.bin";
    f = fopen(p, "rb");
    if (!f) {
        fprintf(stderr, "[nand] 重载失败：打不开 %s\n", p);
        return;
    }
    rd = fread(s->img, 1, (size_t)s->nlen, f);
    fclose(f);
    s->pos = 0;
    fprintf(stderr, "[nand] 已按磁盘重载镜像 %zu 字节\n", rd);
}

/* 供 ctl 调用：机器实例里的那一个 NAND 设备（单实例，注册时赋值） */
static AkNand *ak_nand_inst;
static void ak_nand_reload_fwd(void)
{
    fprintf(stderr, "[nand] 收到 nandreload 请求 inst=%p\n", (void *)ak_nand_inst);
    if (ak_nand_inst) ak_nand_reload(ak_nand_inst);
}

/* 每片（CE）独立的页空间。4 片并联、每片 0x10000 页（128MiB）；
 * 镜像文件 528MiB = 4 片 × 0x10000 页 × 2112 字节，正好对得上。
 * HJX_DIEPG=<页数> 可改；HJX_NODIE=1 回到旧行为（不区片、4 片全落在片 0，仅作 A/B 对照）。 */
static long ak_nand_die_pages(void)
{
    static long v = -1;
    if (v < 0) {
        const char *p = ak_env("HJX_DIEPG");
        v = (p && *p) ? strtol(p, NULL, 0) : 0x10000L;
    }
    return v;
}
static int ak_nand_ce_folded(void)
{
    const char *p = ak_env("HJX_NODIE");
    return p && *p && *p != '0';
}
/* (ce,row) → 镜像内的页序号 */
static long ak_nand_page_index(AkNand *s, uint32_t row)
{
    if (ak_nand_ce_folded())
        return (long)row;
    return (long)s->ce * ak_nand_die_pages() + (long)row;
}

/* 块擦除：真机擦除态是 0xFF；64 页 = 1 块（实测 row 按 0x40 递减） */
static void ak_nand_erase_block(AkNand *s, uint32_t row)
{
    long base, len, i;
    uint32_t first = row & ~0x3fu;
    base = (long)ak_nand_page_index(s, first) * AK_NAND_PAGE_STRIDE;
    if (base < 0 || base >= s->nlen) {
        fprintf(stderr, "[nand] ERASE 越界 row=%06x base=%ld nlen=%ld\n", row, base, s->nlen);
        return;
    }
    len = (long)64 * AK_NAND_PAGE_STRIDE;
    if (base + len > s->nlen) len = s->nlen - base;
    for (i = 0; i < len; i++) s->img[base + i] = 0xff;
    if (s->wf) { fseek(s->wf, base, SEEK_SET); fwrite(s->img + base, 1, len, s->wf); fflush(s->wf); }
    s->dirty = 0;
    fprintf(stderr, "[nand] ERASE block row=%06x..%06x len=%ld -> 0xff\n",
            first, first + 63, len);
}

/* 把攒够的页数据真正写进镜像 */
static void ak_nand_flush_page(AkNand *s)
{
    long page, n;
    if (!s->pg_have || (s->pglen <= 0 && s->pg_hi <= 0)) { s->pglen = 0; return; }
    page = ak_nand_page_index(s, s->pg_row) * AK_NAND_PAGE_STRIDE;
    n = s->pg_hi > 0 ? s->pg_hi : s->pglen;
    if (n > 2112) n = 2112;
    if (s->img && page >= 0 && page + n <= s->nlen) {
        int i, nz = 0;
        memcpy(s->img + page, s->pgbuf, (size_t)n);
        for (i = 0; i < n; i++) if (s->pgbuf[i]) nz++;
        if (s->wf) {
            fseek(s->wf, page, SEEK_SET);
            if (fwrite(s->pgbuf, 1, (size_t)n, s->wf) == (size_t)n) {
                fflush(s->wf);
                fprintf(stderr, "[nand] PROGRAM 落盘 row=%06x n=%ld ce=%d pos=%08lx nz=%d head=%02x%02x%02x%02x\n",
                        s->pg_row, n, s->ce, page, nz,
                        s->pgbuf[0], s->pgbuf[1], s->pgbuf[2], s->pgbuf[3]);
            } else
                fprintf(stderr, "[nand] PROGRAM 写盘失败 row=%06x pos=%08lx\n", s->pg_row, page);
        } else
            fprintf(stderr, "[nand] PROGRAM 只读未落盘 row=%06x n=%ld\n", s->pg_row, n);
    } else
        fprintf(stderr, "[nand] PROGRAM 越界 row=%06x pos=%08lx nlen=%ld\n", s->pg_row, page, s->nlen);
    s->pglen = 0;
    s->pg_have = 0;
    s->pg_hi = 0;
}

/* 启动字 → 解 CE / row / col，定位本页在转储内的物理位置 */
static void ak_nand_arm(AkNand *s, uint32_t start)
{
    int c;
    s->ce = 0;
    for (c = 0; c < 4; c++)
        if (start & (1u << (10 + c))) s->ce = c;
    /* 地址字节的编码是 0x62 | byte<<11；0x114 之后的字可能是"配置字"（低字节 0x64 等），
     * 只有当低字节确实是 0x62 时才把 fifo[5] 当 row 第 3 字节。
     * 实测 4.0 的块扫描：0x104=62、0x108=4062（col=0x800）、0x10c=60862、0x110=7f862
     * （row=0x0FFC1 正确）、0x114=18464（配置字）——无条件取 fifo[5] 会把 row 抬到 0x30FFC1。 */
    s->row  = ((s->fifo[3] >> 11) & 0xff) | (((s->fifo[4] >> 11) & 0xff) << 8);
    if ((s->fifo[5] & 0xff) == 0x62)
        s->row |= ((s->fifo[5] >> 11) & 0xff) << 16;
    s->col  = ((s->fifo[1] >> 11) & 0xff) | (((s->fifo[2] >> 11) & 0xff) << 8);
    if (s->idmode) {          /* 读 ID：不出页数据，从 ID 字节流第 0 个开始 */
        s->idpos = 0;
        s->ready = 1;
        s->burst_valid = 0;
        if (ak_env("HJX_NANDOP"))
            fprintf(stderr, "[nid] 启动：返回芯片 ID EC DA 80 15 ce=%d\n", s->ce);
        return;
    }
    s->idpos = 0;
    if (!s->spare && (long)s->col >= 2112 && ak_env("HJX_NCOL"))
        fprintf(stderr, "[ncol] 列带高位 row=%06x col=%03x\n", s->row, s->col);
    long phys = ak_nand_page_index(s, s->row) * AK_NAND_PAGE_STRIDE
                + (s->spare ? 2048 : (long)s->col);
    if (phys < 0) phys = 0;
    if (phys > s->nlen) phys = s->nlen;
    /* 同一页内多次 arm（68A4 每 512B 段重写 0x158 启动字，地址字不变）只续流，
     * 不把页内指针打回页首；页地址(row/col/ce)变化才重定位。 */
    if (!(ak_env("HJX_BURSTRESET") && *ak_env("HJX_BURSTRESET") == '1')
        && s->burst_valid && s->burst_row == (int)s->row && s->burst_col == (int)s->col
        && s->burst_ce == s->ce) {
        s->pos = s->burst_pos;
    } else {
        s->pos = phys;
    }
    s->ready = 1;
    if (ak_env("HJX_NANDTRACE"))
        fprintf(stderr, "[nand] arm CE=%d row=%06x col=%03x phys=%08lx raw[%08x,%08x,%08x,%08x,%08x]\n",
                s->ce, s->row, s->col, (long)s->pos,
                s->fifo[1], s->fifo[2], s->fifo[3], s->fifo[4], s->fifo[5]);
}

static uint32_t ak_nand_data(AkNand *s, unsigned size)
{
    uint32_t v = 0;
    long avail;
    int n;
    /* 读 ID：数据口出的是芯片的 5 字节 ID，不是页内容。
     * 取三星 K9F2G08(2Gbit) 的 ID = EC DA 80 15 00：它对应 4.0 固件 ID 表里的
     * 「0x800 页 / 0x80000 块」那一项，与本模型 2048+64、64 页/块 的几何一致。 */
    /* 四片各自独立的芯片 ID 字节流：4.0/1.0 的 ID 表里登记的合法芯片共 4 类
     * （1580F1EC / 1580DAEC / 1580DAAD / 9580DCAD），而本机是 4 片并联（4 CE）。
     * 探测时每片按自己的 ID 去表里匹配，把 4 个通道都注册出来，
     * 否则只有 0 号通道存在、528MB 只认出 1/4，文件系统读第 2 片地址就越界。 */
    static unsigned char idbytes[4][8] = {
        { 0xEC, 0xF1, 0x80, 0x15, 0x00, 0x00, 0x00, 0x00 },
        { 0xEC, 0xDA, 0x80, 0x15, 0x00, 0x00, 0x00, 0x00 },
        { 0xAD, 0xDA, 0x80, 0x15, 0x00, 0x00, 0x00, 0x00 },
        { 0xAD, 0xDC, 0x80, 0x95, 0x00, 0x00, 0x00, 0x00 },
    };
    static int idinit;
    if (!idinit) {
        const char *ib = ak_env("HJX_IDB");
        idinit = 1;
        if (ib && strlen(ib) >= 8) {
            unsigned b0, b1, b2, b3;
            if (sscanf(ib, "%2x%2x%2x%2x", &b0, &b1, &b2, &b3) == 4) {
                idbytes[0][0] = b0; idbytes[0][1] = b1; idbytes[0][2] = b2; idbytes[0][3] = b3;
                fprintf(stderr, "[nid] 使用 HJX_IDB: %02X %02X %02X %02X\n", b0, b1, b2, b3);
            }
        }
        /* 让 ID 字节流跟随 ak_nand_id（含 HJX_IDFAM / HJX_ID0 / HJX_IDS 的覆写）：
         * 两个口径必须是同一组 ID，否则 0x150 与数据口读出的芯片型号会打架。 */
        {
            int i, b;
            for (i = 0; i < 4; i++)
                for (b = 0; b < 4; b++)
                    idbytes[i][b] = (unsigned char)((ak_nand_id[i] >> (8 * b)) & 0xff);
        }
    }
    if (s->idmode) {
        int got = 0;
        if (s->idpos < 0) s->idpos = 0;
        while (size--) {
            v |= (uint32_t)idbytes[s->ce & 3][s->idpos < 8 ? s->idpos : 7] << (8 * got);
            s->idpos++; got++;
        }
        return v;
    }
    if (!s->img) return 0;
    avail = s->nlen - s->pos;
    if (avail <= 0) return 0;
    n = size;
    if (n > avail) n = (int)avail;
    if (s->pos == 0) ak_nand_pages++;
    if (ak_env("HJX_NANDRD") && ((s->pos & 0x3ff) == 0)) {
        unsigned sp = 0, w[6] = {0,0,0,0,0,0};
        if (first_cpu) {
            CPUARMState *e = (CPUARMState *)cpu_env(first_cpu);
            sp = e->regs[13];
            cpu_memory_rw_debug(CPU(first_cpu), sp, w, sizeof(w), 0);
        }
        if (s->pos >= 0xb921000 && s->pos < 0xb923800) {
            unsigned d[24];
            int i;
            if (sp) cpu_memory_rw_debug(CPU(first_cpu), sp, d, sizeof(d), 0);
            fprintf(stderr, "[nravi] pc=%08x lr=%08x sp=%08x phys=%08lx\n", ak_cur_pc(), ak_cur_lr(), sp, (long)s->pos);
            for (i = 0; i < 24; i += 6)
                fprintf(stderr, "        +%02x: %08x %08x %08x %08x %08x %08x\n", i*4,
                        d[i], d[i+1], d[i+2], d[i+3], d[i+4], d[i+5]);
        }
        fprintf(stderr, "[nr] pc=%08x lr=%08x sp=%08x stk=%08x,%08x,%08x,%08x,%08x,%08x phys=%08lx\n",
                ak_cur_pc(), ak_cur_lr(), sp, w[0], w[1], w[2], w[3], w[4], w[5], (long)s->pos);
    }
    ak_nand_bytes += (uint64_t)n;
    memcpy(&v, s->img + s->pos, n);
    s->pos += n;
    s->burst_pos = s->pos; s->burst_row = (int)s->row; s->burst_col = (int)s->col;
    s->burst_ce = s->ce; s->burst_valid = 1;
    switch (size) {
    case 1: return v & 0xff;
    case 2: return v & 0xffff;
    default: return v;
    }
}

static uint64_t ak_nand_read(void *opaque, hwaddr off, unsigned size)
{
    AkNand *s = opaque;
    uint64_t v;
    off &= 0xfff;
    switch (off) {
    case 0x000:   /* 忙位 bit29：硬件完成即自清（固件写回 W1C） */
        v = ak_reg_read(&s->reg, off, size) & ~0x20000000u; break;
    case 0x014:   /* 数据口：按当前页地址顺序出字节 */
        v = ak_nand_data(s, size); break;
    case 0x090:   /* 描述字 + 硬件就绪位：保留固件写回的 size/描述字；bit6(0x40)/bit8(0x100)/bit10(0x400)=三路同步就绪 */
        v = ak_reg_read(&s->reg, off, size) | (s->ready ? (0x40u | 0x100u | 0x400u) : 0u);
        /* ECC 引擎建模（HJX_ECC=1，默认开）：本机无硬件 ECC 引擎，按"页读完成且
         * 无纠错需求"上报 bit15(0x8000)=校验通过，0x94/0x98/0x9c 全 0xff（无错误位置）。
         * 依据：固件 0x30156558 tst r5,#0x8000 命中即直接返回成功，否则进 do_ECC_coerr
         * 软件纠错并因错误位置字节非 0xff 死循环。这里不伪造任何写入/校验结果，
         * 仅声明"转储原样字节无 ECC 标记"。 */
        if (s->ready && (!ak_env("HJX_ECC") || atoi(ak_env("HJX_ECC")))) {
            const char *es = ak_env("HJX_ECC_SET");
            v |= es ? (uint32_t)strtoul(es, NULL, 0) : 0x00009800u;  /* 0x800/0x1000/0x2000 = 三路 ECC 校验完成且无错（实测阈值） */
        }
        break;
    case 0x094:
    case 0x098:
        if (s->ready && (!ak_env("HJX_ECC") || atoi(ak_env("HJX_ECC"))))
            v = 0;             /* 错误计数 0 = 本页无错 */
        else
            v = ak_reg_read(&s->reg, off, size);
        break;
    case 0x09c:
        if (s->ready && (!ak_env("HJX_ECC") || atoi(ak_env("HJX_ECC"))))
            v = 0xffffffffu;   /* 错误位置字节全 0xff = 无错 */
        else
            v = ak_reg_read(&s->reg, off, size);
        break;
    case 0x150:   /* 每片 ID/状态：按已选 CE 返回描述符 ID */
        v = ak_nand_id[s->ce & 3];
        if (ak_env("HJX_NANDOP"))
            fprintf(stderr, "[nid] 读0x150 ce=%d -> %08x\n", s->ce, v);
        break;
    case 0x158:   /* 完成位 bit31 恒置起；忙位自清 */
        /* 真硬件这里回读的是"完成状态"，不会把启动字原样吐回去。
         * HJX_158CLEAN=1 时只回 CE 掩码位 + 完成位，测试固件是否被回读值污染。 */
        if (ak_env("HJX_158CLEAN") && atoi(ak_env("HJX_158CLEAN"))) {
            uint32_t wr = ak_reg_read(&s->reg, off, size);
            v = (wr & 0x0000fC00u) | 0x80000000u;
        } else {
            v = ak_reg_read(&s->reg, off, size) | 0x80000000u;
        }
        break;
    default:
        v = ak_reg_read(&s->reg, off, size); break;
    }
    if (ak_env("HJX_NANDTRACE"))
        fprintf(stderr, "[nand] R %03x sz=%d v=%08x ce=%d row=%06x col=%03x pos=%08lx\n",
                (unsigned)off, size, (uint32_t)v, s->ce, s->row, s->col, (long)s->pos);
    return v;
}

static void ak_nand_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    AkNand *s = opaque;
    off &= 0xfff;
    if (off >= 0x100 && off < 0x120)
        s->fifo[(off - 0x100) / 4] = (uint32_t)val;
    /* +0x100 = 命令字（提交器 0x30155C68：写 0x64 后从数据口搬数据 = 读页） */
    if (off == 0x100) {
        s->cmd = (uint32_t)val & 0xff;
        s->idmode = 0;   /* 新事务：先假设是普通读页/写页 */
        s->addr_marked = 0;
        /* 真芯片的地址锁存在每个命令到来时复位：一条命令只带它自己的地址字节。
         * 4.0 探测 4 片时给 0 号片发了 3 个地址字节（页 4），切到 1/2/3 号片只重发同样
         * 3 个字节，若不清 fifo，上一轮的 0x114/0x118 残留会被当成 row 高位，
         * 算出 row=0xFFC004 越界 → 读到空数据 → 后三片认不出来，只注册 1 个通道。 */
        {   /* 续七十三诊断：清零可关（HJX_FIFOCLR=0），用来 A/B 对照 6.1 是否依赖残留地址字 */
            const char *fc = ak_env("HJX_FIFOCLR");
            if (!(fc && *fc == '0'))
                s->fifo[1] = s->fifo[2] = s->fifo[3] = s->fifo[4] = s->fifo[5] = 0;
        }
        {   /* 描述字解码：tag(低8位) | 值<<11 */
            uint32_t dtag = (uint32_t)val & 0xffu, dval = (uint32_t)val >> 11;
            if (dtag == 0x64 || dtag == 0x65) {
                s->dcmd = dval & 0xffu;
                /* 不再在见到 0x80 时清 pglen：一页事务里固件会连发多次 0x80（数据段+
                 * spare 段），清空会把已到的数据丢掉（实测每页只落 512 字节）。 */
                if (s->dcmd == 0x80) { s->prog_pending = 1; }
                if (ak_env("HJX_NANDW"))
                    fprintf(stderr, "[ndesc] cmd=%02x tag=%02x val=%x pc=%08x\n",
                            s->dcmd, dtag, dval, (unsigned)ak_cpu_pc());
            }
        }
        if (ak_env("HJX_NANDOP"))
            fprintf(stderr, "[ncmd] 100=%02x row=%06x col=%03x ce=%d pc=%08x\n", s->cmd, s->row, s->col, s->ce, (unsigned)ak_cpu_pc());
    }
    /* 4.0 固件开机读芯片 ID 时写的地址字是 [0x62, 0x40, 0x2159]：第 2、3 个字不符合
     * "地址字低 8 位恒为 0x62" 的规律（6.1 的读页路径里也会出现非 0x62 的字，所以
     * 这个判定只在 HJX_IDREAD=1 时启用，默认关闭，绝不影响 6.1）。 */
    /* 细化（续五十二）：4.0 的"读页"地址字低 8 位可能是 0x64（不是 0x62），所以不能
     * 一见非 0x62 就判读 ID。规则改为：低 8 位是 0x62 或 0x64 都算"正常页访问标志"，
     * 见到就撤销读 ID；只有整串地址字里一个标志都没有，才判读 ID。 */
    if (ak_env("HJX_IDREAD") && atoi(ak_env("HJX_IDREAD")) && s->cmd == 0x64
        && off >= 0x104 && off <= 0x11c) {
        uint32_t lo = (uint32_t)val & 0xff;
        if (lo == 0x62 || lo == 0x64) {
            s->addr_marked = 1;          /* 粘住：本事务后面再出现别的字也仍是页访问 */
            s->idmode = 0;
        } else if (!s->addr_marked) {
            s->idmode = 1;
        } else {
            s->idmode = 0;
        }
        if (ak_env("HJX_NANDOP"))
            fprintf(stderr, "[nid] 地址字 %03x=%08x mark=%d → idmode=%d\n",
                    (unsigned)off, (uint32_t)val, s->addr_marked, s->idmode);
    }
    /* +0x014 写入 = program 的页数据；同时写 RAM 副本和镜像文件。
     * 只有当前命令字不是"读页"时才接受，避免把读路径上的杂写当成 program 落盘。 */
    /* 续一百〇一：DMA 位置寄存器（固件在 +0x010 每写一个 4 字节字就往 +0x000 回写位置）。
     * 位置 = 0xC0000 + (start<<21) 起，每 4 字节 +8，即"字节偏移×2"。这里原样记录，
     * 用来判断固件写一页时页内起始偏移是否真的从 0 开始。 */
    if (off == 0x000 && ak_env("HJX_DMAPOS"))
        fprintf(stderr, "[dmapos] v=%08x row=%06x col=%03x cmd=%02x pc=%08x\n",
                (uint32_t)val, s->row, s->col, s->cmd, (unsigned)ak_cpu_pc());
    /* +0x010 写入 = DMA 助手 0x30155DE0 推页数据；只在见过 0x80 编程命令后收货 */
    /* 实测顺序（0x30155FD4 编程例程）：先用 0x30155DE0 把 2048 字节推到 +0x010，
     * 之后才写命令描述字 0x00040064 和地址字，最后置启动位。所以数据到达时
     * "本次编程命令"还没出现——不能拿 prog_pending 当收货条件，否则会漏掉整页
     * 或只收到尾巴（旧实现里每页只剩 512 字节、写进去的多是 0 就是这个原因）。
     * 现在无条件把 +0x010 的写收进 pgbuf，启动时按 pglen 一次性落盘。 */
    if (off == 0x010
        && !(ak_env("HJX_NANDPGM") && ak_env("HJX_NANDPGM")[0] == '0')) {
        uint32_t v32 = (uint32_t)val;
        long n = (long)size;
        /* 续一百〇二：固件第三条写路径 0x30156008 会把“2048 数据 + 64 spare”一起编程
         *（数据在 buf，spare 在 buf+0x800，见 0x301560b0 起的 add r0,r4,#0x800 与
         * 0x301560c4/0x301560f0/0x30156120 的三次启动）。旧实现攒到 2048 就立刻落盘，
         * 后面的 spare 变成新缓冲、最终被丢弃，于是镜像里 OOB 恒为 0，固件重启后靠
         * 自己的页/块元数据找不到卷 → (C:) [UNKNOWN]。这里把阈值放到 2112，
         * 让同一页事务里的 spare 也进缓冲，一起落盘。 */
        /* 续一百〇四：数据先于命令到达，此刻还不知道这一段的列。先原样存进 chunk，
         * 等启动位到来（命令字与地址字都已写入，s->row/s->col 才是本段的）再按列摆放。 */
        if (s->chunklen + n <= (long)sizeof(s->chunk)) {
            memcpy(s->chunk + s->chunklen, &v32, (size_t)n);
            s->chunklen += n;
            if (ak_env("HJX_PGSEQ") && (s->chunklen % 512) == 0)
                fprintf(stderr, "[chunk] len=%ld\n", s->chunklen);
        }
    }
    if (off == 0x014 && s->cmd && s->cmd != 0x64) {
        ak_nand_img_open(s);
        if (s->img && s->pos >= 0 && s->pos < s->nlen) {
            long n = (long)size;
            uint32_t v32 = (uint32_t)val;
            if (s->pos + n > s->nlen) n = s->nlen - s->pos;
            if (!s->wr_active) s->wstart = s->pos;      /* 本次事务起点，落盘用 */
            memcpy(s->img + s->pos, &v32, (size_t)n);   /* 小端，与读侧对称 */
            s->pos += n;
            s->wr_active = 1;
            s->dirty = 1;
            if (ak_env("HJX_NANDOP"))
                fprintf(stderr, "[nwr] 014 v=%08x n=%u pos=%08lx pc=%08x\n",
                        v32, (unsigned)size, (long)s->pos, (unsigned)ak_cpu_pc());
        }
    }
    if (off == 0x158 && (val & 0x40000000u)) {   /* bit30 = 启动一次操作 */
        int committed = 0;
        /* 本次启动前若数据口写过，就把这段真正 fwrite 回镜像文件。
         * 之前只 memcpy 到内存副本 + fflush（句柄从没写过），所以运行中"格式化成功、
         * 记事保存"全是假象，进程一退全回原样。 */
        if (s->wr_active && s->wf && s->wstart >= 0 && s->pos > s->wstart) {
            fseek(s->wf, s->wstart, SEEK_SET);
            if (fwrite(s->img + s->wstart, 1, (size_t)(s->pos - s->wstart), s->wf) ==
                (size_t)(s->pos - s->wstart))
                fprintf(stderr, "[nand] PROGRAM 落盘 %ld..%ld cmd=%02x row=%06x col=%03x\n",
                        s->wstart, s->pos, s->cmd, s->row, s->col);
            else
                fprintf(stderr, "[nand] PROGRAM 落盘失败 %ld..%ld\n", s->wstart, s->pos);
            fflush(s->wf);
        }
        /* 0x19 = 读 spare/OOB：地址字里的 col 仍是 0，数据必须落在页尾 2048 处。
         * 但实测：打开后启动会掉进 USB「系统资料升级」——因为本工程镜像是用
         * build_nand.py 从升级包重建的，OOB(每页 64B) 全是 0，没有任何块元数据，
         * 固件读到就判定资源无效。所以在把 OOB 的真实布局(FTL 块头/ECC)逆向出来
         * 之前，这段只能当实验开关：HJX_SPARE=1 才走真实 OOB 偏移，默认保持旧行为。 */
        s->spare = (ak_env("HJX_SPARE") && atoi(ak_env("HJX_SPARE")) && s->cmd == 0x19);
        if (s->spare && ak_env("HJX_NANDOP"))
            fprintf(stderr, "[spare] 读 OOB row=%06x\n", s->row);
        ak_nand_img_open(s);
        ak_nand_arm(s, (uint32_t)val);
        /* 只有"确实往数据口写过数据"的启动才算 program。
         * erase 需要先确认擦除命令字（实测 0x19 不是擦除，盲目按"非 0x64 即擦除"会把块 0 擦掉），
         * 所以在命令字定稿前绝不改镜像——宁可什么都不做，也不能改坏固件区。 */
        if (s->wr_active) {
            s->dirty = 0; s->wr_active = 0; s->wstart = -1;
            committed = 1;
            fprintf(stderr, "[nand] PROGRAM 落盘 cmd=%02x row=%06x col=%03x pos=%08lx\n",
                    s->cmd, s->row, s->col, (long)s->pos);
        }
        /* 编程：一页 2048B 会分 4 段(每段 512B)各起一次启动位，启动本身不能立刻
         * 落盘——按"页号变了才落上一页"累积。 */
        if (!committed && s->chunklen > 0
            && !(ak_env("HJX_NANDPGM") && ak_env("HJX_NANDPGM")[0] == '0')) {
            /* 续一百〇五（实验结论）：把每段按 s->col 摆放是错的——实测固件对各段的
             * 地址字里列都是 0（第 4 段才出现一个不可信的 0x010），一摆就互相覆盖、
             * DBR 直接消失。真机语义是"页缓冲里列自动续接"：4 段按到达顺序依次填满
             * 2048。所以这里改成旧的"顺序拼接"（放在下面 col_place=0 分支）。 */
            /* 续一百〇四：此刻 s->row / s->col 才是刚刚推出的这段字节的页号和列，
             * 按列摆进页缓冲（列 0..2047 = 数据区，2048..2111 = spare）。 */
            long co = 0, cl = s->chunklen;
            /* 续一百〇七：4.0 的固件**确实**在地址字里给出每段的真实列（实测 0/0x200/0x400/0x600），
             * 而 6.1 各段列恒为 0（硬件自动续接）。于是改成"有可信列就按列摆、没有就顺序续接"：
             * 列必须是 512 的整数倍、落在页内且不越界才可信，否则一律续接。
             * 这样 6.1（列全 0）行为不变，4.0 的 DBR 才不会因为段到达顺序不是升序而落在页内 +1536。 */
            int colok = (s->col > 0 && (s->col % 512) == 0 && s->col + cl <= 2112);
            if (colok)
                co = s->col;
            else if (!s->pg_have || s->pg_row != s->row)
                co = 0;
            else
                co = s->pg_hi;               /* 续接：接在已填部分之后 */
            if (co + cl > 2112) cl = 2112 - co;
            if (cl <= 0) { s->chunklen = 0; }
            else {
                if (!s->pg_have || s->pg_row != s->row) {
                    if (s->pg_have) ak_nand_flush_page(s);
                    memset(s->pgbuf, 0, sizeof(s->pgbuf));
                    s->pglen = 0; s->pg_hi = 0;
                    s->pg_row = s->row; s->pg_have = 1;
                }
                memcpy(s->pgbuf + co, s->chunk, (size_t)cl);
                s->pglen += cl;
                if (co + cl > s->pg_hi) s->pg_hi = co + cl;
                if (ak_env("HJX_PGSEQ"))
                    fprintf(stderr, "[pgseq] place row=%06x col=%03x len=%ld hi=%ld\n",
                            s->row, s->col, cl, s->pg_hi);
                s->chunklen = 0;
                if (s->pg_hi >= 2112)
                    ak_nand_flush_page(s);
            }
        }
        /* 擦除：擦除确认 0xD0 到来时把整块（64 页×2112）置 0xFF */
        /* 擦除按 0x60 执行（HJX_NANDERASE=0 可关）。注意：固件会把 0xD000 这块
         * 当"块搬迁"擦掉，而这块在重建镜像里是资料区明文，真擦会毁资料。 */
        /* 默认不真擦：实测固件会把 0xD000 整块（页 53248..53311）擦成 0xFF，而这块在
         * build_nand.py 重建的镜像里是资料区明文，擦掉后重启必跳「系统资料升级」66872。
         * 只有显式 HJX_NANDERASE=1 才执行真实擦除（仅用于实验）。 */
        if (!committed && (s->dcmd == 0x60 || s->dcmd == 0xD0)
            && ak_env("HJX_NANDERASE") && ak_env("HJX_NANDERASE")[0] == '1') {
            ak_nand_erase_block(s, s->row);
            committed = 1;
        }
        if (!committed && ak_env("HJX_NANDOP"))
            fprintf(stderr, "[nstart] cmd=%02x row=%06x col=%03x pos=%08lx lr=%08x cpsr=%08x\n",
                    s->cmd, s->row, s->col, (long)s->pos,
                    (unsigned)ak_cpu_lr(), (unsigned)ak_cpu_cpsr());
        s->cmd = 0;   /* 一次启动消费掉命令字：避免残留命令把后面的读启动误判成擦除 */
        s->prog_pending = 0;
        /* 读/擦启动不动页缓冲：一页 4 段(4×512)中间会插一次回读校验，
         * 之前在这里落盘会把第 4 段挤到下一页，导致每页只落 1536 字节。 */
    }
    if (ak_nlog)
        fprintf(stderr, "[nall] W %03x v=%08x sz=%u ce=%d row=%06x col=%03x pos=%08lx pc=%08x\n",
                (unsigned)off, (uint32_t)val, size, s->ce, s->row, s->col, (long)s->pos,
                (unsigned)ak_cpu_pc());
    if (ak_env("HJX_NANDW")) {
        /* 只记"可能是写事务"的寄存器：0x010/0x014(数据口) 与 0x158(启动/握手)，
         * 0x100(命令字) 由 [ncmd] 另记。不设上限，方便事后 cat 出保存瞬间的原始序列。 */
        if (off == 0x010 || off == 0x014 || off == 0x158)
            fprintf(stderr, "[nw] W %03x v=%08x ce=%d row=%06x col=%03x pos=%08lx pc=%08x\n",
                    (unsigned)off, (uint32_t)val, s->ce, s->row, s->col, (long)s->pos,
                    (unsigned)ak_cpu_pc());
    }
    if (ak_env("HJX_NANDTRACE") && off != 0x158)
        fprintf(stderr, "[nand] W %03x v=%08x\n", (unsigned)off, (uint32_t)val);
    ak_reg_write(&s->reg, off, val, size);
}

/* ---- 键源设备：固件取键函数 0x30158A94 被打补丁改成从这里读键码 ---- */
static unsigned long long ak_kb_n;
static uint64_t ak_kb_read(void *opaque, hwaddr off, unsigned size)
{
    (void)opaque; (void)off; (void)size;
    if ((ak_kb_n++ % 2000) == 0 || ak_kb_code != 0xff)
        fprintf(stderr, "[kb] read #%llu code=%02x\n",
                (unsigned long long)ak_kb_n, ak_kb_code);
    return (uint64_t)ak_kb_code;
}
static void ak_kb_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    (void)opaque; (void)off; (void)val; (void)size;
}
static const MemoryRegionOps ak_kb_ops = {
    .read = ak_kb_read,
    .write = ak_kb_write,
    .endianness = DEVICE_NATIVE_ENDIAN,
};

static const MemoryRegionOps ak_nand_ops = {
    .read = ak_nand_read,
    .write = ak_nand_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};

/* ------------------------------ SD 控制器 ------------------------------- */
/* 0x20063000 块。固件用法（`0x30145450` 命令助手 / `0x30145778` 初始化主体 / `0x301455D4` 卡检测）：
 *   +0x00 控制字（驱动写 3 后回读比较，自检）
 *   +0x08 参数低字（写 r2）
 *   +0x0C 命令字（驱动写 (cmd | flag<<6 | 0x400)）
 *   +0x34 状态：bit7 = 本次命令完成（驱动轮询它；置起后驱动会回写 +0x38）
 *   +0x38 命令清除（驱动写 0xFFFF）
 *   +0x14/+0x18/+0x1C/+0x20 = 卡响应 4 个字（R2/R3 那类，驱动从这里解析 OCR/CID）
 *   +0x5C 时钟/电源控制（驱动写 0x40）
 * 本机没有插卡：命令"完成"由控制器立刻给出，但响应字全 0，且卡检测自行按"无卡"返回 0，
 * 让驱动走"无卡"分支，不伪造任何卡数据。HJX_SD=0 关闭（回到 unimp）。 */
#define AK_SD_BASE 0x20063000ULL
typedef struct AkSd {
    MemoryRegion iomem;
    uint8_t r[0x1000];
    uint32_t cmds;
} AkSd;
static AkSd ak_sd;

static uint64_t ak_sd_read(void *opaque, hwaddr off, unsigned size)
{
    AkSd *s = opaque;
    uint64_t v = 0;
    off &= 0xfff;
    if (off + size <= sizeof(s->r)) memcpy(&v, s->r + off, size);
    return v;
}
static void ak_sd_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    AkSd *s = opaque;
    off &= 0xfff;
    if (off + size <= sizeof(s->r)) memcpy(s->r + off, &val, size);
    if (off == 0x0C) {
        s->cmds++;
        {   /* 状态字 +0x34：bit7=命令完成；HJX_SD_ST 可再附加位（如 0x1=数据阶段结束/无数据） */
            const char *st = ak_env("HJX_SD_ST");
            s->r[0x34] |= 0x80;
            if (st && *st) s->r[0x34] |= (uint8_t)strtoul(st, NULL, 0);
        }
        if (ak_env("HJX_SDTRACE"))
            fprintf(stderr, "[sd] cmd=%08x n=%u -> done\n", (uint32_t)val, s->cmds);
    } else if (off == 0x38) {
        s->r[0x34] &= ~0x80;                /* 驱动回写 0xFFFF = 清完成位 */
    }
}
static const MemoryRegionOps ak_sd_ops = {
    .read = ak_sd_read, .write = ak_sd_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl  = { .min_access_size = 1, .max_access_size = 4 },
};

/* ---- 音频接口 / DMA 0x20040000（续一百〇八）------------------------------
 * 实证（6.1 固件，驱动入口 0x301CCC2C）：
 *   str [r0,#4]  = 配置字         （实测 0x01401014）
 *   str [r0,#0xC/#0x14/#0x18] = 三个 RAM 源指针（实测 0x308A9C28 / 0x3087830C / 0x308F9CA0）
 *   str [r0,#0x2C] = 0xC941
 *   str [r0,#0x30] = 块内样本数     （实测 0x190 = 400）
 *   str [r0,#0]   = 0x10 → 启动
 *   然后 0x301CCCA0: ldr r1,[r5,#0x34]; tst r1,#1; beq → 死等 bit0（bit2=出错）
 * 原先这块落到 unimp，读恒 0 → 驱动在这行空转 17.9 万次、DAC 一声不出。
 * 这里只按"样本数 / 采样率"把一次传输走完并置完成位，不猜滤波、混音语义。
 * HJX_AUDIO_HZ（默认 8000）给采样率；HJX_AUDIO_TRACE=1 打启动/完成。 ---- */
#define AK_AUDIO_BASE 0x20040000ULL
typedef struct AkAudio {
    MemoryRegion iomem;
    uint8_t r[0x1000];
    QEMUTimer *done;
    uint64_t xfers;
} AkAudio;
static AkAudio ak_audio;

static void ak_audio_cb(void *opaque)
{
    AkAudio *s = opaque;
    s->r[0x34] |= 0x01;                        /* bit0 = 本次传输完成 */
    if (ak_env("HJX_AUDIO_TRACE")) {
        fprintf(stderr, "[audio] 传输 #%llu 完成，块内样本数=%u cfg=%08x ptr=%08x/%08x/%08x\n",
                (unsigned long long)s->xfers, (unsigned)*(uint32_t *)(s->r + 0x30),
                (unsigned)*(uint32_t *)(s->r + 4),
                (unsigned)*(uint32_t *)(s->r + 0x0c),
                (unsigned)*(uint32_t *)(s->r + 0x14),
                (unsigned)*(uint32_t *)(s->r + 0x18));
    }
    /* 诊断：把本次传输"应该取走"的数据按源指针抓出来，看里面到底是不是 PCM */
    {
        const char *wf = ak_env("HJX_AUDIO_WAV");
        if (wf && *wf) {
            uint32_t n = *(uint32_t *)(s->r + 0x30);
            uint32_t p0 = *(uint32_t *)(s->r + 0x0c);
            uint32_t p1 = *(uint32_t *)(s->r + 0x14);
            uint32_t p2 = *(uint32_t *)(s->r + 0x18);
            static uint8_t buf[8192];
            FILE *fp;
            uint32_t len;
            if (!n) n = 400;
            len = n * 2;
            if (len > sizeof(buf)) len = sizeof(buf);
            fp = fopen(wf, "ab");
            if (fp) {
                uint32_t ptrs[3];
                int k;
                ptrs[0] = p0; ptrs[1] = p1; ptrs[2] = p2;
                for (k = 0; k < 3; k++) {
                    if (!ptrs[k]) continue;
                    if (address_space_rw(&address_space_memory, ptrs[k],
                                         MEMTXATTRS_UNSPECIFIED, buf, len, false) == MEMTX_OK) {
                        fwrite(buf, 1, len, fp);
                    }
                }
                fclose(fp);
            }
        }
    }
}


/* ---- 0x20040000 块里"第二套寄存器"的现场取样（只读，不改语义）----
 * 证据：图片浏览驱动 0x301af940 在 fp=0x20040000 上写
 *   +0x00=2（启动） +0x04=(w|h<<16) +0x08=源 +0x0c=目的，然后死等 +0x10 bit0。
 * 另 0x301af8cc 往 +0x000 与 +0x400 各写 64 项表（像 IDCT/色彩用表）。
 * HJX_ENG4DBG=1 时把这三处现场打到 stderr，用来判断这个块到底是什么设备。 */
static void ak_eng4_dump(AkAudio *s, hwaddr off, uint64_t val)
{
    static int on = -1;
    if (on < 0) { const char *e = ak_env("HJX_ENG4DBG"); on = (e && *e && e[0] != '0'); }
    if (!on || (off & 0xfff) != 0x00 || (val & 0xffffffffu) != 2) return;
    uint32_t r[8];
    for (int i = 0; i < 8; i++) memcpy(&r[i], s->r + i * 4, 4);
    fprintf(stderr, "[eng4] start: +00=%08x +04=%08x(w=%u h=%u) +08=%08x +0c=%08x +10=%08x\n",
            r[0], r[1], r[1] & 0xffff, r[1] >> 16, r[2], r[3], r[4]);
    uint32_t lut[64];
    for (int i = 0; i < 64; i++) memcpy(&lut[i], s->r + i * 4, 4);
    fprintf(stderr, "[eng4] tbl@+000:");
    for (int i = 0; i < 64; i++) fprintf(stderr, " %d", (int)lut[i]);
    fprintf(stderr, "\n");
    for (int i = 0; i < 64; i++) memcpy(&lut[i], s->r + 0x400 + i * 4, 4);
    fprintf(stderr, "[eng4] tbl@+400:");
    for (int i = 0; i < 64; i++) fprintf(stderr, " %d", (int)lut[i]);
    fprintf(stderr, "\n");
    fprintf(stderr, "[eng4] src@%08x:", r[2]);
    for (int i = 0; i < 32; i++) fprintf(stderr, " %02x", (unsigned)ak_ram8(r[2] + i));
    fprintf(stderr, "\n[eng4] dst@%08x:", r[3]);
    for (int i = 0; i < 32; i++) fprintf(stderr, " %02x", (unsigned)ak_ram8(r[3] + i));
    fprintf(stderr, "\n");
    {
        static int dumped;
        const char *dd = ak_env("HJX_ENG4DUMP");
        if (dd && *dd && !dumped) {
            dumped = 1;
            FILE *f = fopen(dd, "wb");
            if (f) {
                fwrite(s->r, 1, sizeof(s->r) < 0x1000 ? sizeof(s->r) : 0x1000, f);
                uint32_t n = 4 * (r[1] & 0xffff) * (r[1] >> 16);
                unsigned char *b = g_malloc(n ? n : 1);
                address_space_read(&address_space_memory, r[2], MEMTXATTRS_UNSPECIFIED, b, n);
                fwrite(b, 1, n, f);
                fclose(f);
                g_free(b);
                fprintf(stderr, "[eng4] dump %u bytes regs+src -> %s\n", n, dd);
            }
        }
    }
    /* 表指针：寄存器里凡是落在 RAM 段的值，都把指向的内容打出来 */
    for (int i = 0; i < 8; i++) {
        uint32_t pv = r[i];
        if (pv < 0x30000000u || pv > 0x30900000u) continue;
        fprintf(stderr, "[eng4] mem@%08x (from reg +%02x):", pv, i * 4);
        for (int k = 0; k < 128; k++) {
            if ((k % 32) == 0) fprintf(stderr, "\n   +%03x:", k);
            fprintf(stderr, " %02x", (unsigned)ak_ram8(pv + k));
        }
        fprintf(stderr, "\n");
    }
}

static uint64_t ak_audio_read(void *opaque, hwaddr off, unsigned size)
{
    AkAudio *s = opaque;
    uint64_t v = 0;
    off &= 0xfff;
    if (off + size <= sizeof(s->r)) memcpy(&v, s->r + off, size);
    /* 诊断开关 HJX_ENG4=1：把 +0x10 的 bit0 当成"完成"位置 1。
     * 依据：图片浏览驱动 0x301af940 写描述符（+0x00=2、+0x04=w|h<<16、+0x08 源、+0x0c 目的）后
     * 在 0x301afae0 反复 `ldr r0,[fp,#0x10]; tst r0,#1; beq .`，-d exec 里表现为
     * 0.12s 内 38,545 次 cpu_io_recompile 回卷到 0x301afabc（占 98% 时间）。
     * 这个开关只用来做"置位后图片会不会出来"的判别实验，确认前不作为正式语义。 */
    if (off == 0x10) {
        const char *e = ak_env("HJX_ENG4");
        if (e && (e[0] == '1' || !strncmp(e, "done", 4))) v |= 1;
    }
    return v;
}

static unsigned ak_ram8(uint32_t a)
{
    uint8_t b = 0;
    address_space_rw(&address_space_memory, a, MEMTXATTRS_UNSPECIFIED, &b, 1, false);
    return b;
}

static void ak_eng4_dump(AkAudio *s, hwaddr off, uint64_t val);


/* ---- 0x20040000 的 YCbCr→RGB 转换引擎（图片浏览用）----
 * 固件驱动 0x301af940(buf, dst, w, h) 的完整语义（反汇编 0x301af940-0x301afb00）：
 *   1) 对 buf 里三段 int16 平面按 8 像素步长做一次"饱和取整"预处理：
 *      Y:  w*h 个（步长 8x8）
 *      Cb: (w/2)*h 个，起点 buf + 2*w*h 字节
 *      Cr: (w/2)*h 个，起点 buf + 2*w*h + w*h 字节   → 4:2:2 水平半采样
 *   2) 写控制器：+0x04 = w | h<<16，+0x08 = buf，+0x0c = dst，+0x00 = 2（启动）
 *   3) 轮询 +0x10 bit0 = 1（完成），再调 *(0x301b0050) 回调
 * 参数实测（打开 80x60 的 b80.jpg）：w=80 h=16 src=0x30840444 dst=0x3083f92c，
 *   dst 里是 3 字节/像素的 RGB（80*3=240），h=16 是分带处理的高度。
 * 引擎完成后的数据由驱动交给上层显示，所以这是真硬件动作，模型必须真的搬。
 */
static unsigned ak_rd8(uint32_t a)
{
    uint8_t b = 0;
    address_space_rw(&address_space_memory, a, MEMTXATTRS_UNSPECIFIED, &b, 1, false);
    return b;
}

static int ak_rd16(uint32_t a)
{
    uint16_t v = 0;
    address_space_rw(&address_space_memory, a, MEMTXATTRS_UNSPECIFIED, (uint8_t *)&v, 2, false);
    return (int16_t)v;
}

static void ak_wr16(uint32_t a, uint16_t v)
{
    address_space_rw(&address_space_memory, a, MEMTXATTRS_UNSPECIFIED, (uint8_t *)&v, 2, true);
}

static void ak_wr8(uint32_t a, unsigned v)
{
    uint8_t b = (uint8_t)v;
    address_space_rw(&address_space_memory, a, MEMTXATTRS_UNSPECIFIED, &b, 1, true);
}

static int ak_clamp8(int v) { return v < 0 ? 0 : (v > 255 ? 255 : v); }

/* 8x8 反余弦变换（浮点直算，够用且不引入未经验证的常数表）。
 * 输入是固件已经做完反量化、并按 1/8 缩放的 DCT 系数；输出像素 = round(idct) + 128。 */
static void ak_idct8(const int16_t *co, unsigned char *out, int stride)
{
    double tmp[64];
    int u, v, x, y;
    static double C[8][8];
    static int inited;
    if (!inited) {
        for (u = 0; u < 8; u++)
            for (x = 0; x < 8; x++) {
                double cu = (u == 0) ? 0.35355339059327373 : 0.5;
                C[u][x] = cu * cos((2 * x + 1) * u * 3.14159265358979323846 / 16.0);
            }
        inited = 1;
    }
    /* 行方向 */
    for (v = 0; v < 8; v++)
        for (x = 0; x < 8; x++) {
            double sum = 0;
            for (u = 0; u < 8; u++) sum += C[u][x] * co[v * 8 + u];
            tmp[v * 8 + x] = sum;
        }
    /* 列方向 */
    for (x = 0; x < 8; x++)
        for (y = 0; y < 8; y++) {
            double sum = 0;
            for (v = 0; v < 8; v++) sum += C[v][y] * tmp[v * 8 + x];
            int p = (int)floor(sum + 128.0 + 0.5);
            out[y * stride + x] = (unsigned char)ak_clamp8(p);
        }
}

/* 把一个平面（w x h，系数按"图像式"排布：每个 8x8 块落在它对应的像素位置上）解码成像素 */
static void ak_plane_decode(uint32_t src, int w, int h, unsigned char *out, int stride,
                            const int16_t *qtab)
{
    int bx, by, i, j;
    int16_t co[64];
    unsigned char blk[64];
    /* 允许 w/h 不是 8 的整数倍（最后一条 16 像素带可能只有 12 行、色度只剩 6 行）：
     * 整块解码后只拷有效行/列。 */
    for (by = 0; by < h; by += 8)
        for (bx = 0; bx < w; bx += 8) {
            for (i = 0; i < 8; i++)
                for (j = 0; j < 8; j++) {
                    int rr = by + i, cc = bx + j;
                    int16_t cv = 0;
                    if (rr < h && cc < w)
                        cv = (int16_t)ak_rd16(src + ((uint32_t)rr * w + cc) * 2);
                    if (qtab) cv = (int16_t)((int)cv * qtab[i * 8 + j] / 2);
                    co[i * 8 + j] = cv;
                }
            ak_idct8(co, blk, 8);
            for (i = 0; i < 8 && by + i < h; i++)
                for (j = 0; j < 8 && bx + j < w; j++)
                    out[(by + i) * stride + bx + j] = blk[i * 8 + j];
        }
}

static void ak_eng4_run(AkAudio *s, uint32_t w, uint32_t h, uint32_t src, uint32_t dst)
{
    unsigned char *yp, *cbp, *crp;
    uint32_t cw, ch, wh;
    int x, y;
    if (!w || !h || w > 1024 || h > 1024) return;
    cw = w / 2;
    ch = h / 2;
    wh = w * h;
    if (!cw || !ch) return;
    yp  = g_malloc((size_t)w * h);
    cbp = g_malloc((size_t)cw * ch);
    crp = g_malloc((size_t)cw * ch);
    {
        /* 引擎寄存器里带量化表：+0x100 亮度、+0x200 色度，各 64 个 uint32。
         * 实测（与 JPEG DQT 逐项比对）内容是 2×Q，按"自然序"排列，反量化时除 2。 */
        int16_t qy[64], qc[64];
        int k;
        for (k = 0; k < 64; k++) {
            uint32_t vy = 0, vc = 0;
            memcpy(&vy, s->r + 0x100 + k * 4, 4);
            memcpy(&vc, s->r + 0x200 + k * 4, 4);
            if (vy > 1023) vy = 1023;
            if (vc > 1023) vc = 1023;
            qy[k] = (int16_t)vy;
            qc[k] = (int16_t)vc;
        }
        /* 系数缓冲实测布局（与驱动 0x301af940 / 软件路径 0x301c5630 一致）：
         *   Y:  src + 0        ，w×h   个 int16，行宽 w
         *   Cb: src + 2*w*h   字节，行宽 w/2，实际只有 h/2 行（4:2:0；后半是 4:2:2 的预留区）
         *   Cr: src + 3*w*h   字节，同上
         */
        ak_plane_decode(src,             (int)w,  (int)h, yp,  (int)w,  qy);
        ak_plane_decode(src + wh * 2,    (int)cw, (int)ch, cbp, (int)cw, qc);
        ak_plane_decode(src + wh * 3,    (int)cw, (int)ch, crp, (int)cw, qc);
    }
    /* 输出：YUV 4:2:2 三平面字节（驱动 0x301c5630 的软件路径就是这么写的）：
     *   Y @ dst、Cb @ dst + w*h、Cr @ dst + w*h*1.5；色度按行复制成 h 行。 */
    for (y = 0; y < (int)h; y++)
        for (x = 0; x < (int)w; x++)
            ak_wr8(dst + (uint32_t)y * w + x, yp[y * w + x]);
    for (y = 0; y < (int)h; y++)
        for (x = 0; x < (int)cw; x++) {
            ak_wr8(dst + wh + (uint32_t)y * cw + x, cbp[(y / 2) * cw + x]);
            ak_wr8(dst + wh + wh / 2 + (uint32_t)y * cw + x, crp[(y / 2) * cw + x]);
        }
    {
        static int done;
        const char *pl = ak_env("HJX_ENG4PL");
        if (pl && *pl && !done) {
            char fn[512];
            done = 1;
            snprintf(fn, sizeof(fn), "%s-Y.raw", pl); FILE *f = fopen(fn, "wb");
            if (f) { fwrite(yp, 1, (size_t)w * h, f); fclose(f); }
            snprintf(fn, sizeof(fn), "%s-U.raw", pl); f = fopen(fn, "wb");
            if (f) { fwrite(cbp, 1, (size_t)cw * ch, f); fclose(f); }
            snprintf(fn, sizeof(fn), "%s-V.raw", pl); f = fopen(fn, "wb");
            if (f) { fwrite(crp, 1, (size_t)cw * ch, f); fclose(f); }
            snprintf(fn, sizeof(fn), "%s.txt", pl); f = fopen(fn, "w");
            if (f) { fprintf(f, "w=%u h=%u cw=%u ch=%u\n", w, h, cw, ch); fclose(f); }
        }
    }
    g_free(yp); g_free(cbp); g_free(crp);
}

static void ak_audio_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    ak_eng4_dump(opaque, off, val);
    {
        static int on = -1, n;
        if (on < 0) { const char *e = ak_env("HJX_ENGW"); on = (e && *e && e[0] != '0'); }
        if (on && (off & 0xfff) >= 0x14 && n < 4000)
            fprintf(stderr, "[engw] +%03x <- %08x (sz%u)\n", (unsigned)(off & 0xfff), (unsigned)val, size), n++;
    }
    AkAudio *s = opaque;
    off &= 0xfff;
    if (off + size > sizeof(s->r)) return;
    memcpy(s->r + off, &val, size);
    if (off == 0x00) {
        uint32_t wh = *(uint32_t *)(s->r + 4);
        uint32_t src = *(uint32_t *)(s->r + 0x08);
        uint32_t dst = *(uint32_t *)(s->r + 0x0c);
        if ((val & 0x100) == 0) s->r[0x10] &= ~0x01u;      /* 新命令：清完成位 */
        if ((val & 0xff) == 2) {                            /* 2 = 启动 YCbCr→RGB */
            {   /* 诊断：第 N 次转换后打开 exec 轨迹，看解码完到绘制之间到底走了哪些代码 */
                static int runcnt, logat = -1;
                const char *le = ak_env("HJX_ENG4LOG");
                if (logat < 0) logat = (le && *le) ? atoi(le) : 0;
                if (logat > 0 && ++runcnt >= logat) {
                    extern unsigned qemu_loglevel;
                    extern bool qemu_set_log(int, Error **);
                    Error *err = NULL;
                    if (!(qemu_loglevel & CPU_LOG_EXEC)) {
                        qemu_set_log((int)(qemu_loglevel | CPU_LOG_EXEC), &err);
                        fprintf(stderr, "[eng4] LOGON after %d runs\n", runcnt);
                    }
                    logat = 0;
                }
            }
            if (ak_env("HJX_ENG4TRACE"))
                fprintf(stderr, "[eng4] run w=%u h=%u src=%08x dst=%08x\n",
                        wh & 0xffff, (wh >> 16) & 0xffff, src, dst);
            ak_eng4_run(s, wh & 0xffff, (wh >> 16) & 0xffff, src, dst);
            s->r[0x10] |= 0x01;                             /* 完成位（同步搬完即置位） */
        }
    }
    if (off == 0x00 && (val & 0x10)) {
        uint32_t n = *(uint32_t *)(s->r + 0x30);
        const char *hs = ak_env("HJX_AUDIO_HZ");
        uint32_t hz = (hs && *hs) ? (uint32_t)atoi(hs) : 8000;
        int64_t ns;
        if (!n) n = 400;
        if (!hz) hz = 8000;
        ns = (int64_t)n * 1000000000LL / hz;
        s->r[0x34] &= ~0x01u;                  /* 新命令：先清完成位 */
        s->xfers++;
        timer_mod(s->done, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + ns);
        if (ak_env("HJX_AUDIO_TRACE")) {
            fprintf(stderr, "[audio] 启动 #%llu cfg=%08x n=%u hz=%u → %lld ns\n",
                    (unsigned long long)s->xfers, (unsigned)*(uint32_t *)(s->r + 4),
                    n, hz, (long long)ns);
        }
    }
}

static const MemoryRegionOps ak_audio_ops = {
    .read = ak_audio_read, .write = ak_audio_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl  = { .min_access_size = 1, .max_access_size = 4 },
};

/* ---------------------------------- LCD ---------------------------------- */
typedef struct AkLcd {
    AkRegFile reg;
    MemoryRegion iomem;
    QEMUTimer *done;
    int busy;
} AkLcd;

/* LCD/2D 引擎的"做完"标志。固件 2D 贴图例程（0x30159CA4）的流程是：
 * 写源/目的矩形、写 +0x04 的 bit0 启动位，然后轮询 +0x68 的 bit1 直到置位。
 * 我们原来把 +0x68 恒定返回 4（bit2），于是这个轮询永远不退出 —— 色拉英语一进
 * 启动画面就卡死在 0x30159DCC。这里按器件语义建模：写启动位后 busy，
 * HJX_LCDDONE_MS（默认 2ms）后置 done，+0x68 读回 4|2。 */
static void ak_lcd_done_cb(void *opaque)
{
    AkLcd *s = opaque;
    s->busy = 0;
}

static uint64_t ak_lcd_read(void *opaque, hwaddr off, unsigned size)
{
    AkLcd *s = opaque;

    if (off == 0x68) {
        /* bit2 恒置（历史值，开机/桌面路径依赖它）；bit1 = 引擎空闲/完成。
         * HJX_LCD68=<值> 可整体覆盖，供 A/B 对照。 */
        static int32_t v68 = -1;
        if (v68 < 0) {
            const char *e = ak_env("HJX_LCD68");
            v68 = e && *e ? (int32_t)strtoul(e, NULL, 0) : -1;
        }
        if (v68 >= 0) return (uint32_t)v68;
        return 4u | (s->busy ? 0u : 2u);
    }
    return ak_reg_read(&s->reg, off, size);
}

static void ak_lcd_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    AkLcd *s = opaque;
    static int cnt;
    if (ak_env("HJX_LCDTRACE"))
        fprintf(stderr, "[lcd] W %03x v=%08x n=%d\n", (unsigned)(off & 0xfff), (uint32_t)val, ++cnt);
    if ((off & 0xfff) == 0x18)
        ak_fb_track_page(val);
    /* 屏方向：+0x10 是两个 16 位字段（0x0140_00f0 = 竖屏 240x320；0x00f0_0140 = 横屏 320x240）。
     * 只是把这件硬件事实告诉前端（写 orient.txt），不改任何硬件语义。 */
    if ((off & 0xfff) == 0x10) {
        unsigned lo = (unsigned)(val & 0xffff), hi = (unsigned)(val >> 16);
        unsigned w = 0, h = 0;
        static unsigned ow, oh;
        /* 只认这两个整屏尺寸取值，其它 +0x10 写入是局部/中间值，忽略：
         *   0x0140_00f0 = 竖屏 240x320；0x00f0_0140 = 横屏 320x240 */
        if (hi == 0x0140u && lo == 0x00f0u) { w = 240; h = 320; }
        else if (hi == 0x00f0u && lo == 0x0140u) { w = 320; h = 240; }
        if (w && (w != ow || h != oh)) {
            const char *dir = ak_env("HJX_CTLOUT");
            ow = w; oh = h;
            if (dir && *dir) {
                char pp[512];
                FILE *fp;
                snprintf(pp, sizeof(pp), "%s/orient.txt", dir);
                fp = fopen(pp, "w");
                if (fp) { fprintf(fp, "%ux%u\n", w, h); fclose(fp); }
            }
        }
    }
    /* 续八十九：+0x04 bit0=1 是"提交这一帧"。此刻 +0x18 指向的页就是面板真正显示的那页；
     * 固件提交后会立刻把 +0x18 预置成另一页继续画，所以直接读 +0x18 拿到的是"还没画的页"，
     * 表现就是画面在桌面页和残影页（校准页/上一屏）之间来回跳。这里按固件真实提交语义记下来。 */
    if ((off & 0xfff) == 0x04 && (val & 1)) {
        uint32_t cur = (uint32_t)ak_reg_read(&s->reg, 0x18, 4);
        /* 启动 2D 引擎：先 busy，过 ms 再置 done（供 +0x68 轮询） */
        if (s->done) {
            static int32_t dms = -1;
            if (dms < 0) {
                const char *e = ak_env("HJX_LCDDONE_MS");
                dms = e && *e ? atoi(e) : 2;
                if (dms < 0) dms = 0;
            }
            s->busy = 1;
            timer_mod(s->done,
                      qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) +
                      (int64_t)dms * SCALE_MS);
        }
        if (ak_fb_is_ram(cur)) {
            if (ak_env("HJX_FBTRACE"))
                fprintf(stderr, "[lcd] COMMIT base=%08x\n", cur);
            ak_lcd_disp_base = cur;
        }
    }
    ak_reg_write(&s->reg, off, val, size);
}

static const MemoryRegionOps ak_lcd_ops = {
    .read = ak_lcd_read,
    .write = ak_lcd_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};

/* ---------------------------------- RTC ---------------------------------- */
static uint64_t ak_rtc_cmp;
static uint32_t ak_rtc_ctrl;
static long ak_tz_off(void)
{
    /* 真机 RTC 走本地时间；宿主机时钟是 UTC，这里补时区偏移（北京 +8h） */
    static long off = 0x7fffffff;
    if (off == 0x7fffffff) {
        time_t now = time(NULL);
        struct tm g;
        off = 0;
        /* 可移植的时区偏移：把 UTC 字段当本地时间反算一次，差值就是本地偏移
           （Windows/MinGW 没有 tm_gmtoff，wine 下 _timezone 还可能是 0，别靠它） */
        g = *gmtime(&now);
        g.tm_isdst = 0;
        {
            time_t gu = mktime(&g);
            if (gu != (time_t)-1) {
                off = (long)(now - gu);
            }
        }
    }
    return off;
}

uint32_t ak_rtc_set = 315532800;   /* 1980-01-01 基准（可被固件校准改写） */
static int ak_rtc_match_seen;
static uint64_t ak_rtc_read(void *opaque, hwaddr off, unsigned size)
{
    if (ak_env("HJX_RTCTRACE")) {
        static unsigned long long n;
        if (n++ < 4000) {
            CPUARMState *e = first_cpu ? (CPUARMState *)cpu_env(first_cpu) : NULL;
            fprintf(stderr, "[rtc] t=%llu R %03x sz=%d pc=%08x lr=%08x\n",
                    (unsigned long long)ak_intc.ticks, (unsigned)(off & 0xfff), size,
                    e ? (unsigned)e->regs[15] : 0u, e ? (unsigned)e->regs[14] : 0u);
        }
    }
    static int sec_flag;
    static int64_t last_sec_rtc = -1;
    int64_t sec = (int64_t)time(NULL) + ak_tz_off();   /* 本机时区的本地时间 */
    if (last_sec_rtc < 0) last_sec_rtc = sec;
    if (sec != last_sec_rtc) { last_sec_rtc = sec; sec_flag = 1; }   /* 秒脉冲 */
    if (off == 0x10) {
        /* 状态字：bit0 = 每秒脉冲；bit7 = 比较命中（级别位，写 0x10 清）；
         * bit28 = 就绪（固件在 0x3015AC0C 之后等这一位）；bit7 的"忙"语义
         * 与命中合并，因为固件在等它时没有超时保护。 */
        uint32_t v = (ak_rtc_ctrl & 0x10000000u);
        uint64_t now = (uint64_t)(sec - ak_rtc_set);
        if (ak_rtc_cmp && now >= ak_rtc_cmp) { v |= 0x80u; ak_rtc_match_seen = 1; }
        if (sec_flag) { v |= 0x01u; sec_flag = 0; }
        v |= 0x10000000u;
        return v;
    }
    if (off == 0x14 && ak_rtc_fixed != 0xffffffffu) {
        return ak_rtc_fixed;
    }
    if (off == 0x14) {
        if (ak_rtc_bcd) {
            /* BCD：yymmddhhmmss 压成 32 位不够，这里只试 yymmddhh */
            struct tm tm;
            time_t t = (time_t)(sec - ak_rtc_set);
            gmtime_r(&t, &tm);
            return (uint32_t)((tm.tm_year % 100) << 24 | tm.tm_mon << 16 |
                              tm.tm_mday << 8 | tm.tm_hour);
        }
        return (uint32_t)(sec - ak_rtc_set);
    }
    return 0;
}

/* RTC 计数器 + 比较器模型（对应固件 0x3015ABF4 的用法）：
 *   读 0x14 拿当前秒数 → 写 0x04 = 秒数+N → 开控制位 → 轮询 0x10 bit7
 * 即"等到比较点"的定时器。这里让计数器跟着真实时间走，比较命中时把
 * 0x10 的 bit7 置起（读完/写清后复位），固件由此得到每秒/每 N 秒的事件。 */
static uint64_t ak_rtc_cmp;
static uint32_t ak_rtc_ctrl;
static int ak_rtc_match_seen;

static void ak_rtc_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    switch (off) {
    case 0x00:                    /* 设定当前时间（距 1980-01-01 的秒数） */
        if ((uint32_t)val < 0xF0000000u) {
            ak_rtc_set = (uint32_t)((int64_t)time(NULL) + ak_tz_off() - (int64_t)(int32_t)val);
            if (ak_env("HJX_RTCTRACE"))
                fprintf(stderr, "[rtc] 校准时间 = %u s (新基准 %lld)\n",
                        (unsigned)val, (long long)ak_rtc_set);
        } else {
            ak_rtc_ctrl = (uint32_t)val;
        }
        break;
    case 0x08: case 0x0c:
        ak_rtc_ctrl = (uint32_t)val;
        break;
    case 0x04:                       /* 比较值（秒） */
        ak_rtc_cmp = val;
        ak_rtc_match_seen = 0;
        break;
    case 0x10:                       /* 写状态字：W1C 清事件位 */
        ak_rtc_match_seen = 0;
        break;
    case 0x18:
        ak_rtc_match_seen = 0;
        break;
    default:
        break;
    }
    if (ak_env("HJX_RTCTRACE")) {
        fprintf(stderr, "[rtc] W %03x = %08x\n", (unsigned)off, (unsigned)val);
    }
}

static const MemoryRegionOps ak_rtc_ops = {
    .read = ak_rtc_read,
    .write = ak_rtc_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};

/* --------------------------------- 机器 ---------------------------------- */
struct Ak3223V100State {
    MachineState parent;

    MemoryRegion low_ram;
    MemoryRegion sys_ram;
    MemoryRegion periph;

    AkUart uart;
    AkLcd lcd;
    MemoryRegion kb;
    AkNand nand;
    AkRegFile gpio;
    MemoryRegion gpio_iomem;
    MemoryRegion rtc_iomem;

    MemoryRegion *sysmem;
    ARMCPU *cpu;
    uint32_t entry;
};

static void ak3223_v100_reset(void *opaque)
{
    Ak3223V100State *s = opaque;
    CPUARMState *env = &s->cpu->env;

    env->regs[15] = s->entry;
    env->regs[0] = 0;
    env->regs[1] = 0;
    env->regs[2] = 0;
    /* 实证（续二十六之二）：AIF 属于 CACHED_CPSR_BITS，cpsr_write 从不把它们写进
     * uncached_cpsr，只写 daif。所以 uncached_cpsr 里若带上 I，就会永远带着，并且
     * 经 cpsr_read() 混进每一次异常进入时保存的 SPSR -> 每次 eret 都把 I 再装回 daif，
     * 表现为"中断只能进一次就彻底停摆"。这里只写模式位，屏蔽位交给 daif。 */
    env->uncached_cpsr = ARM_CPU_MODE_SVC;
    /* 复位语义：I/F 屏蔽、A 放开。固件随后会自己 msr cpsr_fsxc 改写屏蔽位。 */
    env->daif = CPSR_I | CPSR_F;

    /* 中断控制器归零；节拍定时器重新起跑 */
    ak_intc_reset_state();
    /* 节拍源不在这里起跑：按“中断源被放行才开始计数”的器件语义，
     * 在固件第一次把 mask 里的节拍位清零（开该中断）时才武装，见 ak_pio_write。 */

    /* 诊断：每次复位时改写字面量，验证「初始帧 pc 应为任务启动桩」的假设 */
    {
        const char *v = ak_env("HJX_TASKFIX");   /* 装载器的“任务入口修正”，随装载器一同生效 */
        if (!v) v = ak_env("HJX_LOADER_ENTRY");  /* 兼容旧名 */
        if (ak_hdr()) v = NULL, v = "skip";
        if (!(v && strcmp(v, "skip") == 0)) {
            uint32_t val = (v && *v) ? (uint32_t)strtoul(v, NULL, 0) : 0x30157C6Cu;
            uint8_t *ram = memory_region_get_ram_ptr(&s->sys_ram);
            uint32_t *p = (uint32_t *)(ram + (0x301580FC - AK_IMAGE_LOAD));
            if (*p != val) {
                fprintf(stderr, "[ak3223] loader: 任务入口修正 %08x -> %08x\n", *p, val);
                *p = val;
            }
        }
    }
    /* 装载器的“任务常量”修正二：Idle 任务入口。
     * 0x301581A0 里的 0x30157D18 落在 task_set_stack_limit 中段（无对应 push，pop 必崩），
     * 而同文件里与它同批的 0x301580FC 也恰好偏低 0x24；+0x24 = 0x30157D3C 正是 `b .`（标准空转体）。 */
    {
        const char *v = ak_env("HJX_IDLEFIX");
        uint32_t val = (v && *v) ? (uint32_t)strtoul(v, NULL, 0) : 0x30157D3Cu;
        if ((!v || *v) && !ak_hdr()) {
            uint8_t *ram = memory_region_get_ram_ptr(&s->sys_ram);
            uint32_t *p = (uint32_t *)(ram + (0x301581A0 - AK_IMAGE_LOAD));
            if (*p != val) {
                fprintf(stderr, "[ak3223] loader: Idle 入口修正 %08x -> %08x\n", *p, val);
                *p = val;
            }
        }
    }
    /* 装载器的“任务常量”修正三：Refresh_Task 入口（0x30002B24）。
     * 与上面两处完全同一规律：存的是「真实入口 − 0x24」。
     *   0x30002960 = ldr r0,[pc,#..]; ldr r0,[r0,#4]; mov pc,lr  —— 只是个取值小函数，跑了立刻返回，
     *   于是 Refresh_Task 一进尾声 while(1) svc#0，整个系统停在“空转”。
     *   0x30002960 + 0x24 = 0x30002984 = push {r4,r5,r6,r7,r8,sb,lr}; sub sp,#0x14; bl 0x300005c4 ... 真任务体。
     * 结论：装载器给任务入口统一 +0x24。此处沿用同一“装载器行为”写法，不改固件代码段。 */
    {
        const char *v = ak_env("HJX_RTASKFIX");   /* 前沿开关：默认关，本轮打开后会崩在 NAND 探测返回处 */
        uint32_t val = (v && *v) ? (uint32_t)strtoul(v, NULL, 0) : 0x30002984u;
        if (v && *v && strcmp(v, "0") != 0 && !ak_hdr()) {
            uint8_t *ram = memory_region_get_ram_ptr(&s->sys_ram);
            uint32_t *p = (uint32_t *)(ram + (0x30002B24 - AK_IMAGE_LOAD));
            if (*p != val) {
                fprintf(stderr, "[ak3223] loader: Refresh_Task 入口修正 %08x -> %08x\n", *p, val);
                *p = val;
            }
        }
    }
    /* 诊断：复位时把镜像自带向量表铺到 0x0（放在这里才早于任何 TB 翻译） */
    {
        const char *v = ak_env("HJX_VECTORS");
        if (v && *v) {
            uint8_t *src = memory_region_get_ram_ptr(&s->sys_ram);
            uint8_t *dst = memory_region_get_ram_ptr(&s->low_ram);
            memcpy(dst, ak_hdr() ? src : src + 0x24, 0x20);
            fprintf(stderr, "[ak3223] reset: 已铺向量, PA8=%08x\n",
                    *(uint32_t *)(dst + 8));
        }
    }
    /* ---- 模拟 NAND 引导装载器：在 PA 0x0 建启动期异常向量页 ----
     * OS 只在 0x30FFFF00 放“处理地址”（undef/pabt/dabt = 0x3015ACA8/ACE0/AD18），
     * 把它变成 0x0 起可执行的兜底跳转是装载器的活：
     * 每槽用 ldr pc,[pc,#0x18]，地址池跟在 0x20 往后。 */
    {
        uint8_t *dst = memory_region_get_ram_ptr(&s->low_ram);
        uint32_t swi = 0x300002AC;   /* 续二十九：默认直接指向指令派发器（真 SVC 现场），不再铺胶水 */
        const char *sv = ak_env("HJX_SWI");
        if (sv && *sv) {
            swi = (uint32_t)strtoul(sv, NULL, 0);
        }
        /* ---- 模拟装载器的 SVC 入口胶水（swi #N 向量槽里的东西）----
         * 依据派发器 0x300002AC 的栈算术反推（旧写 0x300002D0 是漏算 0x24 头）：
         *   sub sp,#4; push {r8,sb}; str r8,[sp,#8]; pop {r8,sb,pc}
         * 它恰好吃掉 3 个字，且让 sp 停在“进入时 sp-8”，随后跳到表项 handler；
         * 表项 [0]=0x301E0AA0 是 `pop {r3,pc}`，要求栈上正好压着 {r3,lr}。
         * 所以真正的入口形态应是：sub lr,lr,#4; push {r3,lr}; b 0x300002AC。
         * 引导装载器缺失，这里按该形态重建（属于装载器行为，不改固件）。
         *   HJX_SWI_SHIM=2     → 上述三条（留在 SVC）
         *   HJX_SWI_SHIM=2sys  → 先 msr cpsr_c,#0x1f 转 SYS，用任务自己的栈
         */
        const char *shim = ak_env("HJX_SWI_SHIM");
        if (!shim || !*shim) {
            /* 续二十九：默认不铺胶水。旧胶水(6/7/5/2/4)会破坏真 SVC 的 SPSR_svc/lr，实证有害。
             * 需要复验时用 HJX_SWI_SHIM=6 等显式打开。 */
            shim = NULL;
        }
        if (shim && strcmp(shim, "0") == 0) {
            shim = NULL;
        }
        if (shim && *shim) {
            uint32_t *t = (uint32_t *)(dst + 0x40);
            int n = 0;
            if (strcmp(shim, "2sys") == 0) {
                t[n++] = 0xE321F01F;                 /* msr cpsr_c, #0x1f (SYS) */
            }
            if (strcmp(shim, "1") == 0 || strcmp(shim, "1sys") == 0) {
                t[n++] = 0xE24EE004;                 /* sub lr, lr, #4 （错：会读到 svc 前一条） */
            }
            if (strcmp(shim, "5") == 0) {
                /* 正解形态（HB_SHIM5）：
                 * 派发器入口要求 lr=svc+4，且它自己会 add lr,lr,#4 后跳 handler。
                 * 表项 handler 是 pop {r3,pc}，所以第二字必须是一个「异常返回桩」：
                 *   retstub: movs pc,lr   ← 用 SPSR 恢复用户 CPSR 并跳到 svc+4，
                 * 之后 svc 后半句 `mov pc,lr` 才能拿到用户 lr（SVC 与 USR 的 lr 是独立寄存器）。
                 *   0x40 ldr ip,[pc,#0x10] → [0x58]=0x64 (retstub)
                 *   0x44 push {r3, ip}
                 *   0x48 ldr pc,[pc,#0x10] → [0x60]=0x300002AC
                 *   0x64 retstub: movs pc, lr
                 */
                t[n++] = 0xE59FC010;   /* ldr ip,[pc,#0x10]  → [0x58] */
                t[n++] = 0xE92D1008;   /* push {r3, ip} */
                t[n++] = 0xE59FF010;   /* ldr pc,[pc,#0x10]  → [0x60] */
                t[n++] = 0xE1A00000;
                t[n++] = 0xE1A00000;
                t[n++] = 0xE1A00000;
                t[n++] = 0x00000064;   /* 0x58: retstub */
                t[n++] = 0xE1A00000;
                t[n++] = 0x300002AC;   /* 0x60: 派发器 */
                t[n++] = 0xE1B0F00E;   /* 0x64: movs pc, lr （异常返回） */
                swi = 0x40;
                fprintf(stderr, "[ak3223] loader: SVC 胶水(5)@0x40 + 返回桩 movs pc,lr@0x64\n");
                goto shim_done;
            }
            if (strcmp(shim, "6") == 0) {
                /* HB_SHIM6（本轮正解）：svc 从 USR/SYS 发出，硬件只把 lr_svc 设成 svc+4，
                 * 用户返回地址仍在 lr_usr 里（banked，未被破坏）。
                 * 因此：
                 *   0x40 mov ip,lr        ; ip = svc+4（SVC bank，硬件刚设）
                 *   0x44 msr cpsr_c,#0x1f ; →SYS：sp/lr 变成用户现场
                 *   0x48 push {r3,lr}     ; 帧 {r3_orig, lr_usr} —— 用户返回地址存入帧
                 *   0x4C mov lr,ip        ; 现在可以安全覆盖 lr：派发器要 [lr-4]=svc 字
                 *   0x50 ldr pc,[pc,#4]   ; → [0x5C] = 0x300002AC
                 * 派发器 pop {r8,sb,pc} 后 sp 正好停在帧基址，表项 handler 的
                 * pop {r3,lr} 拿回 r3 与用户返回地址；handler 体在 SYS 模式跑（特权），
                 * 末尾 `mov pc,lr` 直接回到调用者。全程无需返回桩。 */
                t[n++] = 0xE1A0C00E;   /* 0x40 mov ip, lr */
                t[n++] = 0xE321F01F;   /* 0x44 msr cpsr_c, #0x1f (SYS) */
                t[n++] = 0xE92D4008;   /* 0x48 push {r3, lr} */
                t[n++] = 0xE1A0E00C;   /* 0x4C mov lr, ip */
                t[n++] = 0xE59FF000;   /* 0x50 ldr pc,[pc,#0] → [0x58]（ARM pc=+8）*/
                t[n++] = 0xE1A00000;   /* 0x54 nop */
                t[n++] = 0x300002AC;   /* 0x5C 派发器 */
                swi = 0x40;
                fprintf(stderr, "[ak3223] loader: SVC 胶水(6)@0x40 SYS-frame{r3,lr_usr}\n");
                goto shim_done;
            }
            if (strcmp(shim, "7") == 0) {
                /* HB_SHIM7：shim6 基础 + 两处关键修正
                 *  (a) push 必须单条 {r3,lr}：拆成两条 push {r3} 会把帧顺序写成
                 *      {retstub, r3}，handler `pop {r3,pc}` 于是 pc=r3(常为0)→ 跳 PA0 复位；
                 *  (b) 整条 syscall 链路 I=1/F=1（不可抢占），用户 CPSR 与 lr_usr 存进
                 *      loader 全局 glb(0x640)，帧第二字放"返回桩"，
                 *      返回桩用 glb[1] 做 msr cpsr_fsxc 异常返回（恢复 USR + I 位），再跳 glb[2]。
                 *   glb: [0]=svc+4  [1]=用户CPSR  [2]=用户返回地址(lr_usr)
                 *   0x40 ldr ip,[pc,#0x2c] →0x74=glb
                 *   0x44 str lr,[ip]         ; glb[0]=svc+4
                 *   0x48 mrs lr,spsr         ; lr=用户CPSR
                 *   0x4c str lr,[ip,#4]      ; glb[1]=用户CPSR
                 *   0x50 msr cpsr_c,#0xdf    ; →SYS|I|F
                 *   0x54 str lr,[ip,#8]      ; glb[2]=lr_usr
                 *   0x58 ldr lr,[pc,#0x18]   →0x78=0x80(retstub)
                 *   0x5c push {r3,lr}        ; 帧 {r3, retstub}
                 *   0x60 ldr ip,[pc,#0x0c]   →0x74=glb
                 *   0x64 ldr lr,[ip]         ; lr=svc+4
                 *   0x68 ldr pc,[pc,#0x0c]   →0x7c=派发器
                 *   0x74 glb  0x78 retstub  0x7c 派发器
                 * 0x80 retstub: ldr ip,[pc,#0x14];ldr ip,[ip,#4];msr cpsr_fsxc,ip;
                 *               ldr ip,[pc,#8];ldr ip,[ip,#8];mov pc,ip  ; 0x9c=glb
                 */
                t[n++] = 0xE59FC02C;   /* 0x40 ldr ip,[pc,#0x2c] */
                t[n++] = 0xE58CE000;   /* 0x44 str lr,[ip] */
                t[n++] = 0xE14FE000;   /* 0x48 mrs lr, spsr */
                t[n++] = 0xE58CE004;   /* 0x4c str lr,[ip,#4] */
                t[n++] = 0xE321F0DF;   /* 0x50 msr cpsr_c,#0xdf (SYS|I|F) */
                t[n++] = 0xE58CE008;   /* 0x54 str lr,[ip,#8]  (lr=lr_usr) */
                t[n++] = 0xE59FE018;   /* 0x58 ldr lr,[pc,#0x18] → 0x78 */
                t[n++] = 0xE92D4008;   /* 0x5c push {r3,lr} → 帧 {r3,retstub} */
                t[n++] = 0xE59FC00C;   /* 0x60 ldr ip,[pc,#0xc] → 0x74 */
                t[n++] = 0xE59CE000;   /* 0x64 ldr lr,[ip] */
                t[n++] = 0xE59FF00C;   /* 0x68 ldr pc,[pc,#0xc] → 0x7c */
                t[n++] = 0xE1A00000;   /* 0x6c nop */
                t[n++] = 0xE1A00000;   /* 0x70 nop */
                t[n++] = 0x00000640;   /* 0x74 glb */
                t[n++] = 0x00000080;   /* 0x78 retstub */
                t[n++] = 0x300002AC;   /* 0x7c 派发器 */
                t[n++] = 0xE59FC014;   /* 0x80 ldr ip,[pc,#0x14] → 0x9c */
                t[n++] = 0xE59CC004;   /* 0x84 ldr ip,[ip,#4]   ; 用户 CPSR */
                t[n++] = 0xE12FF00C;   /* 0x88 msr cpsr_fsxc, ip */
                t[n++] = 0xE59FC008;   /* 0x8c ldr ip,[pc,#8] → 0x9c */
                t[n++] = 0xE59CC008;   /* 0x90 ldr ip,[ip,#8]   ; 用户返回地址 */
                t[n++] = 0xE1A0F00C;   /* 0x94 mov pc, ip */
                t[n++] = 0xE1A00000;   /* 0x98 nop */
                t[n++] = 0x00000640;   /* 0x9c glb */
                swi = 0x40;
                fprintf(stderr, "[ak3223] loader: SVC 胶水(7)@0x40 SYS|I 帧{r3,retstub} glb=0x640\n");
                goto shim_done;
            }
            if (strcmp(shim, "4") == 0) {
                /* 完整形态：帧第二字 = “回用户尾声”，handler 的 pop {r3,pc} 直接落到它上头。
                 * 尾声在 SYS 模式用 lr(=用户 lr) 返回，顺带把模式降回非特权栈。
                 *   0x40 ldr ip,[pc,#0x10] → [0x58] = epilogue
                 *   0x44 push {r3, ip}
                 *   0x48 ldr pc,[pc,#0x10] → [0x60] = 0x300002AC
                 *   0x58 epilogue 指针, 0x60 派发器
                 *   0x64 epilogue: msr cpsr_c,#0x1f ; mov pc,lr
                 */
                t[n++] = 0xE59FC010;
                t[n++] = 0xE92D1008;
                t[n++] = 0xE59FF010;
                t[n++] = 0xE1A00000;
                t[n++] = 0xE1A00000;
                t[n++] = 0xE1A00000;
                t[n++] = 0x64;                       /* 0x58: epilogue 地址 */
                t[n++] = 0xE1A00000;
                t[n++] = 0x300002AC;                 /* 0x60: 派发器 */
                t[n++] = 0xE321F01F;                 /* 0x64: msr cpsr_c,#0x1f (SYS) */
                t[n++] = 0xE1A0F00E;                 /* 0x68: mov pc, lr */
                swi = 0x40;
                fprintf(stderr, "[ak3223] loader: SVC 胶水(%s)@0x40 + 尾声@0x64, 槽值=%08x\n", shim, swi);
                goto shim_done;
            }
            t[n++] = 0xE92D4008;                     /* push {r3, lr}：lr=svc+4，派发器读 [lr,#-4] 正好是 svc 字 */
            /* b 只有 ±32MB，0x300002AC 在 ROM 区，必须走字面量：
             * ldr pc,[pc,#0] @0x48 → 取 [0x50]；0x4C 空；0x50 放 0x300002AC */
            t[n++] = 0xE59FF000;                     /* ldr pc, [pc, #0] */
            t[n++] = 0xE1A00000;                     /* nop 占位 */
            t[n++] = 0x300002AC;                     /* 派发器 */
            swi = 0x40;
            fprintf(stderr, "[ak3223] loader: SVC 胶水(%s)@0x40, 槽值=%08x\n", shim, swi);
        shim_done: ;
        }
        /* ---- IRQ 向量桩（装载器行为）----
         * 实证：IRQ 内核 0x301E0BA4（旧写 0x301E0BC8 漏算 0x24）一进来就 `mrs lr,apsr` 把 lr 冲掉，它并不自己
         * 保存返回地址；它从 OS 全局 0x3068B9A4(pc) / 0x3068B9A8(cpsr) 取中断现场
         * （SVC 内核 0x301E0AC4 是自己存这两处的，IRQ 内核则假定向量桩已存好）。
         * 所以向量桩必须：存 lr-4 → 0x3068B9A4；存 spsr → 0x3068B9A8；再跳内核。 */
        if (ak_env("HJX_IRQSTUB")) {
            /* 放在 0xA0，别覆盖 0x00..0x3C 的 8 条向量桩和地址池 */
            uint32_t *t = (uint32_t *)(dst + 0xA0);
            t[0] = 0xE59F0018;      /* 0xA0 ldr r0,[pc,#0x18] → [0xC0] */
            t[1] = 0xE24E1004;      /* 0xA4 sub r1, lr, #4 */
            t[2] = 0xE5801000;      /* 0xA8 str r1, [r0]  ：存中断现场 pc */
            t[3] = 0xE10F1000;      /* 0xAC mrs r1, spsr */
            t[4] = 0xE5801004;      /* 0xB0 str r1, [r0, #4]：存中断现场 cpsr */
            t[5] = 0xE59F000C;      /* 0xB4 ldr r0,[pc,#0xc] → [0xC8] = 0x20000014 */
            t[6] = 0xE5900000;      /* 0xB8 ldr r0,[r0]      ：读一次挂起字（确认中断源）*/
            t[7] = 0xE59FF008;      /* 0xBC ldr pc,[pc,#8] → [0xCC] = 0x301E0BA4 */
            t[8] = 0x3068B9A4;      /* 0xC0: OS 的“中断现场 pc”全局 */
            t[9] = 0xE1A00000;      /* 0xC4 nop */
            t[10] = 0x20000014;     /* 0xC8: INTC 挂起字（模型按 HJX_INTC_RC 读清）*/
            t[11] = 0x301E0BA4;     /* 0xCC: IRQ 内核 */
            fprintf(stderr, "[ak3223] loader: IRQ 向量桩@0x18（存现场→0x3068B9A4/A8）\n");
        }
        /* ---- 引导段替身（HJX_BOOTSTUB）------------------------------------
         * 真机上这一步由 NAND 0x0~0x40000 的出厂引导段完成；1.0/4.0 的升级包都不带它
         * （flh 头起始偏移都是 0x40000），6.1 则运行时自建向量所以不受影响。
         * 这里只复现引导段做的两件**搬运**，不改固件一个字节：
         *   1) 把镜像自带的 8 条 `b` 异常向量搬到 PA 0x0；
         *   2) 把 0x30FFFF00 表填成固件自己的默认处理器（4.0 = 0x3015506C，
         *      1.0 = 0x30154FA8，均取自各版固件内装表函数写的常量）。
         * 注意：这是“引导段替身”，不是原厂代码，只为在缺引导段时能观察固件行为。 */
        {
            const char *bs = ak_env("HJX_BOOTSTUB");
            if (bs && *bs && strcmp(bs, "0") != 0) {
                uint8_t *src = memory_region_get_ram_ptr(&s->sys_ram);
                uint8_t *dst2 = memory_region_get_ram_ptr(&s->low_ram);
                const char *hs = ak_env("HJX_BOOTSTUB_H");
                uint32_t h = (hs && *hs) ? (uint32_t)strtoul(hs, NULL, 0) : 0x3015506Cu;
                uint8_t *code = src;
                if (src[3] != 0xEA) code = src + 0x24;   /* 头还没剥时向量在 +0x24 */
                uint32_t *tbl = (uint32_t *)(src + (0x30FFFF00u - AK_IMAGE_LOAD));
                int k;
                /* 续六十九：4.0 的 8 条向量全是 `b` 到**低地址**（0x18→0x1A0 派发器，
                 * 0x08→0x2A4 SWI 派发器），所以低 RAM 里不能只有 8 个字，异常入口本体
                 * 也必须在 0x0 之后那一小段里。真机上这段是出厂引导段把镜像开头
                 * （向量+派发器，约 0x400 字节）整块搬到 0x0 的结果。
                 * HJX_LOWCOPY=<字节数> 控制搬多少，默认仍是老的 0x20（只搬向量），
                 * 不改变 6.1 的既有行为。 */
                {
                    const char *lc = ak_env("HJX_LOWCOPY");
                    int lowcopy = (lc && *lc) ? (int)strtoul(lc, NULL, 0) : 0x20;
                    if (lowcopy < 0x20) lowcopy = 0x20;
                    if (lowcopy > 0x1000) lowcopy = 0x1000;
                    memcpy(dst2, code, (size_t)lowcopy);
                    fprintf(stderr, "[ak3223] BOOTSTUB: 低段搬运 %d 字节到 0x0\n", lowcopy);
                }
                for (k = 1; k < 0x40; k++) tbl[k] = h;
                tbl[0] = 0;
                fprintf(stderr, "[ak3223] BOOTSTUB: 向量搬 0x0(%s)，0x30FFFF00[1..3F]=%08x，首字=%08x，SCTLR=%08x(A=%d M=%d U=%d)\n",
                        code == src ? "0x0" : "0x24", h, *(uint32_t *)code,
                        (unsigned)env->cp15.sctlr_el[1],
                        (int)((env->cp15.sctlr_el[1] >> 1) & 1),
                        (int)(env->cp15.sctlr_el[1] & 1),
                        (int)((env->cp15.sctlr_el[1] >> 22) & 1));
            }
        }
        const char *irqv = ak_env("HJX_IRQ");
        uint32_t ak_irq_entry = (irqv && *irqv) ? (uint32_t)strtoul(irqv, NULL, 0)
                                                : 0x301E0B64u;  /* 续二十六实证入口 */
        uint32_t ak_vec[8] = {
            0x30000044,   /* reset */
            0x3015ACA8,   /* undef */
            swi,          /* swi */
            0x3015ACE0,   /* pabt  */
            0x3015AD18,   /* dabt  */
            0x3015ACA8,   /* 保留  */
            (ak_env("HJX_IRQSTUB") ? 0xA0u : ak_irq_entry), /* irq */
            0x3015AD18,   /* fiq   */
        };
        int i;
        const char *bs2 = ak_env("HJX_BOOTSTUB");
        int use_stub = (bs2 && *bs2 && strcmp(bs2, "0") != 0);
        for (i = 0; i < 8; i++) {
            if (use_stub) {
                /* 引导段替身：用镜像自带的 8 条 `b`（4.0/1.0 都是这套），
                 * 不再用 6.1 的 ldr pc 向量桩（那是 6.1 的地址，套到 4.0 上是错的） */
                uint8_t *s2 = memory_region_get_ram_ptr(&s->sys_ram);
                uint8_t *c2 = (s2[3] == 0xEA) ? s2 : s2 + 0x24;
                *(uint32_t *)(dst + i * 4) = *(uint32_t *)(c2 + i * 4);
            } else {
                *(uint32_t *)(dst + i * 4) = 0xE59FF018;
                *(uint32_t *)(dst + 0x20 + i * 4) = ak_vec[i];
            }
        }
    }
}


/* ---- 诊断用：把一段外部窗口（0x40000000 等）做成 IO 区，读写都记账 ----
 * 目的：4.0 启动时到底有没有去摸 0x40000000、摸的是哪个偏移。 */
static uint8_t *ak_win_data;
static size_t   ak_win_size;
static long     ak_win_n;
static uint64_t ak_win_read(void *opaque, hwaddr off, unsigned size)
{
    uint64_t v = 0;
    if (ak_win_n < 200) {
        fprintf(stderr, "[win] R %08x sz=%u pc=%08x\n", (unsigned)off, size, (unsigned)ak_cpu_pc());
        {
            CPUState *cs0 = qemu_get_cpu(0);
            if (cs0) {
                CPUARMState *e0 = (CPUARMState *)cpu_env(cs0);
                fprintf(stderr, "[win]   r0=%08x r1=%08x r2=%08x r3=%08x lr=%08x sp=%08x cpsr=%08x\n",
                        (unsigned)e0->regs[0], (unsigned)e0->regs[1], (unsigned)e0->regs[2],
                        (unsigned)e0->regs[3], (unsigned)e0->regs[14], (unsigned)e0->regs[13],
                        (unsigned)e0->uncached_cpsr);
            }
        }
        ak_win_n++;
    }
    if (ak_win_data && off + size <= ak_win_size)
        memcpy(&v, ak_win_data + off, size);
    return v;
}
static void ak_win_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    if (ak_win_n < 200) {
        fprintf(stderr, "[win] W %08x v=%08x pc=%08x\n", (unsigned)off, (uint32_t)val, (unsigned)ak_cpu_pc());
        ak_win_n++;
    }
}
static const MemoryRegionOps ak_win_ops = {
    .read = ak_win_read, .write = ak_win_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 1, .max_access_size = 4 },
    .impl = { .min_access_size = 1, .max_access_size = 4 },
};

static void ak3223_v100_init(MachineState *machine)
{
    Ak3223V100State *s = AK3223_V100_MACHINE(machine);
    MemoryRegion *sysmem = get_system_memory();
    Object *cpuobj;
    int image_size;

    s->sysmem = sysmem;

    /* ---- CPU ---- */
    cpuobj = object_new(machine->cpu_type);
    s->cpu = ARM_CPU(cpuobj);
    qdev_realize(DEVICE(cpuobj), NULL, &error_fatal);

    /* ---- RAM ---- */
    memory_region_init_ram(&s->low_ram, NULL, "ak3223.low-ram",
                           AK_LOW_RAM_SIZE, &error_fatal);
    memory_region_add_subregion(sysmem, AK_LOW_RAM_BASE, &s->low_ram);

    memory_region_init_ram(&s->sys_ram, NULL, "ak3223.system-ram",
                           AK_SYS_RAM_SIZE, &error_fatal);
    memory_region_add_subregion(sysmem, AK_SYS_RAM_BASE, &s->sys_ram);

    /* 实验开关：4.0 固件启动时会访问 0x4000_0000 段（DFAR 0x40008600 / 0x40108018），
     * 该段在 6.1 流程里从没被碰过。开 HJX_RAM40=1 在那里挂一块 32MB RAM，
     * 用来验证"4.0 是否要求第二块 DRAM"这个假设。 */
    /* 诊断：把任意文件（例如 NAND 镜像）按 0x40000000 起的窗口 mmap 进去。
     * 用来验证"4.0 是不是把 NAND 当成内存映射窗口访问"这个假设。 */
    {
        const char *wi = ak_env("HJX_WINIMG");
        if (wi && *wi) {
            int fd = open(wi, O_RDONLY);
            if (fd >= 0) {
                off_t fl = lseek(fd, 0, SEEK_END);
                size_t wsz = (size_t)((fl + 0xfff) & ~0xfff);
#ifndef _WIN32
                void *m = mmap(NULL, wsz, PROT_READ, MAP_PRIVATE, fd, 0);
                if (m != MAP_FAILED) {
                    ak_win_data = m; ak_win_size = wsz;
                    static MemoryRegion wmr;
                    memory_region_init_io(&wmr, NULL, &ak_win_ops, NULL, "ak3223.win-img", wsz);
                    memory_region_add_subregion(sysmem, 0x40000000ULL, &wmr);
                    fprintf(stderr, "[ak3223] 窗口：0x40000000 ← %s（%zu 字节 mmap）\n", wi, wsz);
                }
#else
                fprintf(stderr, "[ak3223] HJX_WINIMG 在 Windows 构建里不可用（无 mmap）\n");
#endif
            }
        }
    }
    if (ak_env("HJX_RAM40") && atoi(ak_env("HJX_RAM40"))) {
        static MemoryRegion ram40;
        const char *rp = ak_env("HJX_RES40");     /* 可选：把某个文件铺到 0x40000000 */
        size_t sz = 32 * MiB;
        if (rp && *rp) {
            FILE *f = fopen(rp, "rb");
            if (f) {
                fseek(f, 0, SEEK_END); long fl = ftell(f); fseek(f, 0, SEEK_SET);
                if (fl > 0) sz = (size_t)fl;
                fclose(f);
            }
        }
        if (rp && *rp) {
            FILE *f = fopen(rp, "rb");
            if (f) {
                fseek(f, 0, SEEK_END); long fl = ftell(f); fseek(f, 0, SEEK_SET);
                if (fl > 0) sz = (size_t)fl;
                sz = (sz + 0xfff) & ~(size_t)0xfff;
                ak_win_data = g_malloc0(sz);
                ak_win_size = fread(ak_win_data, 1, sz, f);
                fclose(f);
            }
            static MemoryRegion winmr;
            memory_region_init_io(&winmr, NULL, &ak_win_ops, NULL, "ak3223.win-40", sz);
            memory_region_add_subregion(sysmem, 0x40000000ULL, &winmr);
            fprintf(stderr, "[ak3223] 实验：0x40000000 挂监视窗口（%zu 字节，读记日志）\n", ak_win_size);
        } else {
            sz = (sz + 0xfff) & ~(size_t)0xfff;
            memory_region_init_ram(&ram40, NULL, "ak3223.ram-40", sz, &error_fatal);
            memory_region_add_subregion(sysmem, 0x40000000ULL, &ram40);
            fprintf(stderr, "[ak3223] 实验：0x40000000 挂 32MB RAM\n");
        }
    }

    /* ---- 外设窗口：先整块 unimp，能读到 0、写进黑洞并打日志 ---- */
    static MemoryRegion pio_mr;
    memory_region_init_io(&pio_mr, NULL, &ak_pio_ops, NULL,
                          "ak3223.periph", AK_PERIPH_SIZE);
    memory_region_add_subregion(sysmem, AK_PERIPH_BASE, &pio_mr);

    /* ---- UART ---- */
    qemu_chr_fe_init(&s->uart.chr, serial_hd(0), &error_fatal);
    memory_region_init_io(&s->uart.iomem, NULL, &ak_uart_ops, &s->uart,
                          "ak3223.uart", 0x100);
    memory_region_add_subregion(sysmem, AK_UART_BASE, &s->uart.iomem);

    /* ---- LCD ---- */
    memory_region_init_io(&s->lcd.iomem, NULL, &ak_lcd_ops, &s->lcd,
                          "ak3223.lcd", 0x1000);
    memory_region_add_subregion(sysmem, AK_LCD_BASE, &s->lcd.iomem);
    s->lcd.busy = 0;
    s->lcd.done = timer_new_ns(QEMU_CLOCK_VIRTUAL, ak_lcd_done_cb, &s->lcd);
    ak_lcd_reg_p = &s->lcd.reg;      /* 供截图/FBDUMP 按 LCD+0x18 定位帧缓冲 */

    /* ---- NAND ---- */
    memory_region_init_io(&s->kb, NULL, &ak_kb_ops, s, "ak3223.kb", 0x1000);
    memory_region_add_subregion(sysmem, AK_KB_BASE, &s->kb);
    ak_nand_inst = &s->nand;
    memory_region_init_io(&s->nand.iomem, NULL, &ak_nand_ops, &s->nand,
                          "ak3223.nand", 0x1000);
    memory_region_add_subregion(sysmem, AK_NAND_BASE, &s->nand.iomem);

    /* ---- GPIO ---- */
    memory_region_init_io(&s->gpio_iomem, NULL, &ak_gpio_ops, &s->gpio,
                          "ak3223.gpio", 0x1000);
    memory_region_add_subregion(sysmem, AK_GPIO_BASE, &s->gpio_iomem);

    /* ---- SD/MMC 控制器 0x20063000（续三十：先做最简"可回读寄存器堆"）----
     * 依据 0x30145778（SD 初始化主体）：
     *   r7 = 0x20063000；strb 0 → 0x3034461C（卡类型全局）；
     *   str 0x40 → [r7+0x5C]；mov r0,#3; str 3 → [r7]；再读回比较，不等就直接返回（自检）
     *   → 驱动依赖"写进去能读回来"。模型里这块原来是 unimp（读 0），因此每次都自检失败、
     *     调用者无限重试，表现为 PC 长期停在 0x301454B8 的 1000 万次超时轮询。
     * 这里先给一块真能回读的 RAM 寄存器堆（设备行为后续再按实测补）。
     * HJX_SD=0 可关闭。 */
    {
        const char *sdv = ak_env("HJX_SD");
        if (!sdv || *sdv != '0') {
            memory_region_init_io(&ak_sd.iomem, NULL, &ak_sd_ops, &ak_sd,
                                  "ak3223.sd", 0x1000);
            memory_region_add_subregion_overlap(sysmem, AK_SD_BASE, &ak_sd.iomem, 1);
        }
    }

    /* ---- 调试：DSP 内存时间序列（HJX_DSPSEQ / HJX_DSPSEQ_MS / HJX_DSPSEQ_N） ---- */
    {
        const char *sq = ak_env("HJX_DSPSEQ");
        const char *sm = ak_env("HJX_DSPSEQ_MS");
        const char *sn = ak_env("HJX_DSPSEQ_N");
        if (sq && *sq) {
            pstrcpy(ak_dspseq_prefix, sizeof(ak_dspseq_prefix), sq);
            ak_dspseq_ms = sm && *sm ? atoi(sm) : 500;
            if (ak_dspseq_ms < 20) ak_dspseq_ms = 20;
            ak_dspseq_n = sn && *sn ? atoi(sn) : 40;
            if (ak_dspseq_n < 0) ak_dspseq_n = 0;
            ak_dspseq_next = -1;
            ak_dspseq_i = 0;
            fprintf(stderr, "[dspseq] 每 %d ms 转储一次，共 %d 帧 → %s-NNN.bin\n",
                    ak_dspseq_ms, ak_dspseq_n, ak_dspseq_prefix);
        }
    }

    /* ---- 音频接口 0x20040000（续一百〇八）---- */
    {
        const char *av = ak_env("HJX_AUDIO");
        if (!av || *av != '0') {
            memory_region_init_io(&ak_audio.iomem, NULL, &ak_audio_ops, &ak_audio,
                                  "ak3223.audio", 0x1000);
            memory_region_add_subregion_overlap(sysmem, AK_AUDIO_BASE, &ak_audio.iomem, 1);
            ak_audio.done = timer_new_ns(QEMU_CLOCK_VIRTUAL, ak_audio_cb, &ak_audio);
        }
    }

    /* ---- RTC ---- */
    memory_region_init_io(&s->rtc_iomem, NULL, &ak_rtc_ops, NULL,
                          "ak3223.rtc", 0x1000);
    memory_region_add_subregion(sysmem, AK_RTC_BASE, &s->rtc_iomem);

    /* ---- 0x70000000 区块：固件在 0x30069A68 用 mov r4,#0x70000000 后 strb 到该地址，
     *      说明 SoC 在这里还有一个外设窗口（我们原先没映射 → USR 里一次写异常）。 ---- */
    {
        static AkRegFile blk7;
        static MemoryRegion iomem7;
        memory_region_init_io(&iomem7, NULL, &ak_blk7_ops, &blk7, "ak3223.blk7", 0x10000);
        memory_region_add_subregion(sysmem, 0x70000000ULL, &iomem7);
    }

    /* ---- 固件 ---- */
    if (!machine->kernel_filename) {
        error_report("需要 -kernel 指定系统固件（*.dec.bin）");
        exit(1);
    }
    /* 直接拷进 RAM：load_image_targphys 走 ROM blob，字节要到复位时才落盘，
       会让「装载后立刻检查/修改镜像」的调试开关看到全零。 */
    image_size = load_image_size(machine->kernel_filename,
                                 memory_region_get_ram_ptr(&s->sys_ram),
                                 AK_SYS_RAM_SIZE);
    if (image_size < 0) {
        error_report("装入固件失败: %s", machine->kernel_filename);
        exit(1);
    }
    /* ---- 试验：0x60000000「flash/XIP 窗口」----
     * 依据：任务恢复帧里出现 lr=0x6000001f（= 0x60000000+0x1c+Thumb 位），跳到该段即 PAbort；
     * RAM 表里也有 0x60005EA8 / 0x60005F00 这类指针。
     * HJX_XIP=1   : 文件偏移 0 对应 0x60000000（整包，含 0x24 头）
     * HJX_XIP=2   : 文件偏移 0x24（负载首字节）对应 0x60000000
     * HJX_XIP=3   : 把 0x30000000 的 RAM 内容整块镜像过来（缓存别名假设）
     * 这是可逆实验，只为判定 0x6000001f 落点是否可执行。 */
    {
        const char *xp = ak_env("HJX_XIP");
        if (xp && *xp && *xp != '0') {
            static MemoryRegion xip_mr;
            memory_region_init_ram(&xip_mr, NULL, "ak3223.xip", 16 * MiB, &error_fatal);
            memory_region_add_subregion(sysmem, 0x60000000ULL, &xip_mr);
            uint8_t *dstp = memory_region_get_ram_ptr(&xip_mr);
            if (*xp == '3') {
                memcpy(dstp, memory_region_get_ram_ptr(&s->sys_ram), (size_t)image_size);
                fprintf(stderr, "[ak3223] XIP: 已镜像 0x30000000 内容到 0x60000000\n");
            } else {
                FILE *f = fopen(machine->kernel_filename, "rb");
                size_t off = (*xp == '2') ? 0x24 : 0;
                if (f) {
                    size_t n = fread(dstp, 1, 16 * MiB, f);
                    if (off) {
                        memmove(dstp, dstp + off, n > off ? n - off : 0);
                    }
                    fclose(f);
                }
                fprintf(stderr, "[ak3223] XIP: 已按 偏移%#zx 铺 0x60000000\n", off);
            }
        }
    }

    /* 试验：模拟 NAND 引导装载器把系统镜像同时铺到 0x00800000 应用窗口 */
    {
        const char *mirror = ak_env("HJX_MIRROR");
        if (mirror && *mirror == '1') {
            uint8_t *src = memory_region_get_ram_ptr(&s->sys_ram);
            uint8_t *dst = memory_region_get_ram_ptr(&s->low_ram);
            memcpy(dst + 0x800000, src, (size_t)image_size);
            fprintf(stderr, "[ak3223] 已把 %d 字节镜像铺到 0x00800000\n", image_size);
        }
    }
    /* 试验：模拟载入器把镜像 0x24 起的 8 条异常向量铺到 0x0 */
    if (ak_env("HJX_VECTORS")) {
        uint8_t *src = memory_region_get_ram_ptr(&s->sys_ram);
        uint8_t *dst = memory_region_get_ram_ptr(&s->low_ram);
        memcpy(dst, src + 0x24, 0x20);
        fprintf(stderr, "[ak3223] 已把异常向量铺到 0x0\n");
    }
    /* 载入器语义：镜像带 36 字节头（"OZUP"魔数 + 装载地址0x30000000 + 头长0x24 + 校验和），
       真正的负载从文件 0x24 起，应落到 0x30000000。HIJX_HDRSTRIP=1 时按此装载。*/
    {
        const char *hs = ak_env("HJX_HDRSTRIP");
        if (ak_hdr() && image_size > 0x24) {
            uint8_t *p = memory_region_get_ram_ptr(&s->sys_ram);
            memmove(p, p + 0x24, (size_t)image_size - 0x24);
            memset(p + image_size - 0x24, 0, 0x24);
            fprintf(stderr, "[ak3223] 已剥离 0x24 头部：负载落在 0x30000000，向量表在 0x30000000\n");
        }
    }
    /* 可选：把空桩调试打印 0x3015ACA0 改写成 `b 0x30158598`（真 UART 打印）。
     * 空桩 = mov r0,#0 / mov pc,lr，本固件的所有 "
SD Init" 一类阶段名都走它、因而不落地。
     * 打开 HJX_PRINTUART=1 后串口能看到完整阶段日志；默认关闭（不改固件行为）。
     * 分支编码：b 0x30158598 @ 0x3015ACA0 → imm24 = -(0x30158598-(0x3015AC A0+8))/4 = -0x9C4 */
    if (ak_env("HJX_PRINTUART") && atoi(ak_env("HJX_PRINTUART")) == 1) {
        uint8_t *p = memory_region_get_ram_ptr(&s->sys_ram);
        uint32_t off = 0x3015ACA0u - 0x30000000u;
        if (off + 4 <= (uint32_t)image_size) {
            uint32_t insn = 0xEAFFF63Cu;
            p[off] = insn & 0xff; p[off+1] = (insn >> 8) & 0xff;
            p[off+2] = (insn >> 16) & 0xff; p[off+3] = (insn >> 24) & 0xff;
            fprintf(stderr, "[ak3223] 调试打印转发：0x3015ACA0 → b 0x30158598（UART）\n");
        }
    }
    s->entry = AK_IMAGE_ENTRY;
    if (ak_hdr()) s->entry = 0x30000000ULL;

    /* 中断线 + 节拍定时器 */
    ak_intc.irq = qdev_get_gpio_in(DEVICE(s->cpu), ARM_CPU_IRQ);
    ak_intc.tick = timer_new_ns(QEMU_CLOCK_VIRTUAL, ak_tick_cb, s);
    ak_harness_timer = timer_new_ns(QEMU_CLOCK_VIRTUAL, ak_harness_cb, s);
    timer_mod(ak_harness_timer, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + (int64_t)10 * SCALE_MS);
    ak_pcsamp = timer_new_ns(QEMU_CLOCK_VIRTUAL, ak_pcsamp_cb, s);
    { const char *ps = ak_env("HJX_PCSAMPLE"); if (ps && *ps) { ak_pcsamp_ms = atoi(ps);
        timer_mod(ak_pcsamp, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + (int64_t)ak_pcsamp_ms * SCALE_MS); } }
    /* 内存写观察：HJX_MEMWATCH="addr:len:path[:us]" */
    ak_memwt = timer_new_ns(QEMU_CLOCK_VIRTUAL, ak_memwt_cb, s);
    { const char *mw = ak_env("HJX_MEMWATCH");
      if (mw && *mw) {
        char buf[512]; char *c1, *c2, *c3;
        snprintf(buf, sizeof(buf), "%s", mw);
        c1 = strchr(buf, ':'); c2 = c1 ? strchr(c1 + 1, ':') : NULL;
        if (c1 && c2) {
            c3 = strchr(c2 + 1, ':');
            *c1 = 0; *c2 = 0;
            if (c3) { *c3 = 0; ak_memwt_us = atoi(c3 + 1); }
            ak_memwt_a = strtoull(buf, NULL, 0);
            ak_memwt_len = atoi(c1 + 1);
            if (ak_memwt_len > 0x10000) ak_memwt_len = 0x10000;
            snprintf(ak_memwt_path, sizeof(ak_memwt_path), "%s", c2 + 1);
            if (ak_memwt_us <= 0) ak_memwt_us = 200;
            ak_memwt_prev = g_malloc0(ak_memwt_len);
            ak_memwt_cur = g_malloc0(ak_memwt_len);
            cpu_physical_memory_read(ak_memwt_a, ak_memwt_prev, ak_memwt_len);
            fprintf(stderr, "[memwt] watch %08x len=%d us=%d -> %s\n",
                    (unsigned)ak_memwt_a, ak_memwt_len, ak_memwt_us, ak_memwt_path);
            timer_mod(ak_memwt, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + (int64_t)ak_memwt_us * 1000);
        } else {
            fprintf(stderr, "[memwt] 参数格式错，应为 addr:len:path[:us]\n");
        }
      } }
    ak_intc.ms = 0;   /* 同上：默认关，HJX_TICK_MS 打开 */
    ak_intc.bit = 9;
    ak_intc.bit2 = -1;
    ak_intc.phase_us = 3700;
    {
        const char *b = ak_env("HJX_TICK_BIT");
        const char *m = ak_env("HJX_TICK_MS");
        if (b && *b) ak_intc.bit = atoi(b);
        { const char *b2e = ak_env("HJX_TICK_BIT2"); if (b2e && *b2e) ak_intc.bit2 = atoi(b2e); }
        if (m && *m) ak_intc.ms = atoi(m);
        const char *ph = ak_env("HJX_TICK_PHASE_US");
        if (ph && *ph) ak_intc.phase_us = atoi(ph);
    }

    qemu_register_reset(ak3223_v100_reset, s);

    if (image_size < 0x10000) {
        error_report("镜像只有 %d 字节，看起来不像系统固件", image_size);
    }
}

static void ak3223_v100_machine_class_init(ObjectClass *oc, const void *data)
{
    MachineClass *mc = MACHINE_CLASS(oc);

    mc->desc = "Haojixing V100 (Anyka AK3223, ARM926EJ-S)";
    mc->init = ak3223_v100_init;
    mc->max_cpus = 1;
    mc->default_cpu_type = ARM_CPU_TYPE_NAME("arm926");
    mc->default_ram_size = AK_SYS_RAM_SIZE;
}

static const TypeInfo ak3223_v100_machine_types[] = {
    {
        .name = TYPE_AK3223_V100_MACHINE,
        .parent = TYPE_MACHINE,
        .instance_size = sizeof(Ak3223V100State),
        .class_init = ak3223_v100_machine_class_init,
        .interfaces = arm_machine_interfaces,
    },
};

DEFINE_TYPES(ak3223_v100_machine_types)
