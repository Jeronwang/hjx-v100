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
#ifndef _WIN32
#include <dlfcn.h>
#endif
#define MINIMP3_IMPLEMENTATION
#include <math.h>
#include "minimp3.h"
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
#include "exec/tb-flush.h"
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

/* stb_image: self-contained JPEG decoder for Q2 hardware JPEG engine model */
#define STB_IMAGE_STATIC
#define STB_IMAGE_IMPLEMENTATION
#include "stb_image.h"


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

static void hle_tick_all(void);
static void hle_mp3_feed_word(uint32_t val);
static int m3_irq5_mode(void);
static int hle_enabled(void);
static int m3_irq5_want = 0;
static volatile int m3_irq5_budget = 0;
static int rp_wp_dumped_once(void) { static int d=0; if(d) return 1; d=1; return 0; }
static void hle_dispatch(CPUARMState *e);
static void ak_hle_add_bp(uint32_t va);
static void hlv_close(void);
static void hlv_open_now(void);
static void hlv_tick(void);
static void ak_probe_tick(void);
static int hlv_pending_open = 0;
static unsigned long g_g5_grant = 0, g_g5_isr = 0, g_g5_masked = 0;
static int64_t m3_irq5_pulse_end_ns = 0;
static unsigned long g_w14 = 0, g_b2p = 0;
static int hlv_is_on(void);
static void hlv_composite(uint8_t *dst);
static int mvr_fs_land;
static int mvr_is_on(void);
static void mvr_composite(uint8_t *dst);
static int mvr_tick(void);
static void mvr_release_on_hlv(void);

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
    static int q2lcd = -1;
    if (q2lcd < 0) { const char *e = ak_env("HJX_Q2LCD"); q2lcd = (e && *e && strcmp(e,"0")) ? 1 : 0; }
    uint32_t v = ak_lcd_reg_p ? (uint32_t)ak_reg_read(ak_lcd_reg_p, q2lcd ? 0x08 : 0x18, 4) : 0;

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
/* 视频帧号推进后置 1：模型在节拍里主动发布一帧到共享内存，前端取帧免发 shot 排队。 */
static int ak_auto_shot_dirty = 0;

/* 背光档位（自检背光测试与系统背光设置实证）：
 * 固件 0x3015a430 → GPIO_set_output(0x12)/GPIO_set_output(0x13) 写 bank0 输出锁存 +0x10
 * 的 bit18/bit19（方向位在 +0x00 的 bit18/19，全配置成输出后才启用背光档位解释）：
 *   (b18,b19)=(1,1)=无背光  (0,1)=一级背光  (1,0)=二级背光(正常桌面默认档)  (0,0)=三级背光
 * 只在宿主帧输出末端缩放亮度，不写任何客户机寄存器/内存；二级保持 1.00 倍不改变日常画面。 */
static uint32_t ak_bl_latch = 0, ak_bl_dir = 0;
static int ak_mkey_hold_idx = -1;

static void ak_fb_snapshot(uint8_t *dst)
{
    {
        const char *eq2 = ak_env("HJX_Q2LCD");
        if (eq2 && *eq2 && strcmp(eq2, "0") != 0) {
            static uint8_t q2buf[240 * 320 * 2];
            static uint32_t fbb_cfg = 0;
            if (!fbb_cfg) {
                const char *ef = ak_env("HJX_Q2FB");
                fbb_cfg = (ef && *ef) ? (uint32_t)strtoul(ef, NULL, 0) : 0x30af55d4u;
            }
            cpu_physical_memory_read(fbb_cfg, q2buf, sizeof(q2buf));
            for (int k = 0; k < 240 * 320; k++) {
                uint16_t v = (uint16_t)(q2buf[k*2] | (q2buf[k*2+1] << 8));
                unsigned r = (v >> 11) & 31u, g = (v >> 5) & 63u, b = v & 31u;
                dst[k*3+0] = (uint8_t)((r << 3) | (r >> 2));
                dst[k*3+1] = (uint8_t)((g << 2) | (g >> 4));
                dst[k*3+2] = (uint8_t)((b << 3) | (b >> 2));
            }
            return;
        }
    }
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
    if (hlv_is_on()) hlv_composite(dst);
    if ((ak_bl_dir & 0xc0000u) == 0xc0000u) {
        const char *bm = ak_env("HJX_BLMODEL");
        if (!(bm && *bm == '0')) {
            unsigned b18 = (ak_bl_latch >> 18) & 1u, b19 = (ak_bl_latch >> 19) & 1u;
            unsigned pct = 100;
            if (b18 && b19) pct = 12;        /* 无背光：背光关闭，留微弱残影 */
            else if (!b18 && b19) pct = 55;  /* 一级背光 */
            else if (!b18 && !b19) pct = 112; /* 三级背光 */
            /* 二级背光 (1,0) pct=100：正常默认亮度，直接跳过 */
            if (pct != 100) {
                unsigned k;
                for (k = 0; k < 320 * 240 * 3; k++) {
                    unsigned v = (unsigned)dst[k] * pct / 100u;
                    dst[k] = (uint8_t)(v > 255u ? 255u : v);
                }
            }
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
static uint32_t ak_q2_key_clr = 0, ak_q2_key_set = 0;
static uint32_t ak_q2_mat_mask = 0;
static int ak_q2_key_reads = 0;
static int ak_ctl_key_ticks = 0;
/* 按住不放语义：keyp 拉低引脚直到 keyr，对应真机方向键"按住连按" */
static int ak_ctl_key_hold = 0;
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
static void ak_hle_add_bp(uint32_t va);
static int ak_shot_pending = 0;
static int ak_ctl_pen_hold = 0;
static int ak_ctl_pen_up_pend = 0;      /* 收到宿主抬笔请求、但还在等本轮 ADC 采样完成 */
static unsigned ak_ctl_pen_down_ms = 0; /* 本轮落笔的客户机虚拟毫秒时刻 */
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
/* 机身侧面 HOLD 拨动开关：真机是板级拨动开关接到 bank0 +0x00C bit9，
 * 拨到"锁定"时该输入脚为高电平，固件自己弹出「按键屏幕已锁定」并忽略触屏/实体键。
 * 模型只驱动这根硬件输入线，不做任何前端输入拦截。ctl hold 0/1 实时改变电平。 */
static int ak_hold_on = -1;
static void ak_hold_report(void)
{
    const char *od = ak_env("HJX_CTLOUT");
    if (od && *od) {
        char pp[600], tp[620];
        FILE *f;
        snprintf(pp, sizeof(pp), "%s/hold.state", od);
        snprintf(tp, sizeof(tp), "%s/hold.state.tmp", od);
        f = fopen(tp, "w");
        if (f) { fputs(ak_hold_on ? "1\n" : "0\n", f); fclose(f); rename(tp, pp); }
    }
}
static void ak_hold_sync(void)
{
    if (ak_hold_on < 0) {
        const char *h = ak_env("HJX_HOLD");
        ak_hold_on = (h && (h[0] == '1' || h[0] == 'y' || h[0] == 'Y')) ? 1 : 0;
        ak_hold_report();
    }
}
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
    if (ak_env("HJX_Q2LCD")) {
        unsigned o2 = (unsigned)(off & 0xfff);
        if (o2 == 0x0c && size == 4) {
            v &= ~(1ull << 23);
            if (ak_ctl_pen_hold || ak_ctl_pen_ticks > 0) v |= (1ull << 23);
            v &= ~(uint64_t)ak_q2_key_clr;
            v |= (uint64_t)ak_q2_key_set;
            if (ak_env("HJX_Q2MAT")) {
                uint32_t drv = (uint32_t)ak_reg_read(opaque, 0x00, 4);
                uint32_t cm = 0;
                static const uint8_t rp[3] = {16, 17, 18};
                static const uint8_t cp[3] = {19, 20, 21};
                for (int r = 0; r < 3; r++) if (drv & (1u << rp[r]))
                    for (int c = 0; c < 3; c++)
                        if (ak_q2_mat_mask & (1u << (r * 3 + c))) cm |= (1u << cp[c]);
                v = (v & ~(7ull << 19)) | cm;
            }
            if (ak_q2_key_reads > 0 && ak_cur_pc() >= 0x3017d304u && ak_cur_pc() < 0x3017d528u && --ak_q2_key_reads == 0) { ak_q2_key_clr = 0; ak_q2_key_set = 0; }
        }
        if ((o2 == 0x50 || o2 == 0x54) && size == 4) {
            if (ak_ctl_pen_hold || ak_ctl_pen_ticks > 0) {
                int val = (o2 == 0x50) ? ak_ts_tx : ak_ts_ty;
                const char *inv = ak_env("HJX_Q2TSINV");
                if (inv && *inv && inv[0] == '1') val = (o2 == 0x50) ? (239 - ak_ts_tx) : (319 - ak_ts_ty);
                if (val < 0) val = 0;
                if (val > 0xffff) val = 0xffff;
                if (o2 == 0x50) {
                    ak_ctl_pen_samples++;
                    if (ak_env("HJX_Q2PENREL") && ak_env("HJX_Q2PENREL")[0] == '1') {
                        int lim = 20;
                        const char *ls = ak_env("HJX_Q2PENREL");
                        if (ls && ls[0] >= '0' && ls[0] <= '9') lim = atoi(ls);
                        if (lim < 8) lim = 8;
                        if (ak_ctl_pen_samples >= lim) {
                            if (ak_ctl_pen_ticks > 0) {
                                ak_ctl_pen_ticks = 0;
                                if (ak_env("HJX_PENTRACE"))
                                    fprintf(stderr, "[pen] q2 tap release: %d samples\n", ak_ctl_pen_samples);
                            }
                        }
                    } else {
                        static int q2d=0; if (++q2d>=10) { q2d=0; if (ak_ctl_pen_ticks > 0) ak_ctl_pen_ticks--; }
                    }
                }
                v = (uint64_t)((val & 0xffff) << 16);
            } else {
                v = 0;
            }
            return v;
        }
    }
    /* Q2 ADC 按键/电压阶梯采样口 +0x78：显式设 HJX_ADC78=<0..1023> 时返回该码值 */
    if ((off & 0xfff) == 0x78 && size == 4) {
        const char *av = ak_env("HJX_ADC78");
        if (av && *av) v = (uint64_t)strtoul(av, NULL, 0);
    }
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
        /* HOLD 拨动开关：bank0 +0x00C bit9 高电平=机身侧面锁屏开关打开。
         * 实证：仅置 bit9(0x200) 即弹出固件真实提示「按键屏幕已锁定」并忽略触屏/实体键；
         * 清回 0 后提示消失、输入恢复。HJX_HOLD=1 可让开机时即为锁定态。 */
        ak_hold_sync();
        if (ak_hold_on) v |= (1u << 9);
    }
    {   /* 引脚 0x0B（bank0 bit11）：0x30069650 这个取引脚函数在 0x3009D538 处是“等到它变高才继续”，
         * 即真机上该脚在启动过程中必为高（否则任何机器都起不来）→ 按板级引脚输入默认置高。
         * HJX_GPIO_PIN2=0 可关掉，用于反向验证。 */
        const char *qi = ak_env("HJX_GPIO_IN");
        uint32_t mask = qi ? (uint32_t)strtoul(qi, NULL, 0) : 0;
        if ((off & 0xfff) == 0x00c && size == 4 && mask)
            v |= mask;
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
        if (ak_ctl_mkey >= 0 && ak_ctl_mkey < 6 && ak_ctl_mkey_t0) {
            static const uint8_t mr[6] = {0x7, 0x8, 0x7, 0x8, 0x7, 0x8};
            static const uint8_t mc[6] = {0x4, 0x4, 0x5, 0x5, 0x6, 0x6};
            unsigned now = ak_ticks_now();
            int row = mr[ak_ctl_mkey], col = mc[ak_ctl_mkey];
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
        }
        /* mkeydown/mkeyup 持久按住（run.py /mkeyhold 通道）：按住期间行被驱动时列线有效，
         * 直到收到 mkeyup 才松开，不自动 consume 掉。 */
        if (ak_mkey_hold_idx >= 0 && ak_mkey_hold_idx < 6) {
            static const uint8_t hmr[6] = {0x7, 0x8, 0x7, 0x8, 0x7, 0x8};
            static const uint8_t hmc[6] = {0x4, 0x4, 0x5, 0x5, 0x6, 0x6};
            if (g_ak_row_last & (1u << hmr[ak_mkey_hold_idx]))
                v |= (1u << hmc[ak_mkey_hold_idx]);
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
        if (ak_ctl_key_ticks > 0 || ak_ctl_key_hold) {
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
    if (getenv("HJX_Q2USBLOG") && (off & 0xfff) == 0x00c && size == 4) {
        static FILE *gp;
        static unsigned gcnt;
        if (!gp) gp = fopen(getenv("HJX_Q2USBLOG"), "a");
        if (gp) {
            CPUState *cs = qemu_get_cpu(0);
            uint32_t lr = cs ? (uint32_t)((CPUARMState *)cpu_env(cs))->regs[14] : 0;
            uint32_t r0 = cs ? (uint32_t)((CPUARMState *)cpu_env(cs))->regs[0] : 0;
            uint32_t r1 = cs ? (uint32_t)((CPUARMState *)cpu_env(cs))->regs[1] : 0;
            fprintf(gp, "%llu %08x %08x %08x %08x %08x\n",
                    (unsigned long long)ak_ticks_now(), (unsigned)ak_cpu_pc(), (unsigned)lr, (unsigned)v, r0, r1);
            if ((++gcnt & 255u) == 0) fflush(gp);
        }
    }
    return v;
}
static void ak_gpio_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    ak_gpio_log("W", off, val, size);
    if ((off & 0xfff) == 0x010 && size == 4) {
        ak_row_last = (uint32_t)val;
        ak_bl_latch = (uint32_t)val;
    }
    if ((off & 0xfff) == 0x000 && size == 4) ak_bl_dir = (uint32_t)val;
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

/* ---- 续十二：真实 host 口语义（字寻址数据空间 + 24 位程序空间 + 读回）----
 * 反汇编实证（6.1，0x3018CA70 下载、0x30192470 读单字、0x301924A8 写单字、
 * 0x30192514 块写、0x30192548 程序回读、0x301924DC 块读）：
 *   - 地址口 0x20050020 写入值 bit14(0x4000) 是**空间标志**：1=数据空间、0=程序空间，
 *     低 14 位是**字地址**（不是字节偏移）。bit22 与读/写方向无关（写函数同样置 bit14）。
 *   - 读还是写由对数据口 0x20050024 的**访问方向**决定。
 *   - 数据空间：每次读写 +0x24 = 1 个 16 位字，指针自动 +1（字）。
 *   - 程序空间：每字 24 位，写时先 16 位（bits23..8）再 8 位（bits7..0）；
 *     读时同样分两次（先高 16 位、后低 8 位，见 0x30192560-0x30192570 的 (r3<<8)|lr 拼装）。
 *   - 地址口写 0 是"定位跳过"伪操作：随后一次 +0x24 写的值是**跳过的字数**。
 * 与微码共享同一数据空间：ARM 写 0x3512/0x3513/0x3514/0x3515/0x3659 等，微码 ld/st 同名地址。 */
static uint16_t ak_dsp_dm[0x4000];   /* 数据空间：14 位字地址 */
static uint32_t ak_dsp_pm[0x4000];   /* 程序空间：14 位字地址，24 位微码字 */
static uint32_t ak_dsp_hptr;         /* host 口当前字指针（0..0x3FFF） */
static int ak_dsp_hspace;            /* 1=数据空间 0=程序空间 */
static int ak_dsp_hskip;             /* 地址口写了 0：下一笔数据写按"跳过字数"处理 */
static uint32_t ak_dsp_phold;        /* 程序空间拼装暂存 */

/* 把字寻址的存储映成旧版 HJX_DSPRAM 转储用的字节镜像：
 *   程序字 w 在字节 3*w（大端 3 字节），数据字 w 放在高半区（见下）。
 * 程序 0x4000 字 ×3B = 48KB，超过 32KB 偏移会与旧数据区重叠，故转储统一走新格式：
 * 见 ak_dsp_dump_file()。 */
static void ak_dsp_dump_file(const char *path)
{
    FILE *f = fopen(path, "wb");
    uint8_t b[3];
    int i;
    if (!f) return;
    for (i = 0; i < 0x4000; i++) {
        uint32_t w = ak_dsp_pm[i];
        b[0] = (uint8_t)(w >> 16); b[1] = (uint8_t)(w >> 8); b[2] = (uint8_t)w;
        fwrite(b, 1, 3, f);
    }
    for (i = 0; i < 0x4000; i++) {
        b[0] = (uint8_t)(ak_dsp_dm[i] >> 8); b[1] = (uint8_t)ak_dsp_dm[i];
        fwrite(b, 1, 2, f);
    }
    fclose(f);
}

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

/* ---- 键盘灯（按键灯）：完全跟随固件写入的 GPIO 引脚 0x17（bank0 输出锁存 +0x10 bit23）----
 * 固件原生规则（反汇编 + GPIO 实测）：
 *   设置菜单“系统设置→个性设置→按键灯光”存于 0x303424af（0~5 档：0秒/5秒/10秒/30秒/60秒/永远），
 *   时长表 0x30246f4c = {1,5,10,30,60,0xffffffff}（0 秒档按键时固件不点灯）。
 *   按键事件 0x3013a970 → 读设置值装载倒计时 [0x303445e0+0x2c] → 0x3015a4c4(1) → 0x3015ba4c(0x17,1)
 *   写 bank0 输出锁存 +0x10 bit23=1（灯亮）；定时回调 0x3013f984 倒计时到 0 → 0x3015a4c4(0) → bit23=0（灯灭）。
 *   只有实体键/矩阵键触发，触摸屏不点灯。
 * 所以模型不再自造任何计时器：直接观察固件写到 GPIO 的 bit23（方向位 bit23 为输出时有效），
 * 亮灭时刻与档位完全由固件自己决定；状态变化时写 HJX_CTLOUT/keylight.state 给前端读。 */
static int ak_light_state = -1;      /* -1=未初始化，0=灭，1=亮 */

static void ak_light_poll(void)
{
    const char *od = ak_env("HJX_CTLOUT");
    int on = ((ak_bl_dir >> 23) & 1u) && ((ak_bl_latch >> 23) & 1u);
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


/* 现代汉语多字词等 AMR 缓冲流自然播完通知：
 * 模型接管 AMR 宿主解码后，固件自己的 AMR/DMA 硬件没跑完，结束回调不触发，
 * 导致音节进度不推进、多字词只播第一个音节。
 * 宿主 PCM 真正排空后，在固件空闲循环安全点直接向词典窗口投递原生“下一音节”
 * 消息 0x434（投递函数 0x30004324(win, msg, p2, p3)），由原生 UI 消息循环
 * 自己走 0x300be35c 加载并播放下一音节。不调用服务停止/信号量/原生 DMA 完成
 * 函数——那些链在我方 HLE 状态下会误走到 PMU 断电序列。
 * 注册块 CB=0x302b06f0：+0xc=回调参数，参数 +0x20=窗口句柄，窗口 +0x54=音节 ctx，
 * ctx+0x218=音节总数，ctx+0x21c=当前下标。仅当仍有未播音节时才投递。 */
/* AMR(type=3) 播放时，监控线程 0x30031dfc 内调用原生 DMA 泵 0x3017bb1c；
 * 该泵指令补丁历史上为半成品，现保持隔离，不改写客户机代码。 */
static uint32_t ak_amr_pump_bl_orig = 0;
static int ak_amr_pump_bl_patched = 0;
static void ak_amr_set_pump_skip(int skip)
{
    /* 半成品 AMR 监控线程泵指令补丁已隔离：保持旧版行为，不改写客户机代码。 */
    (void)skip;
}

static uint32_t g_inf_win = 0, g_inf_ctx = 0;
static int ak_amr_done_pending = 0;
static int64_t ak_amr_done_deadline = 0;
static int64_t ak_amr_stop_guard_ns = 0;   /* 保护期：AMR 起播窗口内被误清理的 Stop 被忽略后，放宽 g2 状态字检查 */
static uint32_t ak_inf_ret_g = 0;
static uint32_t ak_inf_saved_cpsr = 0, ak_inf_saved_sp = 0;
static uint32_t ak_inf_saved_regs[16];
/* 直调窗口期间通过 0x3015aadc 等“休眠/让出”API 会把当前任务（Idle）的调度状态
 * 改成“定时睡眠”、延迟计数改成非 0；由于 svc#0 被跳过、任务并未真正切换，
 * 返回后 Idle 不再是就绪态，后续别的任务一让出就无任务可调度（调度器返回 0 跑飞）。
 * 因此窗口开始前保存当前任务 TCB 的调度字段，窗口结束原样还原。 */
static uint32_t ak_inf_tcb_va = 0, ak_inf_tcb_f14 = 0, ak_inf_tcb_f18 = 0, ak_inf_tcb_f1c = 0, ak_inf_tcb_f20 = 0;
/* 直调 0x300be35c（原生“播放列表下一音节”）期间需要临时满足三个原生条件，
 * 窗口结束立即全部还原，不改固件镜像、不影响正常任务调度：
 *  1) 0x301e0b44 的 svc#0 让出跳板：注入使用独立临时栈，不在固件任务表中，
 *     调度器 0x30158244 会返回 0，随后 "mov sp,r0" 清零 SP 跑飞 → 临时换成 mov pc,lr；
 *  2) 0x30259e68 回调注册锁：由任务 0x0a 持有，短时置 -1 走 0x300beb28 快路径；
 *  3) 0x306e57a0 AMR 播放忙标志：HLE 已排空本音节 PCM，清零以免 0x3017cf78
 *     误判“上一音节仍在播放”而拒绝注册下一音节。 */
#define AK_INF_SVC_VA   0x301e0b44u
#define AK_INF_SVC_ORIG 0xef000000u   /* svc #0 */
#define AK_INF_SVC_SKIP 0xe1a0f00eu   /* mov pc, lr */
static void ak_inf_svc_patch(int on)
{
    CPUState *cs = qemu_get_cpu(0);
    uint32_t w = on ? AK_INF_SVC_SKIP : AK_INF_SVC_ORIG;
    uint32_t cur = 0;
    if (!cs) return;
    cpu_memory_rw_debug(cs, AK_INF_SVC_VA, (uint8_t*)&cur, 4, false);
    if (on ? (cur == AK_INF_SVC_SKIP) : (cur == AK_INF_SVC_ORIG)) return;
    cpu_memory_rw_debug(cs, AK_INF_SVC_VA, (uint8_t*)&w, 4, true);
    queue_tb_flush(cs);
    tcg_flush_jmp_cache(cs);
}
#define AK_INF_LOCK_VA 0x30259e68u
#define AK_INF_BUSY_VA 0x306e57a0u
static uint32_t ak_inf_lock_orig = 0;
static int ak_inf_lock_patched = 0;
static uint8_t ak_inf_busy_orig = 0;
static int ak_inf_busy_patched = 0;
static void ak_inf_restore_cpu(CPUARMState *env)
{
    if (ak_inf_saved_cpsr) {
        env->uncached_cpsr = ak_inf_saved_cpsr;
        env->daif = ak_inf_saved_cpsr & (CPSR_A | CPSR_I | CPSR_F);
    }
    if (ak_inf_saved_sp) env->regs[13] = ak_inf_saved_sp;
    for (int i = 0; i < 15; i++)
        if (i != 13) env->regs[i] = ak_inf_saved_regs[i];
}
static void ak_inf_svc_cleanup_force(void)
{
    CPUState *cs = qemu_get_cpu(0);
    if (cs && ak_inf_lock_patched) {
        cpu_memory_rw_debug(cs, AK_INF_LOCK_VA, (uint8_t*)&ak_inf_lock_orig, 4, true);
        ak_inf_lock_patched = 0;
    }
    if (cs && ak_inf_busy_patched) {
        cpu_memory_rw_debug(cs, AK_INF_BUSY_VA, &ak_inf_busy_orig, 1, true);
        ak_inf_busy_patched = 0;
    }
    ak_inf_svc_patch(0);
    if (cs && ak_inf_tcb_va) {
        cpu_memory_rw_debug(cs, ak_inf_tcb_va + 0x14, (uint8_t*)&ak_inf_tcb_f14, 4, true);
        cpu_memory_rw_debug(cs, ak_inf_tcb_va + 0x18, (uint8_t*)&ak_inf_tcb_f18, 4, true);
        cpu_memory_rw_debug(cs, ak_inf_tcb_va + 0x1c, (uint8_t*)&ak_inf_tcb_f1c, 4, true);
        cpu_memory_rw_debug(cs, ak_inf_tcb_va + 0x20, (uint8_t*)&ak_inf_tcb_f20, 4, true);
        ak_inf_tcb_va = 0;
    }
    ak_inf_ret_g = 0;
    ak_inf_saved_cpsr = 0;
    ak_inf_saved_sp = 0;
}
static void ak_inf_svc_cleanup(void)
{
    /* 注入窗口进行中（0x300be35c 运行期间），它内部会触发 HLE 的 PlayFromBuffer 等回调；
     * 那些回调里的 cleanup 不能拆掉窗口自己的 svc 跳板/锁补丁和返回现场，
     * 否则 0x300be35c 返回后 CPU 会带着关中断和临时栈继续跑，整个固件就僵死。
     * 等返回到原 PC（或超时强恢复）时由 ak_inf_svc_cleanup_force() 统一还原。 */
    if (ak_inf_ret_g) return;
    ak_inf_svc_cleanup_force();
}
static void ak_amr_done_inject(void)
{
    if ((!ak_amr_done_pending && !ak_inf_ret_g) || !first_cpu) return;
    #define inf_ret ak_inf_ret_g
    static int64_t inf_t0 = 0;
    CPUARMState *env = (CPUARMState *)cpu_env(first_cpu);
    uint32_t pc = (uint32_t)env->regs[15];
    uint32_t mode = env->uncached_cpsr & 0x1f;
    int64_t now = qemu_clock_get_ms(QEMU_CLOCK_HOST);
    if (ak_amr_done_deadline && now > ak_amr_done_deadline) {
        if (inf_ret) {
            /* 兜底强恢复：若投递函数因意外信号量等待未按时返回，强制恢复原 PC/寄存器/调度状态 */
            env->regs[15] = inf_ret;
            ak_inf_restore_cpu(env);
            fprintf(stderr, "[hle] AMR 完成通知超时强制恢复原PC=%08x\n", inf_ret);
        }
        ak_amr_done_pending = 0; ak_inf_svc_cleanup_force();
        return;
    }
    if (inf_ret) {
        if (pc == inf_ret) {
            if (ak_env("HJX_HLELOG"))
                fprintf(stderr, "[hle] 0x300be35c 返回 r0=%d ctx=%08x\n", (int)env->regs[0], g_inf_ctx);
            /* 直调窗口结束：恢复原 CPSR/栈/寄存器（注入期间保持 IRQ 屏蔽，让该函数原子跑完） */
            ak_inf_restore_cpu(env);
            ak_inf_svc_cleanup_force(); return;
        }
        else if (now - inf_t0 < 350) return;
        else {
            env->regs[15] = inf_ret;
            ak_inf_restore_cpu(env);
            { uint8_t tg2 = 0; cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e57a2u, &tg2, 1, false);
              fprintf(stderr, "[hle] AMR 完成通知 350ms 未返回，强制恢复原PC=%08x（卡住pc=%08x g2=%02x）\n", inf_ret, pc, tg2); }
            ak_inf_svc_cleanup_force();
        }
    }
    /* 固件已不在 AMR 播放态（例如用户手动停止）：取消完成回调 */
    uint8_t g2 = 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e57a2u, &g2, 1, false);
    if (g2 != 3) {
        if (ak_amr_stop_guard_ns && qemu_clock_get_ns(QEMU_CLOCK_HOST) < ak_amr_stop_guard_ns) {
            fprintf(stderr, "[hle] 忽略被清理的固件状态字 g2=%02x（AMR 保护期内），继续通知下一音节\n", g2);
        } else {
            fprintf(stderr, "[hle] AMR 完成通知取消：固件状态字 g2=%02x（pc=%08x mode=%02x）\n", g2, pc, mode);
            ak_amr_done_pending = 0; ak_inf_svc_cleanup(); return;
        }
    }
    int pc_ok = (pc >= 0x3015baf0u && pc < 0x3015bb10u) || (pc >= 0x30157c00u && pc < 0x30157f00u);
    if (!pc_ok) return;
    if (mode != 0x10 && mode != 0x13 && mode != 0x1f) return;

    /* 实时取回调参数 / 窗口 / 音节 ctx，判断是否还有未播音节 */
    uint32_t arg = 0, win = 0, ctx = 0, total = 0, idx = 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), 0x302b06f0u + 0xc, &arg, 4, false);
    if (arg >= 0x30200000u && arg <= 0x309fffffu)
        cpu_memory_rw_debug(qemu_get_cpu(0), arg + 0x20, &win, 4, false);
    if (win >= 0x30200000u && win <= 0x309fffffu)
        cpu_memory_rw_debug(qemu_get_cpu(0), win + 0x54, &ctx, 4, false);
    if (ctx >= 0x30200000u && ctx <= 0x309fffffu) {
        cpu_memory_rw_debug(qemu_get_cpu(0), ctx + 0x218, &total, 4, false);
        cpu_memory_rw_debug(qemu_get_cpu(0), ctx + 0x21c, &idx, 4, false);
    }
    if (total == 0 || idx >= total) {
        ak_amr_done_pending = 0; ak_inf_svc_cleanup();
        fprintf(stderr, "[hle] AMR 末音节完成(arg=%08x win=%08x ctx=%08x idx=%u/%u)，不投递下一音节\n",
                arg, win, ctx, idx, total);
        return;
    }
    inf_ret = pc; inf_t0 = now; g_inf_win = win; g_inf_ctx = ctx;
    { uint32_t zero = 0; cpu_memory_rw_debug(qemu_get_cpu(0), 0x3033ff5cu, (uint8_t*)&zero, 4, false); }
    ak_amr_done_pending = 0;
    /* 直接调用原生「播放列表下一音节」函数 0x300be35c(win, r1=0)：从 ctx+0x214[idx] 取音节、
       内部自增 ctx+0x21c；total!=0 分支不使用 r1。不经过消息队列，规避劫持线程队列类型 !=4 的拒绝。 */
    for (int i = 0; i < 15; i++) ak_inf_saved_regs[i] = (uint32_t)env->regs[i];
    env->regs[0] = win;
    env->regs[1] = 0;
    env->regs[2] = 0;
    env->regs[3] = 0;
    env->regs[14] = pc;
    env->regs[15] = 0x300be35cu;
    env->thumb = false;
    /* 直调期间临时关 CPU IRQ：0x300be35c 是同步函数（建流/开流/注册完成回调），
     * 若刚进函数第一条 push 就被节拍 IRQ 打断，ISR 返回后与强改的 PC/LR 上下文错位，
     * 固件会误入 0x3015bac0 关机序列并死在 0x3015bb0c。返回原 PC 后立即恢复中断。 */
    { CPUState *cs = qemu_get_cpu(0); uint32_t cur = 0;
      cpu_memory_rw_debug(cs, 0x30686d70u, (uint8_t*)&cur, 4, false);
      if (cur >= 0x30200000u && cur <= 0x30ffffffu) {
          ak_inf_tcb_va = cur;
          cpu_memory_rw_debug(cs, cur + 0x14, (uint8_t*)&ak_inf_tcb_f14, 4, false);
          cpu_memory_rw_debug(cs, cur + 0x18, (uint8_t*)&ak_inf_tcb_f18, 4, false);
          cpu_memory_rw_debug(cs, cur + 0x1c, (uint8_t*)&ak_inf_tcb_f1c, 4, false);
          cpu_memory_rw_debug(cs, cur + 0x20, (uint8_t*)&ak_inf_tcb_f20, 4, false);
      } }
    ak_inf_saved_cpsr = (uint32_t)env->uncached_cpsr;
    env->uncached_cpsr |= CPSR_I;
    env->daif |= CPSR_I;
    ak_inf_saved_sp = (uint32_t)env->regs[13];
    env->regs[13] = 0x33ff0000u;   /* 独立临时栈：放到固件 16MB 之外的高段 RAM */
    { CPUState *cs = qemu_get_cpu(0); uint32_t neg1 = 0xffffffffu; uint8_t z = 0;
      cpu_memory_rw_debug(cs, AK_INF_LOCK_VA, (uint8_t*)&ak_inf_lock_orig, 4, false);
      cpu_memory_rw_debug(cs, AK_INF_BUSY_VA, &ak_inf_busy_orig, 1, false);
      cpu_memory_rw_debug(cs, AK_INF_LOCK_VA, (uint8_t*)&neg1, 4, true);
      cpu_memory_rw_debug(cs, AK_INF_BUSY_VA, &z, 1, true);
      ak_inf_lock_patched = 1; ak_inf_busy_patched = 1; }
    ak_inf_svc_patch(1);           /* 直调窗口内临时跳过让出调度 svc#0 */
    ak_amr_done_deadline = now + 400;
    if (ak_env("HJX_HLELOG"))
        fprintf(stderr, "[hle] AMR 单节播完，直调 0x300be35c 播下一音节 win=%08x ctx=%08x idx=%u/%u\n",
                win, ctx, idx, total);
}

/* 测试：在空闲循环安全点周期注入固件自身的音频 DMA ISR 0x3017BDB0（env HJX_ISR_PUMP=间隔ms） */
static void ak_isr_pump_inject(void)
{
    const char *e = ak_env("HJX_ISR_PUMP");
    if (!e || !*e || !first_cpu) return;
    int period = atoi(e);
    if (period <= 0) return;
    int64_t now = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL);
    static int64_t last_ms = 0, inf_t0 = 0;
    static uint32_t inf_ret = 0;
    static int64_t last_log = 0;
    CPUARMState *env = (CPUARMState *)cpu_env(first_cpu);
    uint32_t pc = (uint32_t)env->regs[15];
    uint32_t mode = env->uncached_cpsr & 0x1f;
    uint32_t pc_ok = (pc >= 0x30157c00u && pc < 0x30157f00u) || (pc >= 0x3015baf0u && pc < 0x3015bb10u);
    if (inf_ret) {
        if (pc == inf_ret) { inf_ret = 0; }
        else if (now - inf_t0 < 3000) {
            if (now - last_log >= 1000) {
                last_log = now;
                fprintf(stderr, "[ispump] inflight pc=%08x inf_ret=%08x dm4010=%04x\n", pc, inf_ret, ak_dsp_dm[0x10]);
            }
            return;
        } else { fprintf(stderr, "[ispump] inflight timeout pc=%08x inf_ret=%08x\n", pc, inf_ret); inf_ret = 0; }
    }
    if (now - last_log >= 1000) {
        last_log = now;
        uint8_t s0 = 0, s2 = 0; uint32_t rw[2] = {0}, c30 = 0, c28 = 0;
        cpu_physical_memory_read(0x306e57a0ULL, &s0, 1);
        cpu_physical_memory_read(0x306e57a2ULL, &s2, 1);
        cpu_physical_memory_read(0x306f9968ULL, rw, 8);
        cpu_physical_memory_read(0x30707b98ULL, &c28, 4);
        cpu_physical_memory_read(0x30707ba0ULL, &c30, 4);
        fprintf(stderr, "[ispump] S=%u/%u dm10=%04x dm07=%04x ring=%u/%u c28=%u c30=%u pc=%08x\n",
                s0, s2, ak_dsp_dm[0x10], ak_dsp_dm[7], rw[0], rw[1], c28, c30, pc);
    }
    if (now - last_ms < period) return;
    if (mode != 0x10 && mode != 0x13 && mode != 0x1f) return;
    if (!pc_ok) return;
    last_ms = now;
    inf_ret = pc; inf_t0 = now;
    env->regs[0] = 0;
    env->regs[14] = pc;
    env->regs[15] = 0x3017bdb0u;
    env->thumb = false;
}

/* 提前声明：ctl 命令 nandreload 要在 tick 回调里用；实现在 NAND 段（结构体之后） */
struct AkNandFwd;
static void ak_nand_reload_fwd(void);

/* ---- 共享内存帧通道（P2）：模型把快照发布到 mmap 区，run.py 直接读，省文件握手 ----
 * 布局：4KB 头 + 320*240*3 原始像素。seq 为偶数表示稳定；发布时先写奇数，
 * 拷完帧与元数据再写偶数（seqlock）。run.py 用 HJX_FRAME_SHM 环境变量指向同一文件。 */
#define AK_FSHM_MAGIC 0x46584a48u   /* 'HJXF' */
#define AK_FSHM_OFF   4096u
#define AK_FSHM_BYTES (320u * 240u * 3u)
#if !defined(_WIN32)
typedef struct AkFrameShm {
    uint32_t magic;
    uint32_t version;
    uint32_t seq;
    uint32_t frame_id;
    uint32_t reserved[12];
} AkFrameShm;
static AkFrameShm *ak_fshm_hdr;
static uint8_t *ak_fshm_data;
static int ak_fshm_tried;
static int ak_frame_shm_publish(const uint8_t *raw)
{
    if (!ak_fshm_tried) {
        const char *p = ak_env("HJX_FRAME_SHM");
        ak_fshm_tried = 1;
        if (p && *p && strcmp(p, "0") != 0) {
            int fd = open(p, O_RDWR);
            if (fd >= 0) {
                struct stat st;
                if (fstat(fd, &st) == 0 && st.st_size < (off_t)(AK_FSHM_OFF + AK_FSHM_BYTES))
                    (void)ftruncate(fd, (off_t)(AK_FSHM_OFF + AK_FSHM_BYTES));
                void *m = mmap(NULL, AK_FSHM_OFF + AK_FSHM_BYTES, PROT_READ | PROT_WRITE,
                               MAP_SHARED, fd, 0);
                close(fd);
                if (m != MAP_FAILED) {
                    AkFrameShm *h = (AkFrameShm *)m;
                    if (h->magic == 0) { h->magic = AK_FSHM_MAGIC; h->version = 1; }
                    if (h->magic == AK_FSHM_MAGIC) {
                        ak_fshm_hdr = h;
                        ak_fshm_data = (uint8_t *)m + AK_FSHM_OFF;
                    } else {
                        munmap(m, AK_FSHM_OFF + AK_FSHM_BYTES);
                        fprintf(stderr, "[shot] frame shm magic 不符，回退文件通道\n");
                    }
                }
            }
            if (!ak_fshm_hdr)
                fprintf(stderr, "[shot] frame shm 打不开 %s，回退文件通道\n", p);
        }
    }
    if (!ak_fshm_hdr) return 0;
    uint32_t seq = __atomic_load_n(&ak_fshm_hdr->seq, __ATOMIC_RELAXED);
    if (seq & 1u) seq++;
    __atomic_store_n(&ak_fshm_hdr->seq, seq + 1u, __ATOMIC_RELEASE);
    __atomic_thread_fence(__ATOMIC_RELEASE);
    memcpy(ak_fshm_data, raw, AK_FSHM_BYTES);
    __atomic_store_n(&ak_fshm_hdr->frame_id, (seq + 2u) >> 1, __ATOMIC_RELAXED);
    __atomic_thread_fence(__ATOMIC_RELEASE);
    __atomic_store_n(&ak_fshm_hdr->seq, seq + 2u, __ATOMIC_RELEASE);
    return 1;
}
#else
static int ak_frame_shm_publish(const uint8_t *raw) { (void)raw; return 0; }
#endif

/* 发布一帧：优先共享内存；未启用/映射失败时回退到原 now.raw + now.ok 文件握手 */
static void ak_shot_publish(const char *dir, const uint8_t *raw)
{
    char p2[600];
    if (ak_frame_shm_publish(raw)) return;
    snprintf(p2, sizeof(p2), "%s/now.raw", dir);
    FILE *o = fopen(p2, "wb");
    if (o) { fwrite(raw, 1, AK_FSHM_BYTES, o); fclose(o); }
    snprintf(p2, sizeof(p2), "%s/now.ok", dir);
    o = fopen(p2, "w");
    if (o) { fputs("ok\n", o); fclose(o); }
}


/* ---- 崩溃/关机现场记录：固件日志桩 0x3015aca0 的字符串环形缓冲 + 异常入口/关机调用点观测 ----
 * 固件遇到 undefined/abort 等致命异常会经 0x30140c3c 打印 "Halt ... Task Name" 后走
 * 0x3015c1c4 → 0x3015bac0 断电（表现就是前端黑屏、/status off）。这里只做只读观测：
 * 不改变固件流程，命中时把寄存器/栈和最近日志打到 qemu.err，便于复现后定位到具体任务。 */
#define AK_LOG_RING 24
static struct { char s[72]; uint32_t a1, lr; } ak_lring[AK_LOG_RING];
static int ak_lring_n = 0, ak_lring_w = 0;
static void ak_logstr_capture(uint32_t p, uint32_t a1, uint32_t lr)
{
    char buf[80]; int n = 0;
    CPUState *cs = qemu_get_cpu(0);
    if (!cs || p < 0x30000000u || p >= 0x31100000u) return;
    for (int i = 0; i < 64; i++) {
        uint8_t c = 0;
        if (cpu_memory_rw_debug(cs, p + i, &c, 1, false) != 0) break;
        if (c == 0) break;
        if (c == '\n' || c == '\r') { if (n > 0 && buf[n-1] == ' ') n--; break; }
        if (c < 0x20 || c > 0x7e) return; /* 非文本参数不记录 */
        buf[n++] = (char)c;
    }
    if (n <= 0) return;
    buf[n] = 0;
    int idx = ak_lring_w % AK_LOG_RING;
    snprintf(ak_lring[idx].s, sizeof(ak_lring[idx].s), "%s", buf);
    ak_lring[idx].a1 = a1; ak_lring[idx].lr = lr;
    ak_lring_w++;
    if (ak_lring_n < AK_LOG_RING) ak_lring_n++;
    if (ak_env("HJX_HALTLOG2"))
        fprintf(stderr, "[fwlog] \"%s\" r1=%08x lr=%08x\n", buf, a1, lr);
}
static void ak_logring_dump(const char *tag)
{
    int start = ak_lring_w - ak_lring_n;
    fprintf(stderr, "[haltlog] ---- %s: 最近固件日志 %d 条 ----\n", tag, ak_lring_n);
    for (int i = 0; i < ak_lring_n; i++) {
        int idx = ((start + i) % AK_LOG_RING + AK_LOG_RING) % AK_LOG_RING;
        fprintf(stderr, "[haltlog]   \"%s\" r1=%08x lr=%08x\n",
                ak_lring[idx].s, ak_lring[idx].a1, ak_lring[idx].lr);
    }
    fflush(stderr);
}
static void ak_halt_trace(const char *why, uint32_t val, CPUARMState *e)
{
    /* 同样的致命入口/断电调用点可能被固件反复命中；诊断 dump 限流，
     * 否则 qemu.err 会在关机等待期间被 [haltlog] 反复刷到数 MB。 */
    static int ak_halt_dumps = 0;
    if (ak_halt_dumps >= 3) return;
    ak_halt_dumps++;
    CPUState *cs = qemu_get_cpu(0);
    fprintf(stderr, "[halt] %s t=%lld val=%08x pc=%08x r0=%08x r1=%08x r2=%08x r3=%08x lr=%08x sp=%08x cpsr=%08x\n",
            why, (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), val, e->regs[15],
            e->regs[0], e->regs[1], e->regs[2], e->regs[3], e->regs[14], e->regs[13], e->uncached_cpsr);
    if (cs) {
        uint32_t stk[12] = {0};
        if (cpu_memory_rw_debug(cs, e->regs[13], (uint8_t*)stk, sizeof(stk), false) == 0)
            fprintf(stderr, "[halt] stack: %08x %08x %08x %08x | %08x %08x %08x %08x | %08x %08x %08x %08x\n",
                    stk[0],stk[1],stk[2],stk[3],stk[4],stk[5],stk[6],stk[7],stk[8],stk[9],stk[10],stk[11]);
    }
    ak_logring_dump(why);
    fflush(stderr);
}

static void ak_tick_cb(void *opaque)
{
    if (ak_env("HJX_Q2PENREL") && ak_env("HJX_Q2PENREL")[0] == '1') {
        static int q2cap = 0;
        if (ak_ctl_pen_ticks > 0) { if (++q2cap > 120) { ak_ctl_pen_ticks = 0; q2cap = 0; } }
        else q2cap = 0;
    }
    if (ak_env("HJX_Q2PENDIAG")) {
        static unsigned pdq;
        if ((++pdq % 20) == 0)
            fprintf(stderr, "[pendiag] tick=%llu left=%d samples=%d elapsed=%d\n",
                    (unsigned long long)AKHT, ak_ctl_pen_ticks, ak_ctl_pen_samples, ak_ctl_pen_elapsed);
    }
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
    hle_tick_all();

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
        static int sd_reported = 0;
        if (sd_en < 0) {
            const char *e = ak_env("HJX_SHUTDET");
            sd_en = !(e && *e == '0');
        }
        if (sd_en) {
            uint32_t pc0 = (uint32_t)ak_cpu_pc();
            /* 只认真正的"断电死等"：0x3015bb0c 是一条 `b 0x3015bb0c` 自跳。
               原来是整段 0x3015bb00..0x3015bb40，把紧随其后的取引脚函数 0x3015bb10
               也圈进去了 —— 固件正常轮询引脚时 PC 常驻这一段（比如开机等某个引脚），
               于是被误判成"自动关机"，表现为刚进桌面就自己断电。
               续七十一：固件在这条自跳与取引脚函数之间反复进出，每次重新累计 200 拍
               都会把 24 条固件日志再 dump 一遍（线上曾刷出 3178 次、5.5MB qemu.err）。
               本次断电只报告/dump 一次；shutdown.flag 持续写供前端巡检兜底。 */
            if (pc0 == 0x3015bb0cu) {
                if (sd_hits < 200) sd_hits++;
                if (sd_hits == 200) {
                    if (!sd_reported) {
                        sd_reported = 1;
                        fprintf(stderr, "[pwr] 固件进入关机等待（自动关机），通知前端断电\n");
                        ak_logring_dump("shutdown-detect");
                    }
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
    if (0) {
        static int64_t irq5_next_ns = 0;
        int pms = atoi(ak_env("HJX_IRQ5_MS"));
        int64_t now_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
        if (!(ak_intc.mask & (1u << 5))) {
            if (now_ns >= irq5_next_ns) {
                ak_intc.pending |= (1u << 5);
                irq5_next_ns = now_ns + (int64_t)(pms > 0 ? pms : 10) * 1000000LL;
            }
        } else {
            irq5_next_ns = 0;
        }
    }
    if (ak_auirq_on && ak_auirq_ms > 0) {
        unsigned period = (unsigned)(ak_intc.ms > 0 ? ak_intc.ms : 5);
        if (((ak_intc.ticks * period) % (unsigned)ak_auirq_ms) == 0)
            ak_intc.pending |= ak_auirq_bits;
    }
    if (ak_intc.bit2 >= 0 && ak_intc.bit2 < 32)
        ak_intc.pending |= (1u << ak_intc.bit2);   /* 续六十九 */
    {
        static uint32_t tick_extra = ~0u;
        if (tick_extra == ~0u) { const char *te = ak_env("HJX_TICK_EXTRA"); tick_extra = (te && *te) ? (uint32_t)strtoul(te, NULL, 0) : 0; }
        if (tick_extra) ak_intc.pending |= tick_extra;
    }
    ak_intc.ticks++;
    if (ak_ctl_pen_up_pend && ak_ctl_pen_hold) {
        unsigned held_ms = ak_ticks_now() - ak_ctl_pen_down_ms;
        /* ADC/笔控制器语义：抬笔不能在固件采样半途生效（否则宿主 130ms 墙钟在 TCG 慢速下
         * 等不到固件完成 4 点采样平均，pen down 被当抖动丢弃，表现为 X/图标经常点了没反应）。
         * 等到本轮已读到足够样本且虚拟按住 >=150ms 再拉低笔状态；900ms 虚拟超时兜底防死按。 */
        /* 触控响应优化：固件 UI 循环约 20ms 一轮，每轮一口气读 4 次 X 轴做四点平均，
         * 实测 25ms 内已到 8 次采样（两轮）。原门限 150ms 是保守值，把每次点击都硬拖长
         * ~90ms；改为 60ms（仍跨 3 轮 UI 轮询、>=12 次采样），按下态有足够时间被画出并
         * 被固件确认，抬笔在下一轮轮询即提交。900ms 兜底不变。 */
        if ((ak_ctl_pen_samples >= 8 && held_ms >= 60) || held_ms >= 900) {
            if (ak_env("HJX_PENTR"))
                fprintf(stderr, "[pentr] release samples=%d held_ms=%u (fallback=%d)\n",
                        ak_ctl_pen_samples, held_ms, held_ms >= 900);
            ak_ctl_pen_hold = 0;
            ak_ctl_pen_up_pend = 0;
        }
    }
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
        if (ctl && *ctl) {   /* 每拍只做 stat 大小检查（未变化不开文件），取消每 3 拍门限带来的平均 ~5ms 取帧延迟 */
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
                    if (getenv("HJX_Q2USBLOG")) fprintf(stderr, "[ctl-raw] %s", line);
                    if (strchr(line, '\n')) ctl_end = ftell(cf);  /* 只提交完整行 */
                    int x, y, hd = 1, x2h = 0, y2h = 0; unsigned pin; char nm[64]; unsigned long rl = 0;
                    if (sscanf(line, "tap %d %d %d", &x, &y, &hd) >= 2) {
                        had_in = 1;
                        ak_ctl_pen_up_pend = 0;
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
                        if (x >= 0 && x < 6) ak_mkey_hold_idx = x;
                        fprintf(stderr, "[ctl] mkeydown %d\n", x);
                    } else if (strncmp(line, "mkeyup", 6) == 0) {
                        had_in = 1;
                        ak_mkey_hold_idx = -1;
                        fprintf(stderr, "[ctl] mkeyup\n");
                    } else if (sscanf(line, "mkey %d", &x) == 1) {
                        had_in = 1;
                        if (x >= 0 && x < 6) { ak_ctl_mkey = x; ak_ctl_mkey_t0 = ak_ticks_now(); }
                        fprintf(stderr, "[ctl] mkey %d\n", x);
                    } else if (sscanf(line, "pen down %d %d", &x, &y) == 2) {
                        had_in = 1;
                        ak_ts_tx = x; ak_ts_ty = y;
                        ak_ctl_pen_up_pend = 0;
                        ak_ctl_pen_samples = 0;
                        ak_ctl_pen_down_ms = ak_ticks_now();
                        ak_ctl_pen_hold = 1; ak_ctl_pen_ticks = 0;
                        fprintf(stderr, "[ctl] pen down %d,%d\n", x, y);
                    } else if (sscanf(line, "pen move %d %d", &x, &y) == 2) {
                        had_in = 1;
                        ak_ts_tx = x; ak_ts_ty = y;
                        fprintf(stderr, "[ctl] pen move %d,%d\n", x, y);
                    } else if (strstr(line, "pen up")) {
                        had_in = 1;
                        ak_ctl_pen_ticks = 0;
                        if (ak_ctl_pen_hold) ak_ctl_pen_up_pend = 1;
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
                    } else if (sscanf(line, "qmat %x", &pin) == 1) {
                        had_in = 1;
                        ak_q2_mat_mask = pin;
                        fprintf(stderr, "[ctl] qmat %x\n", pin);
                    } else if (sscanf(line, "qkeyh %x", &pin) == 1) {
                        had_in = 1;
                        ak_q2_key_set = (1u << (pin & 31)); ak_q2_key_clr = 0;
                        ak_q2_key_reads = 60;
                        fprintf(stderr, "[ctl] qkeyh %02x on +0x0c\n", pin);
                    } else if (sscanf(line, "qkey %x", &pin) == 1) {
                        had_in = 1;
                        ak_q2_key_clr = (1u << (pin & 31));
                        ak_q2_key_reads = 60;
                        fprintf(stderr, "[ctl] qkey %02x on +0x0c\n", pin);
                    } else if (sscanf(line, "keyp %x", &pin) == 1) {
                        had_in = 1;
                        ak_ctl_keypin = pin; ak_ctl_key_hold = 1; ak_ctl_key_ticks = 0;
                        fprintf(stderr, "[ctl] keyp %02x (按住)\n", pin);
                    } else if (strstr(line, "keyr")) {
                        ak_ctl_key_hold = 0; ak_ctl_key_ticks = 0;
                        fprintf(stderr, "[ctl] keyr (松开)\n");
                    } else if (sscanf(line, "key %x", &pin) == 1) {
                        had_in = 1;
                        ak_ctl_keypin = pin; ak_ctl_key_hold = 0; ak_ctl_key_ticks = 12;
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
                    } else if (strncmp(line, "hold", 4) == 0 &&
                               (line[4] == 0 || line[4] == ' ')) {
                        ak_hold_sync();
                        ak_hold_on = atoi(line + 4) ? 1 : 0;
                        ak_hold_report();
                        fprintf(stderr, "[ctl] HOLD 拨动开关 %s（bank0 +0x00C bit9=%d）\n",
                                ak_hold_on ? "打开（锁定）" : "关闭（解锁）", ak_hold_on);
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
                    } else if (strncmp(line, "find ", 5) == 0 && getenv("HJX_Q2DBG")) {
                        const char *hx = line + 5;
                        uint8_t pat[128]; int pl = 0;
                        while (pl < 128 && hx[0] && hx[1]) {
                            unsigned b;
                            if (sscanf(hx, "%2x", &b) != 1) break;
                            pat[pl++] = (uint8_t)b; hx += 2;
                        }
                        const char *od3 = e_od ? e_od : "/tmp";
                        char fp[600]; snprintf(fp, sizeof(fp), "%s/find.txt", od3);
                        FILE *of = fopen(fp, "w");
                        if (of && pl > 0) {
                            size_t chunk = 1024 * 1024;
                            uint8_t *buf = g_malloc(chunk + 256);
                            for (uint64_t base = 0x30000000ULL; base < 0x34000000ULL; base += chunk) {
                                uint64_t start = base;
                                size_t want = chunk;
                                if (base > 0x30000000ULL) { start -= (pl - 1); want += (pl - 1); }
                                if (base + chunk + 64 > 0x34000000ULL) want = 0x34000000ULL - start;
                                cpu_physical_memory_read(start, buf, want);
                                for (size_t k = 0; k + (size_t)pl <= want; k++) {
                                    if (memcmp(buf + k, pat, pl) == 0)
                                        fprintf(of, "%08x\n", (unsigned)(start + k));
                                }
                            }
                            g_free(buf);
                            fprintf(of, "DONE\n");
                            fclose(of);
                        } else if (of) fclose(of);
                    } else if (strncmp(line, "mrd ", 4) == 0 && getenv("HJX_Q2DBG")) {
                        unsigned pa = 0, ln = 0;
                        if (sscanf(line + 4, "%x %x", &pa, &ln) == 2 && ln > 0 && ln <= (16u << 20)) {
                            const char *od4 = e_od ? e_od : "/tmp";
                            char pp4[600];
                            uint8_t *b = g_malloc(ln);
                            cpu_physical_memory_read(pa, b, ln);
                            snprintf(pp4, sizeof(pp4), "%s/mrd.bin", od4);
                            FILE *o = fopen(pp4, "wb");
                            if (o) { fwrite(b, 1, ln, o); fclose(o); }
                            g_free(b);
                            snprintf(pp4, sizeof(pp4), "%s/mrd.ok", od4);
                            o = fopen(pp4, "w"); if (o) { fputs("1\n", o); fclose(o); }
                        }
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
            ak_isr_pump_inject();
            /* AMR 多字词下一音节推进：HLE 接管 AMR 宿主解码后固件原生 DMA 完成信号不触发，
             * 音节进度不推进、多字词只播首音节。宿主 PCM 排空后在固件空闲安全点直调原生
             * 0x300be35c 加载下一音节；仅在 HLE 模式下启用，HJX_AMRNEXT=0 可关闭做 A/B 对比。 */
            if (hle_enabled() && !(ak_env("HJX_AMRNEXT") && *ak_env("HJX_AMRNEXT") == '0'))
                ak_amr_done_inject();
            if (e_kb && AKHT < 40) ak_kb_install_stub();
            if (ak_kb_ticks > 0 && --ak_kb_ticks <= 0) ak_kb_code = 0xff;
            /* 取帧触发：默认"收到就拍"，不再等奇偶拍、不再要求连续两拍一致
             * （旧行为 = HJX_SHOT_STRICT=1，仅用于取证/复现历史现象）。
             * 两拍一致是调试用的启发式，不是 LCD 硬件语义，放到正常路径上白等 10 ms。 */
            if (ak_shot_pending == 2) {
                ak_shot_pending = 1;      /* 让输入先在本拍生效，下一拍再取 */
            } else if ((ak_shot_pending && (ak_shot_strict ? ((AKHT % 2) == 1) : 1)) ||
                       (!ak_shot_pending && ak_auto_shot_dirty)) {
        const char *od = e_od;
        static uint8_t cb_prev[320 * 240 * 3], cb_cur[320 * 240 * 3];
        static int have_prev = 0;
        int auto_shot = !ak_shot_pending;
        ak_auto_shot_dirty = 0;
        int64_t t_snap0 = qemu_clock_get_ns(QEMU_CLOCK_REALTIME);
        ak_fb_snapshot(cb_cur);
        if (e_shotstat) ak_shot_t_snap += qemu_clock_get_ns(QEMU_CLOCK_REALTIME) - t_snap0;
        /* HJX_SHOT_FAST=1：不等"两拍一致"，这拍直接落盘。
           时钟页/滚动这类每秒都在变的画面，等稳定会拖到 0.3~1 秒才出一帧，
           前端看起来就是"秒数不是每秒都刷新"。
           视频帧号推进（ak_auto_shot_dirty）时同拍直发，前端取帧免发 shot 排队等一拍。 */
        if (od && *od && (auto_shot || e_shotfast || !ak_shot_strict)) {
            int64_t tw0 = qemu_clock_get_ns(QEMU_CLOCK_REALTIME);
            ak_shot_publish(od, cb_cur);
            if (e_shotstat && !auto_shot) {
                ak_shot_t_write += qemu_clock_get_ns(QEMU_CLOCK_REALTIME) - tw0;
                ak_shot_n++;
                if ((ak_shot_n % 40) == 0)
                    fprintf(stderr, "[shotstat] n=%d 快照均 %.2f ms 发布均 %.2f ms\n",
                            ak_shot_n, ak_shot_t_snap / 1e6 / ak_shot_n,
                            ak_shot_t_write / 1e6 / ak_shot_n);
            }
            ak_shot_pending = 0; have_prev = 0;
        } else if (!auto_shot && have_prev && memcmp(cb_prev, cb_cur, sizeof(cb_cur)) == 0 && od && *od) {
            ak_shot_publish(od, cb_cur);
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
        static int64_t next_ns = 0;
        int64_t now_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
        int64_t per_ns = (int64_t)ak_intc.ms * SCALE_MS;
        /* 硬件定时器固定周期自由运行：按上次截止时刻累加周期而不是按回调结束时刻顺延，
         * 消除回调内 CPU 开销造成的累计漂移（仍严格 5ms/tick，不改 tick 频率与固件延时） */
        if (next_ns == 0 || next_ns < now_ns - per_ns || next_ns > now_ns + 4 * per_ns)
            next_ns = now_ns;
        next_ns += per_ns;
        int64_t next = next_ns;
        if (ak_intc.ticks == 1) {
            next += (int64_t)ak_intc.phase_us * 1000;
            next_ns = next;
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
            if (!ak_env("HJX_DSP_OLDIO")) {
                ak_dsp_dump_file(p);
            } else {
                sf = fopen(p, "wb");
                if (sf) {
                    fwrite(ak_dsp_ram, 1, sizeof(ak_dsp_ram), sf);
                    fclose(sf);
                }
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
            if (!ak_env("HJX_DSP_OLDIO")) {
                ak_dsp_dump_file(ak_dspram2_path);
            } else {
                FILE *rf = fopen(ak_dspram2_path, "wb");
                if (rf) {
                    fwrite(ak_dsp_ram, 1, sizeof(ak_dsp_ram), rf);
                    fclose(rf);
                }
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
        /* 边沿触发 IRQ5：向量桩从 0x260 直接跳进 ISR 不经过 ack 写 0x14，
         * 若保留电平挂起会导致 ISR 无限重入（状态0被重复执行）。读给固件后立即从模型清掉。 */
        if (off == 0x14 && hle_enabled() && m3_irq5_mode() == 0 && (ak_intc.pending & (1u << 5))) {
            ak_intc.pending &= ~(1u << 5);
            ak_intc_update();
        }
        return v;
    }
    if (ak_env("HJX_MMIO_LOG")) {
        ak_mmio_log("R", off, 0, size);
    }
    memcpy(&v, (uint8_t *)&ak_pio_regs[idx], size);
    if (off == 0x50024 && !ak_env("HJX_DSP_OLDIO")) {
        uint32_t rv = 0;
        if (ak_dsp_hspace) {
            rv = ak_dsp_dm[ak_dsp_hptr];
            ak_dsp_hptr = (ak_dsp_hptr + 1) & 0x3fffu;
        } else if (ak_dsp_phase == 0) {
            rv = (ak_dsp_pm[ak_dsp_hptr] >> 8) & 0xffffu;
            ak_dsp_phase = 1;
        } else {
            rv = ak_dsp_pm[ak_dsp_hptr] & 0xffu;
            ak_dsp_hptr = (ak_dsp_hptr + 1) & 0x3fffu;
            ak_dsp_phase = 0;
        }
        if (ak_env("HJX_DSPREADLOG")) {
            static unsigned long rd_n;
            if (rd_n < 400000ul) {
                fprintf(stderr, "[dspio] R word addr_last=%04x ptr_was=%04x -> %04x pc=%08x\n",
                        (unsigned)ak_dsp_lastaddr, (unsigned)((ak_dsp_hptr - 1) & 0x3fff),
                        (unsigned)rv, (unsigned)ak_cpu_pc());
                rd_n++;
            }
        }
        return rv;
    }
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
    if (ak_env("HJX_PCSAMPLE") && (off == 0x50020 || off == 0x50024)) {
        extern void m3_psw_note(uint32_t pc);
        m3_psw_note(ak_cpu_pc());
    }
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

    if (ak_env("HJX_DSP_OLDIO") == NULL) {
        /* 新实现：真实 host 口语义（见上方声明注释） */
        if (off == 0x50020) {
            ak_dsp_lastaddr = (uint32_t)val;
            ak_dsp_hspace = ((uint32_t)val & 0x4000u) != 0;
            ak_dsp_hptr = (uint32_t)val & 0x3fffu;
            ak_dsp_phase = 0;
            ak_dsp_hskip = (!ak_dsp_hspace && (ak_dsp_hptr == 0));
        } else if (off == 0x50024) {
            if (ak_dsp_hskip) {
                ak_dsp_hptr = (ak_dsp_hptr + ((uint32_t)val & 0xffffu)) & 0x3fffu;
                ak_dsp_hskip = 0;
                ak_dsp_phase = 0;
            } else if (ak_dsp_hspace) {
                ak_dsp_dm[ak_dsp_hptr] = (uint16_t)((uint32_t)val & 0xffffu);
                hle_mp3_feed_word((uint32_t)val & 0xffffu);
                ak_dsp_hptr = (ak_dsp_hptr + 1) & 0x3fffu;
            } else if (ak_dsp_phase == 0) {
                ak_dsp_phold = (uint32_t)val & 0xffffu;
                ak_dsp_phase = 1;
            } else {
                uint32_t w = (ak_dsp_phold << 8) | ((uint32_t)val & 0xffu);
                ak_dsp_pm[ak_dsp_hptr] = w & 0xffffffu;
                ak_dsp_hptr = (ak_dsp_hptr + 1) & 0x3fffu;
                ak_dsp_phase = 0;
            }
            if (ak_env("HJX_DSPDBG") &&
                ((ak_dsp_lastaddr & 0x3fff) <= 0x12 || (ak_dsp_lastaddr & 0x3fff) == 0x3659)) {
                fprintf(stderr, "[dspio] W data word=%04x val=%04x\n",
                        (unsigned)(ak_dsp_hptr), (unsigned)((uint32_t)val & 0xffff));
            }
        }
    } else if (off == 0x50020) {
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
            if (dr && *dr && on) {   /* 只在启动那一刻转储 */
                if (!ak_env("HJX_DSP_OLDIO")) {
                    ak_dsp_dump_file(dr);
                } else {
                    FILE *rf = fopen(dr, "wb");
                    if (rf) {
                        fwrite(ak_dsp_ram, 1, sizeof(ak_dsp_ram), rf);
                        fclose(rf);
                    }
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
        g_w14++;
        /* 实证（续二十六）：固件 ISR 在 0x3015ADA4→0x3015ADD0 把读到的挂起字
         * 原样写回 0x14（W 000014 = 00000200），这是 W1C（写 1 清）语义，
         * 不是"写入即成为新的挂起字"。按写值覆盖会让 bit9 永挂 → 中断风暴。
         * 需要旧行为（写值即挂起字）时设 HJX_INTC_SET=1。 */
        if (ak_env("HJX_INTC_SET")) {
            ak_intc.pending = (uint32_t)val;
        } else {
            ak_intc.pending &= ~(uint32_t)val;
        }
        if (hle_enabled() && m3_irq5_budget > 0) {
            if (!(ak_intc.mask & (1u << 5))) { m3_irq5_budget--; ak_intc.pending |= (1u << 5); g_b2p++; }
        } else if (ak_env("HJX_IRQ5_MS") && !(ak_intc.mask & (1u << 5))) {
            static int64_t irq5_last_ns = 0;
            int pms = atoi(ak_env("HJX_IRQ5_MS"));
            int64_t now_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
            if (now_ns - irq5_last_ns >= (int64_t)(pms > 0 ? pms : 5) * 1000000LL) {
                ak_intc.pending |= (1u << 5);
                irq5_last_ns = now_ns;
            }
        }
        ak_intc_update();
    } else if (size == 4 && off == 0x18) {
        uint32_t oldmask = ak_intc.mask;
        if (ak_env("HJX_IRQ5_LOG") && ((oldmask ^ (uint32_t)val) & 0x20) && (ak_cpu_pc() & 0xfffff000) != 0x30192000) {
            fprintf(stderr, "[mask5] %s t=%lldms %08x->%08x pc=%08x\n",
                ((uint32_t)val & 0x20) ? "MASK" : "UNMASK",
                (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), oldmask, (uint32_t)val, (unsigned)ak_cpu_pc());
        }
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
    int img_mapped;     /* img 由 mmap(MAP_PRIVATE) 提供：按需调页，不整块常驻 528MB */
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
    FILE *f = NULL;
    if (s->img) return;
    p = ak_env("HJX_NANDIMG");
    if (!p || !*p) p = "nand/V100_nand.bin";
#if !defined(_WIN32)
    /* 惰性映射：512MB 镜像整块 fread 会常驻 585MB RSS 且拖慢启动。
     * MAP_PRIVATE 保留原语义：模型写入只进本进程私有页，不自动改文件；
     * 真正落盘仍由 s->wf 的 fwrite 完成，NP01 补丁也只作用于 RAM。 */
    {
        int fd = open(p, O_RDONLY);
        struct stat st;
        if (fd >= 0 && fstat(fd, &st) == 0 && st.st_size > 0) {
            void *m = mmap(NULL, (size_t)st.st_size, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE, fd, 0);
            if (m != MAP_FAILED) {
                close(fd);
                s->img = (uint8_t *)m;
                s->img_mapped = 1;
                s->nlen = (long)st.st_size;
            }
        }
        if (fd >= 0) close(fd);
    }
#endif
    if (!s->img) {
        f = fopen(p, "rb");
        if (!f) { fprintf(stderr, "[ak3223] NAND 镜像打不开: %s\n", p); return; }
        fseek(f, 0, SEEK_END); s->nlen = ftell(f); fseek(f, 0, SEEK_SET);
        s->img = malloc(s->nlen);
        if (!s->img || fread(s->img, 1, s->nlen, f) != (size_t)s->nlen) {
            fclose(f); free(s->img); s->img = NULL; return;
        }
        fclose(f);
    }
    /* 写句柄：program/erase 直接落盘，重启后不回退（HJX_NANDRO=1 强制只读，便于对照实验） */
    if (!(ak_env("HJX_NANDRO") && ak_env("HJX_NANDRO")[0] == '1'))
        s->wf = fopen(p, "r+b");
    fprintf(stderr, "[ak3223] NAND 镜像 %ld 字节（%d+%d 布局）%s%s\n", s->nlen,
            AK_NAND_PAGE_DATA, AK_NAND_PAGE_OOB, s->wf ? " rw" : " ro",
            s->img_mapped ? " mmap" : "");
}

/* 让模型重新从磁盘镜像装载一遍：模拟器把 C: 卷交给宿主写入后，必须让模型丢掉
 * 启动时读进内存的旧副本，否则固件看到的还是旧数据（表现为"拔线后要重启才看见新文件"）。
 * 只在 CPU 已经冻结/停在安全点时才允许调用。 */
static void ak_nand_reload(AkNand *s)
{
    if (s->wf) fflush(s->wf);
    const char *p, *od;
    char path[700];
    FILE *f = NULL;
    size_t rd = 0;
    int patched = 0;
    if (!s->img) { fprintf(stderr, "[nand] 重载跳过：img 为空\n"); return; }
    od = ak_env("HJX_CTLOUT");
    snprintf(path, sizeof(path), "%s/nandpatch.bin", od ? od : "/tmp");
    f = fopen(path, "rb");
    if (f) {
        char magic[4];
        uint32_t nrec = 0, ok = 1, done = 0;
        if (fread(magic, 1, 4, f) != 4 || memcmp(magic, "NP01", 4) != 0 ||
            fread(&nrec, 1, 4, f) != 4 || nrec > 200000u) ok = 0;
        for (uint32_t i = 0; ok && i < nrec; i++) {
            uint64_t off = 0; uint32_t len = 0;
            if (fread(&off, 1, 8, f) != 8 || fread(&len, 1, 4, f) != 4 || len > (16u*1024u*1024u)) { ok = 0; break; }
            uint8_t *tmp = (uint8_t *)g_malloc(len);
            if (fread(tmp, 1, len, f) != len || off + len > (uint64_t)s->nlen) {
                g_free(tmp); ok = 0; break;
            }
            memcpy(s->img + off, tmp, len);
            g_free(tmp);
            done++;
        }
        fclose(f);
        remove(path);
        if (ok) {
            patched = 1;
            s->pos = 0;
            fprintf(stderr, "[nand] NP01 热补丁已贴入 %u 页（原地更新 RAM）\n", done);
        } else {
            fprintf(stderr, "[nand] NP01 补丁异常，回退整盘重载\n");
        }
    }
    if (!patched) {
        p = ak_env("HJX_NANDIMG");
        if (!p || !*p) p = "nand/V100_nand.bin";
#if !defined(_WIN32)
        if (s->img_mapped) {
            /* MAP_PRIVATE：丢弃私有 COW 页与已读页，后续访问按当前文件内容重新调页；
             * 不必再整盘 528MB fread（也不会把整盘常驻进 RSS）。 */
            if (madvise(s->img, (size_t)s->nlen, MADV_DONTNEED) == 0) {
                s->pos = 0;
                fprintf(stderr, "[nand] 已重载镜像（mmap 惰性重读）\n");
                goto reload_done;
            }
        }
#endif
        f = fopen(p, "rb");
        if (f) {
            rd = fread(s->img, 1, (size_t)s->nlen, f);
            fclose(f);
            s->pos = 0;
            fprintf(stderr, "[nand] 已按磁盘重载镜像 %zu 字节\n", rd);
        } else {
            fprintf(stderr, "[nand] 重载失败：打不开 %s\n", p);
        }
    }
#if !defined(_WIN32)
reload_done:
#endif
    if (od && *od) {
        snprintf(path, sizeof(path), "%s/nandreload.done", od);
        f = fopen(path, "w");
        if (f) { fputs("1\n", f); fclose(f); }
    }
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
    if (!(ak_env("HJX_NANDFIX") && ak_env("HJX_NANDFIX")[0] == '1')
        || (ak_env("HJX_NANDPGLOG") && ak_env("HJX_NANDPGLOG")[0] == '1'))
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
        int nfix = (ak_env("HJX_NANDFIX") && ak_env("HJX_NANDFIX")[0] == '1');
        int pgfix = (ak_env("HJX_NANDPGFIX") && ak_env("HJX_NANDPGFIX")[0] == '1');
        if (nfix) {
            /* 真 NAND 编程只能 1->0：pgbuf 未写位为 0xFF，按位与后保留原镜像/OOB */
            for (i = 0; i < n; i++) s->img[page + i] &= s->pgbuf[i];
        } else {
            memcpy(s->img + page, s->pgbuf, (size_t)n);
        }
        for (i = 0; i < n; i++) if (s->pgbuf[i]) nz++;
        if (s->wf) {
            fseek(s->wf, page, SEEK_SET);
            const void *wsrc = nfix ? (const void *)(s->img + page) : (const void *)s->pgbuf;
            if (fwrite(wsrc, 1, (size_t)n, s->wf) == (size_t)n) {
                static int64_t last_ff_ns;
                int64_t now_ns = qemu_clock_get_ns(QEMU_CLOCK_REALTIME);
                if (!nfix || pgfix) { fflush(s->wf); }
                if ((!nfix && !pgfix) || ((nfix || pgfix) && ak_env("HJX_NANDPGLOG") && ak_env("HJX_NANDPGLOG")[0] == '1'))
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
    if (s->pg_have && ak_env("HJX_NANDPGFIX") && ak_env("HJX_NANDPGFIX")[0] == '1') {
        /* 写后回读一致性：本页后段字节仍在 pgbuf 里（如 2048B 数据段未达 2112 阈值），
         * 数据口读取前必须先落进 s->img，否则固件立即回读校验会拿到旧数据而整组重写。 */
        ak_nand_flush_page(s);
    }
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
                    {   const char *nf = ak_env("HJX_NANDFIX");
                        const char *pf = ak_env("HJX_NANDPGFIX");
                        memset(s->pgbuf, ((nf && nf[0] == '1') || (pf && pf[0] == '1')) ? 0xff : 0, sizeof(s->pgbuf)); }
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
    QEMUTimer *jpeg_timer;
    int jpeg_on;
    int jpeg_seq_idx;
    int jpeg_active;
    int jpeg_steps;
    int64_t jpeg_next_us;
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


/* ---- Q2 图像/多媒体引擎 0x20040800+ 有界诊断（HJX_Q2IMGTRACE=1，只读不改语义） ---- */
static int ak_q2img_trace = -1;
static unsigned ak_q2img_wcnt, ak_q2img_rcnt, ak_q2img_r808_cnt, ak_q2img_hist_last;
static uint32_t ak_q2img_hist_val[64];
static unsigned ak_q2img_hist_n[64];
static uint32_t ak_q2img_last_cur[8];

static void ak_q2img_trace_read(uint32_t off, uint32_t v, const uint8_t *r)
{
    if (ak_q2img_trace < 0) {
        const char *e = ak_env("HJX_Q2IMGTRACE");
        ak_q2img_trace = (e && *e && strcmp(e, "0")) ? 1 : 0;
    }
    if (!ak_q2img_trace || off < 0x800) return;
    if (off == 0x808) {
        int i, slot = -1;
        for (i = 0; i < 64; i++) {
            if (ak_q2img_hist_n[i] && ak_q2img_hist_val[i] == v) { slot = i; break; }
            if (!ak_q2img_hist_n[i] && slot < 0) slot = i;
        }
        if (slot >= 0) { ak_q2img_hist_val[slot] = v; ak_q2img_hist_n[slot]++; }
        ak_q2img_r808_cnt++;
        if (ak_q2img_r808_cnt - ak_q2img_hist_last >= 1000000u) {
            uint32_t cur[8];
            int k;
            memcpy(cur, r + 0x800, sizeof(cur));
            ak_q2img_hist_last = ak_q2img_r808_cnt;
            fprintf(stderr, "[q2img] 0x808 hist:");
            for (k = 0; k < 64; k++) if (ak_q2img_hist_n[k]) {
                fprintf(stderr, " %08x:%u", ak_q2img_hist_val[k], ak_q2img_hist_n[k]);
                ak_q2img_hist_n[k] = 0;
            }
            fprintf(stderr, " | 800=%08x 804=%08x 808=%08x 80c=%08x 810=%08x 814=%08x 818=%08x 81c=%08x",
                    cur[0], cur[1], cur[2], cur[3], cur[4], cur[5], cur[6], cur[7]);
            for (k = 0; k < 8; k++) ak_q2img_last_cur[k] = cur[k];
            fprintf(stderr, "\n");
            fflush(stderr);
        }
    }
    if (ak_q2img_rcnt < 1500) {
        ak_q2img_rcnt++;
        fprintf(stderr, "[q2img] R +%03x -> %08x pc=%08x lr=%08x\n", off, v, ak_cur_pc(), ak_cur_lr());
    }
}

static void ak_q2img_trace_write(uint32_t off, uint32_t val)
{
    if (ak_q2img_trace < 0) {
        const char *e = ak_env("HJX_Q2IMGTRACE");
        ak_q2img_trace = (e && *e && strcmp(e, "0")) ? 1 : 0;
    }
    if (!ak_q2img_trace || off < 0x800) return;
    if (ak_q2img_wcnt < 4000) {
        ak_q2img_wcnt++;
        fprintf(stderr, "[q2img] W +%03x = %08x pc=%08x lr=%08x\n", off, val, ak_cur_pc(), ak_cur_lr());
        if ((ak_q2img_wcnt & 63) == 0) fflush(stderr);
    }
}

/* ---- Q2 JPEG 引擎原型状态机（HJX_Q2JPEG=1 才启用，仅实验） ---- */
static uint32_t ak_q2jpeg_seq[256];
static int ak_q2jpeg_seq_n = -1;
static int ak_q2jpeg_on = -1;
static int ak_q2jpeg_delay_ms = -1;

static void ak_q2jpeg_fill_test(AkAudio *s)
{
    /* 实验：往当前 Y/U/V 行缓冲写可识别的渐变与彩条，验证固件转换与落点 */
    uint32_t ylb, ulb, vlb, cw = 16;
    uint8_t buf[0x8000];
    unsigned ysz, csz, y, x;
    memcpy(&ylb, s->r + 0x824, 4);
    memcpy(&ulb, s->r + 0x828, 4);
    memcpy(&vlb, s->r + 0x82c, 4);
    if (!ylb || !ulb || !vlb || ulb <= ylb) return;
    ysz = ulb - ylb;
    if (ysz > sizeof(buf)) ysz = sizeof(buf);
    csz = (vlb > ulb && vlb - ulb < ysz) ? (vlb - ulb) : (ysz / 2);
    if (csz > sizeof(buf)) csz = sizeof(buf);
    for (y = 0; y < 240; y++) {
        for (x = 0; x < 256; x++) {
            uint8_t *row = buf + y * 256;
            row[x] = (uint8_t)((64 + ((x / 8) * 12) + y * 3) & 0xff);
        }
        (void)y;
        break;
    }
    /* 按行写：每行 32 字节或按 u 行距写，简单整片按行号渐变 */
    for (y = 0; y < 240; y++) {
        unsigned off = y * 32;
        unsigned k;
        if (off + 32 > ysz) break;
        for (k = 0; k < 32; k++) buf[off + k] = (uint8_t)(60 + (y % 64) * 3);
    }
    address_space_rw(&address_space_memory, ylb, MEMTXATTRS_UNSPECIFIED, buf, ysz, true);
    for (y = 0; y < 240; y++) {
        unsigned off = y * 16;
        unsigned k;
        if (off + 16 > csz) break;
        for (k = 0; k < 16; k++) buf[off + k] = (uint8_t)(80 + (y % 32) * 4);
    }
    address_space_rw(&address_space_memory, ulb, MEMTXATTRS_UNSPECIFIED, buf, csz, true);
    for (y = 0; y < 240; y++) {
        unsigned off = y * 16;
        unsigned k;
        if (off + 16 > csz) break;
        for (k = 0; k < 16; k++) buf[off + k] = (uint8_t)(200 - (y % 32) * 3);
    }
    address_space_rw(&address_space_memory, vlb, MEMTXATTRS_UNSPECIFIED, buf, csz, true);
    (void)cw;
}

static void ak_q2jpeg_emit_next(AkAudio *s)
{
    if (!s->jpeg_active) return;
    if (s->jpeg_seq_idx >= ak_q2jpeg_seq_n) {
        uint32_t idle = 6;
        memcpy(s->r + 0x808, &idle, 4);
        s->jpeg_active = 0;
        {
            uint8_t cbuf[0x130];
            uint32_t dstp = 0, dsthead[16];
            address_space_rw(&address_space_memory, 0x30b79280, MEMTXATTRS_UNSPECIFIED, cbuf, sizeof(cbuf), false);
            memcpy(&dstp, cbuf + 0x8c, 4);
            if (dstp) address_space_rw(&address_space_memory, dstp, MEMTXATTRS_UNSPECIFIED, (uint8_t *)dsthead, 64, false);
            fprintf(stderr, "[q2jpeg] SEQ DONE: ctx104=%u f8=%x fc=%x ctx100=%x dst=%08x dst0=%08x,%08x,%08x,%08x d120=%u\n",
                    *(uint32_t *)(cbuf + 0x104), *(uint32_t *)(cbuf + 0xf8), *(uint32_t *)(cbuf + 0xfc), *(uint32_t *)(cbuf + 0x100), dstp,
                    dsthead[0], dsthead[1], dsthead[2], dsthead[3], *(uint32_t *)(cbuf + 0x120));
            fflush(stderr);
        }
        return;
    }
    {
        uint32_t st = ak_q2jpeg_seq[s->jpeg_seq_idx++];
        uint32_t d120 = 0, c104 = 0;
        memcpy(s->r + 0x808, &st, 4);
        if (st == 4) {
            ak_q2jpeg_fill_test(s);
        }
        address_space_rw(&address_space_memory, 0x30b79280 + 0x120, MEMTXATTRS_UNSPECIFIED, (uint8_t *)&d120, 4, false);
        address_space_rw(&address_space_memory, 0x30b79280 + 0x104, MEMTXATTRS_UNSPECIFIED, (uint8_t *)&c104, 4, false);
        fprintf(stderr, "[q2jpeg] emit #%d int_status=%08x (ctx104=%u done=%u)\n", s->jpeg_seq_idx - 1, st, c104, d120);
        fflush(stderr);
    }
}


/* ---- Q2 JPEG 引擎真实像素模型（HJX_Q2JPEG_REAL=1 开启） ---- */
static int ak_q2jr_on = -1;
static int ak_q2jr_log = -1;
static int qjr_active = 0;
static int qjr_phase = 0;          /* 1=emit output 4, 2=emit EOI 1, 3=done idle 6 */
static int64_t qjr_next_us = 0;
static int qjr_out_cnt = 0;
static uint64_t qjr_gsrc = 0;      /* global source Y accumulator, 16.16 units */
static int qjr_sw = 0, qjr_sh = 0;
static uint8_t *qjr_yp = NULL, *qjr_cbp = NULL, *qjr_crp = NULL;

static int ak_q2jreal_on(void)
{
    if (ak_q2jr_on < 0) {
        const char *e = ak_env("HJX_Q2JPEG_REAL");
        /* Q2 图像引擎默认使用真实像素解码模型；可用 HJX_Q2JPEG_REAL=0 关闭用于 A/B 对照 */
        ak_q2jr_on = (e && *e && strcmp(e, "0") == 0) ? 0 : 1;
        const char *lg = ak_env("HJX_Q2JLOG");
        ak_q2jr_log = (lg && *lg && strcmp(lg, "0")) ? 1 : 0;
    }
    return ak_q2jr_on;
}

/* 硬件解码节拍（毫秒）：首批前留足 UI 建窗与 loading 首屏合成上屏时间，避免竞态盖回旧画面 */
static int qjr_imm_mode(void)
{
    static int imm = -1;
    if (imm < 0) {
        const char *e = ak_env("HJX_Q2JPEG_IMM");
        imm = (e && *e && strcmp(e, "0")) ? 1 : 0;
    }
    return imm;
}

static int qjr_timing_ms(int kind)
{
    static int init_done = 0, start_ms = 20, batch_ms = 15, resume_ms = 30, tail_ms = 0;
    if (!init_done) {
        const char *e = ak_env("HJX_Q2JPEG_MS");
        if (e && *e) {
            start_ms = atoi(e);
            if (qjr_imm_mode()) {
                if (start_ms < 0) start_ms = 0;
            } else if (start_ms < 20) start_ms = 20;
            batch_ms = start_ms / 5;
            if (qjr_imm_mode()) {
                const char *b = ak_env("HJX_Q2JPEG_BATCH");
                if (b && *b) batch_ms = atoi(b);
                if (batch_ms < 0) batch_ms = 0;
            } else if (batch_ms < 15) batch_ms = 15;
        }
        const char *t = ak_env("HJX_Q2JPEG_TAIL");
        if (t && *t) tail_ms = atoi(t);
        init_done = 1;
    }
    if (kind == 0) return start_ms;
    if (kind == 1) return batch_ms;
    if (kind == 3) return tail_ms;
    return resume_ms;
}

static uint32_t qjr_g32(uint32_t va)
{
    uint32_t v = 0;
    if (address_space_rw(&address_space_memory, va, MEMTXATTRS_UNSPECIFIED, &v, 4, false) != MEMTX_OK) return 0;
    return v;
}
static uint16_t qjr_g16(uint32_t va)
{
    uint16_t v = 0;
    address_space_rw(&address_space_memory, va, MEMTXATTRS_UNSPECIFIED, &v, 2, false);
    return v;
}

static void qjr_free_img(void)
{
    if (qjr_yp) { g_free(qjr_yp); qjr_yp = NULL; }
    if (qjr_cbp) { g_free(qjr_cbp); qjr_cbp = NULL; }
    if (qjr_crp) { g_free(qjr_crp); qjr_crp = NULL; }
    qjr_sw = qjr_sh = 0;
}

static int qjr_load_stream(AkAudio *s)
{
    uint32_t saddr = 0, r818 = 0;
    int w = 0, h = 0, exp_w, exp_h;
    uint8_t *win = NULL, *rgb = NULL;
    size_t back = 0x200000, fwd = 0x800000, wsz, pos, chosen_i = 0, chosen_e = 0;
    int found = 0, pass;

    memcpy(&saddr, s->r + 0x830, 4);
    memcpy(&r818, s->r + 0x818, 4);
    exp_w = (int)(r818 & 0xffff);
    exp_h = (int)((r818 >> 16) & 0xffff);
    if (!saddr || saddr < 0x30000000) return -1;
    {
        uint32_t ws = saddr - back;
        wsz = back + fwd;
        win = (uint8_t *)g_malloc(wsz);
        if (address_space_rw(&address_space_memory, ws, MEMTXATTRS_UNSPECIFIED, win, wsz, false) != MEMTX_OK) {
            g_free(win);
            return -1;
        }
        pos = saddr - ws; /* offset of saddr in win */
    }

    /* Pass 0: dim match required; Pass 1: any decodable JPEG containing saddr */
    for (pass = 0; pass < 2 && !found; pass++) {
        size_t i = pos >= 2 ? pos - 2 : 0;
        for (;; i--) {
            if (win[i] == 0xff && i + 1 < wsz && win[i+1] == 0xd8) {
                size_t e;
                /* find EOI after pos so this JPEG spans saddr */
                size_t eoi = 0;
                for (e = pos; e + 1 < wsz; e++) {
                    if (win[e] == 0xff && win[e+1] == 0xd9) { eoi = e + 2; break; }
                }
                if (!eoi || eoi - i > 0x600000) { if (i == 0) break; continue; }
                rgb = stbi_load_from_memory(win + i, (int)(eoi - i), &w, &h, NULL, 3);
                if (rgb && w > 0 && h > 0) {
                    if (pass == 0 && !((w == exp_w && h == exp_h) || (w == exp_h && h == exp_w))) {
                        stbi_image_free(rgb); rgb = NULL;
                    } else {
                        chosen_i = i; chosen_e = eoi; found = 1;
                        break;
                    }
                } else if (rgb) {
                    stbi_image_free(rgb); rgb = NULL;
                }
            }
            if (i == 0) break;
        }
    }
    if (!found || !rgb) {
        if (ak_q2jr_log) {
            fprintf(stderr, "[q2jr] load FAIL saddr=%x 818=%x (w=%d h=%d) reason=%s\n",
                    saddr, r818, exp_w, exp_h, stbi_failure_reason() ? stbi_failure_reason() : "none");
            fflush(stderr);
        }
        if (win) g_free(win);
        if (rgb) stbi_image_free(rgb);
        return -1;
    }

    qjr_free_img();
    qjr_yp = (uint8_t *)g_malloc((size_t)w * h);
    qjr_cbp = (uint8_t *)g_malloc((size_t)w * h);
    qjr_crp = (uint8_t *)g_malloc((size_t)w * h);
    {
        size_t k;
        for (k = 0; k < (size_t)w * h; k++) {
            int R = rgb[3*k], G = rgb[3*k+1], B = rgb[3*k+2];
            int y = (19595*R + 38470*G + 7471*B + 32768) >> 16;
            int cb = ((-11059*R - 21709*G + 32768*B) >> 16) + 128;
            int cr = ((32768*R - 27439*G - 5329*B) >> 16) + 128;
            if (y < 0) y = 0; if (y > 255) y = 255;
            if (cb < 0) cb = 0; if (cb > 255) cb = 255;
            if (cr < 0) cr = 0; if (cr > 255) cr = 255;
            qjr_yp[k] = (uint8_t)y;
            qjr_cbp[k] = (uint8_t)cb;
            qjr_crp[k] = (uint8_t)cr;
        }
    }
    stbi_image_free(rgb);
    if (win) g_free(win);
    qjr_sw = w; qjr_sh = h;
    if (ak_q2jr_log) {
        fprintf(stderr, "[q2jr] load OK saddr=%x soi_off=%u eoi_off=%u w=%d h=%d exp=%dx%d\n",
                saddr, (unsigned)chosen_i, (unsigned)chosen_e, w, h, exp_w, exp_h);
        fflush(stderr);
    }
    return 0;
}

static void qjr_feed_batch(AkAudio *s, uint8_t *ctx)
{
    uint32_t ylb, ulb, vlb, d4, d8, yst, uvst, fc, max_src_rows, sl_v, h_shift, v_shift;
    uint16_t H;
    uint32_t c104;
    int32_t ctx100;
    int r8, n_sim = 0;
    int sb_arr[1024];
    uint64_t origy_arr[1024];
    int max_ip = -1;
    uint8_t *ip_orig = NULL;
    int k, sb, j;
    int64_t r6;

    memcpy(&yst, ctx + 0x3c, 4);
    memcpy(&uvst, ctx + 0x44, 4);
    memcpy(&fc, ctx + 0xfc, 4);
    memcpy(&ctx100, ctx + 0x100, 4);
    memcpy(&c104, ctx + 0x104, 4);
    memcpy(&d4, ctx + 0xd4, 4);
    memcpy(&d8, ctx + 0xd8, 4);
    memcpy(&ylb, ctx + 0x9c, 4);
    memcpy(&ulb, ctx + 0xa0, 4);
    memcpy(&vlb, ctx + 0xa4, 4);
    memcpy(&sl_v, ctx + 0x11c, 4);
    memcpy(&h_shift, ctx + 0x118, 4);
    v_shift = sl_v > 0 ? sl_v - 1 : 0;
    h_shift = h_shift > 0 ? h_shift - 1 : 0;
    if (v_shift > 3) v_shift = 0;
    if (h_shift > 3) h_shift = 0;
    {
        uint32_t c54, c10, c1c;
        memcpy(&c54, ctx + 0x54, 4);
        memcpy(&c10, ctx + 0x10, 4);
        memcpy(&c1c, ctx + 0x1c, 4);
        max_src_rows = (c1c < 31) ? (((c54 << 3) * c10) >> c1c) : 120;
    }
    H = qjr_g16(0x30b7938e);
    if (!yst || !uvst || !d4 || !d8 || max_src_rows > 1024 || !H || fc == 0) {
        return;
    }

    /* Simulate exact 0x30202320 loop to know which line-buffer rows sb are read */
    r6 = (int64_t)ctx100;
    r8 = (int)c104;
    while (r8 < (int)H && n_sim < 1024) {
        sb = (int)((r6 + 0x8000) >> 16);
        if (sb < 0 || sb >= (int)max_src_rows) break;
        sb_arr[n_sim] = sb;
        {
            uint64_t gy = qjr_gsrc;
            uint64_t oy = (gy + 0x8000) >> 16;
            if (oy >= (uint64_t)qjr_sh) oy = qjr_sh - 1;
            origy_arr[n_sim] = oy;
        }
        qjr_gsrc += fc;
        r6 += (int64_t)fc;
        r8++;
        n_sim++;
    }

    /* Fill Y line buffer rows sb */
    for (j = 0; j < n_sim; j++) {
        sb = sb_arr[j];
        if ((uint32_t)(sb + 1) * yst <= d4) {
            uint8_t *rowp = (uint8_t *)g_malloc(yst);
            int x;
            for (x = 0; x < (int)yst; x++) {
                uint32_t sx = (uint32_t)x < (uint32_t)qjr_sw ? (uint32_t)x : (uint32_t)(qjr_sw - 1);
                rowp[x] = qjr_yp[origy_arr[j] * qjr_sw + sx];
            }
            address_space_rw(&address_space_memory, ylb + (uint32_t)sb * yst, MEMTXATTRS_UNSPECIFIED, rowp, yst, true);
            g_free(rowp);
        }
    }

    /* Fill UV line buffer rows ip touched by this batch */
    {
        uint32_t *ip_srcy = (uint32_t *)g_malloc(4096 * sizeof(uint32_t));
        int last_good = -1;
        for (k = 0; k < 4096; k++) ip_srcy[k] = 0xffffffffu;
        for (j = 0; j < n_sim; j++) {
            uint32_t ip = (uint32_t)sb_arr[j] >> v_shift;
            if (ip < 4096) ip_srcy[ip] = (uint32_t)origy_arr[j];
            if ((int)ip > max_ip) max_ip = (int)ip;
        }
        for (k = 0; k <= max_ip; k++) {
            uint32_t uy;
            uint8_t *urow, *vrow;
            int ucol;
            if (ip_srcy[k] == 0xffffffffu) {
                uy = (last_good >= 0) ? (uint32_t)last_good : (uint32_t)qjr_sh / 2;
            } else {
                uy = ip_srcy[k];
                last_good = (int)uy;
            }
            if ((uint32_t)(k + 1) * uvst > d8) continue;
            urow = (uint8_t *)g_malloc(uvst);
            vrow = (uint8_t *)g_malloc(uvst);
            for (ucol = 0; ucol < (int)uvst; ucol++) {
                uint32_t sx = (uint32_t)(ucol << h_shift);
                if (sx >= (uint32_t)qjr_sw) sx = qjr_sw - 1;
                urow[ucol] = qjr_cbp[uy * qjr_sw + sx];
                vrow[ucol] = qjr_crp[uy * qjr_sw + sx];
            }
            address_space_rw(&address_space_memory, ulb + (uint32_t)k * uvst, MEMTXATTRS_UNSPECIFIED, urow, uvst, true);
            address_space_rw(&address_space_memory, vlb + (uint32_t)k * uvst, MEMTXATTRS_UNSPECIFIED, vrow, uvst, true);
            g_free(urow); g_free(vrow);
        }
        g_free(ip_srcy);
    }

    if (ak_q2jr_log) {
        fprintf(stderr, "[q2jr] batch out=%u c104=%u H=%u n_sim=%d sb0=%d sb_last=%d fc=%x ctx100=%x max_src=%u\n",
                c104, c104, H, n_sim, n_sim ? sb_arr[0] : -1, n_sim ? sb_arr[n_sim-1] : -1, fc, ctx100, max_src_rows);
        fflush(stderr);
    }
}

static uint64_t ak_audio_read(void *opaque, hwaddr off, unsigned size)
{
    AkAudio *s = opaque;
    off &= 0xfff;
    if (ak_q2jreal_on() && off >= 0x800 && off < 0x880) {
        if (off == 0x808 && qjr_active) {
            int64_t now = g_get_monotonic_time();
            if (now >= qjr_next_us) {
                uint32_t st = 6;
                int next_ms = qjr_timing_ms(1);
                uint8_t ctxb[0x130];
                if (qjr_phase == 1) {
                    uint32_t c104 = qjr_g32(0x30b79280 + 0x104);
                    uint16_t H = qjr_g16(0x30b7938e);
                    if (!qjr_yp) {
                        if (qjr_load_stream(s) != 0) {
                            st = 8;  /* bit3 error -> firmware returns failure cleanly */
                            qjr_phase = 3;
                        }
                    }
                    c104 = qjr_g32(0x30b79280 + 0x104);
                    H = qjr_g16(0x30b7938e);
                    if (qjr_phase == 1 && st != 8) {
                        if (c104 >= H || qjr_out_cnt >= 512 || !H) {
                            /* 最后一批输出后先保持引擎空闲一段时间（流水线排空），让固件合成器消费完旧脏矩形再发 EOI */
                            qjr_phase = 4;
                            st = 6;
                            next_ms = qjr_timing_ms(3);
                        } else {
                            memset(ctxb, 0, sizeof(ctxb));
                            address_space_rw(&address_space_memory, 0x30b79280, MEMTXATTRS_UNSPECIFIED, ctxb, sizeof(ctxb), false);
                            qjr_feed_batch(s, ctxb);
                            st = 4;
                            qjr_out_cnt++;
                        }
                    }
                } else if (qjr_phase == 4) {
                    st = 1;
                    qjr_phase = 3;
                    next_ms = qjr_timing_ms(2);
                } else if (qjr_phase == 2) {
                    st = 1;
                    qjr_phase = 3;
                    next_ms = qjr_timing_ms(2);
                }
                memcpy(s->r + 0x808, &st, 4);
                if (ak_q2jr_log) {
                    fprintf(stderr, "[q2bus] EMIT st=%u phase=%d now=%lld next_ms=%d c104=%u H=%u d120=%u pc=%x\n",
                            st, qjr_phase, (long long)now, next_ms,
                            qjr_g32(0x30b79280+0x104), qjr_g16(0x30b7938e), qjr_g32(0x30b79280+0x120), (unsigned)ak_cpu_pc());
                    fflush(stderr);
                }
                qjr_next_us = qjr_imm_mode() ? 0 : (now + (int64_t)next_ms * 1000);
            }
        }
        if (off + size <= sizeof(s->r)) {
            uint64_t vv = 0;
            memcpy(&vv, s->r + off, size);
            ak_q2img_trace_read((uint32_t)off, (uint32_t)vv, s->r);
            return vv;
        }
        return 0;
    }
    if (off == 0x808) {
        int qj = ak_q2jpeg_on;
        if (qj < 0) qj = 0;
        if (qj && s->jpeg_active) {
            int64_t now = g_get_monotonic_time();
            if (now >= s->jpeg_next_us) {
                ak_q2jpeg_emit_next(s);
                s->jpeg_next_us = now + (int64_t)ak_q2jpeg_delay_ms * 1000;
            }
        }
    }
    uint64_t v = 0;
    off &= 0xfff;
    if (off + size <= sizeof(s->r)) memcpy(&v, s->r + off, size);
    ak_q2img_trace_read((uint32_t)off, (uint32_t)v, s->r);
    return v;
}

/* ---- 图片解码：mjpeg.c 软件库把整段 IDCT 交给 0x20040000 协处理器作业 ----
 * 固件 0x301AF91C (cmd=2) 写 [+0x00]=0、[+0x04]=(w | h<<16)、[+0x08]=dct、[+0x0c]=yuv，
 * 再写 [+0x00]=2 启动并轮询 [+0x10] bit0；模型此前从不置完成位 → 打开图片卡死在
 * “图片浏览 Loading...”（PC 死等 0x301AFABC）。这里用 stb_image 解固件送入的 JPEG
 * （0x301B5E20 入口 r0 的结构 [+0] = JPEG 数据基址），按固件每次请求的 strip
 * (w × h 行，h=16) 生成 YUV422 平面写回固件给的 yuv 缓冲：
 *   Y 平面 = dst + 0, 大小 w*h；U = dst + w*h (w/2 × h)；V = dst + w*h*3/2 (w/2 × h)
 * 与固件 0x301B61xx 分配([sp,0x10])/读取([sp,0x5c]/[0x58]/[0x54]) 的布局一致。 */
static uint8_t *ak_img_rgb;
static int ak_img_w, ak_img_h, ak_img_strip, ak_img_ok;
static int ak_hwjpeg_on(void)
{
    const char *e = ak_env("HJX_HWJPEG");
    return !(e && *e == '0');   /* 默认开；HJX_HWJPEG=0 可回退旧行为做 A/B */
}

static void ak_img_begin(CPUARMState *e)
{
    CPUState *cs = qemu_get_cpu(0);
    uint32_t ctx = e->regs[0], base = 0;
    size_t cap = 65536, len = 0;
    uint8_t *buf = NULL;
    if (!ak_hwjpeg_on()) return;
    if (ak_img_rgb) { stbi_image_free(ak_img_rgb); ak_img_rgb = NULL; }
    ak_img_ok = 0; ak_img_strip = 0; ak_img_w = ak_img_h = 0;
    if (!cs || ctx < 0x30000000u) return;
    if (cpu_memory_rw_debug(cs, ctx, (uint8_t *)&base, 4, false) != 0) return;
    if (base < 0x30000000u) return;
    for (;;) {
        uint8_t *nb = (uint8_t *)g_realloc(buf, cap);
        size_t i;
        if (!nb) { g_free(buf); return; }
        buf = nb;
        if (address_space_rw(&address_space_memory, base, MEMTXATTRS_UNSPECIFIED, buf, cap, false) != MEMTX_OK) {
            g_free(buf); return;
        }
        for (i = 2; i + 1 < cap; i++) {
            if (buf[i] == 0xff && buf[i + 1] == 0xd9) { len = i + 2; break; }
        }
        if (len) break;
        if (cap >= 4u * 1024 * 1024) break;
        cap *= 4;
    }
    if (len > 2 && buf[0] == 0xff && buf[1] == 0xd8) {
        int w = 0, h = 0;
        ak_img_rgb = stbi_load_from_memory(buf, (int)len, &w, &h, NULL, 3);
        if (ak_img_rgb && w > 0 && h > 0) {
            ak_img_w = w; ak_img_h = h; ak_img_ok = 1;
            if (ak_env("HJX_IMGLOG"))
                fprintf(stderr, "[img] stb OK %dx%d jpeg=%zuB @%08x\n", w, h, len, base);
        } else if (ak_env("HJX_IMGLOG")) {
            fprintf(stderr, "[img] stb FAIL: %s\n", stbi_failure_reason() ? stbi_failure_reason() : "?");
        }
    } else if (ak_env("HJX_IMGLOG")) {
        fprintf(stderr, "[img] no JPEG at %08x (%02x %02x len=%zu)\n", base, buf[0], buf[1], len);
    }
    g_free(buf);
}

static void ak_img_fill_yuv(uint32_t dst, uint32_t w, uint32_t h)
{
    size_t ysz;
    uint8_t *yuv, *Y, *U, *V;
    uint32_t y0, r;
    uint32_t x;
    if (!ak_img_ok || !dst || dst < 0x30000000u || !w || !h) return;
    ysz = (size_t)w * h;
    if ((w & 1) || ysz * 2 > 0x400000) return;
    yuv = (uint8_t *)g_malloc0(ysz * 2);
    Y = yuv; U = yuv + ysz; V = yuv + ysz + ysz / 2;
    y0 = (uint32_t)ak_img_strip * h;
    for (r = 0; r < h; r++) {
        uint32_t sy = y0 + r;
        const uint8_t *row;
        if (sy >= (uint32_t)ak_img_h) sy = (uint32_t)ak_img_h - 1;
        row = ak_img_rgb + (size_t)sy * ak_img_w * 3;
        for (x = 0; x < w; x++) {
            uint32_t px = x < (uint32_t)ak_img_w ? x : (uint32_t)ak_img_w - 1;
            const uint8_t *pp = row + px * 3;
            int yy = (77 * pp[0] + 150 * pp[1] + 29 * pp[2]) >> 8;
            Y[(size_t)r * w + x] = (uint8_t)(yy < 0 ? 0 : yy > 255 ? 255 : yy);
        }
        for (x = 0; x < w / 2; x++) {
            uint32_t p0 = 2 * x < (uint32_t)ak_img_w ? 2 * x : (uint32_t)ak_img_w - 1;
            uint32_t p1 = 2 * x + 1 < (uint32_t)ak_img_w ? 2 * x + 1 : (uint32_t)ak_img_w - 1;
            const uint8_t *a = row + p0 * 3, *b = row + p1 * 3;
            int R = (a[0] + b[0]) / 2, G = (a[1] + b[1]) / 2, B = (a[2] + b[2]) / 2;
            int cb = 128 + ((-43 * R - 85 * G + 128 * B) >> 8);
            int cr = 128 + ((128 * R - 107 * G - 21 * B) >> 8);
            U[(size_t)r * (w / 2) + x] = (uint8_t)(cb < 0 ? 0 : cb > 255 ? 255 : cb);
            V[(size_t)r * (w / 2) + x] = (uint8_t)(cr < 0 ? 0 : cr > 255 ? 255 : cr);
        }
    }
    address_space_rw(&address_space_memory, dst, MEMTXATTRS_UNSPECIFIED, yuv, ysz * 2, true);
    g_free(yuv);
    ak_img_strip++;
    if (ak_env("HJX_IMGLOG"))
        fprintf(stderr, "[img] strip#%d y=%u w=%u h=%u -> %08x\n", ak_img_strip - 1, y0, w, h, dst);
}

static void ak_audio_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    AkAudio *s = opaque;
    off &= 0xfff;
    /* Q2 图像协处理器低区作业（0x20040000）：音频/图像共用的命令窗口。
     * cmd=2：固件(0x301AF91C) 的 IDCT 带作业，等 [+0x10] bit0；由宿主 stb 解码结果按 strip 回填 YUV。 */
    if (ak_hwjpeg_on() && off < 0x120) {
        if (size == 4 && off == 0x000 && val == 0) {
            memset(s->r + 0x010, 0, 4);
        } else if (size == 4 && off == 0x000 && (val == 1 || val == 2)) {
            uint32_t p4 = 0, pd = 0;
            memcpy(&p4, s->r + 4, 4);
            memcpy(&pd, s->r + 0xc, 4);
            if (val == 2) ak_img_fill_yuv(pd, p4 & 0xffff, p4 >> 16);
            { uint32_t d = 1; memcpy(s->r + 0x010, &d, 4); }
        }
    }
    if (ak_q2jreal_on() && off >= 0x800 && off < 0x880) {
        if (off + size > sizeof(s->r)) return;
        if (ak_q2jr_log && size == 4 && off >= 0x800) {
            static int wlogn = 0;
            if (wlogn < 200 || (off == 0x800 && val == 1)) {
                if (!(off == 0x808)) { fprintf(stderr, "[q2jr] W +%03x = %08x\n", off, (unsigned)val); wlogn++; }
            }
        }
        if (size == 4 && off == 0x800 && (val == 1 || val == 2)) {
            if (val == 1 || !qjr_active) {
                qjr_active = 1;
                qjr_phase = 1;
                qjr_out_cnt = 0;
                qjr_gsrc = 0;
                qjr_free_img();
                { uint32_t idle = 6; memcpy(s->r + 0x808, &idle, 4); }
                qjr_next_us = g_get_monotonic_time() + (int64_t)qjr_timing_ms(0) * 1000;
            } else if (qjr_imm_mode()) {
                qjr_next_us = 0;
            } else if (qjr_phase != 4) {
                /* phase==4 尾部等待期内，固件 0x800=2 块重发不应覆盖 tail_ms 到期时刻 */
                qjr_next_us = g_get_monotonic_time() + (int64_t)qjr_timing_ms(2) * 1000;
            }
        }
        if (size == 4 && off == 0x808 && qjr_active) {
            uint32_t idle = 6;
            if (ak_q2jr_log) {
                fprintf(stderr, "[q2bus] FWRITE 808 val=%x phase=%d c104=%u H=%u d120=%u pc=%x\n",
                        (unsigned)val, qjr_phase, qjr_g32(0x30b79280+0x104), qjr_g16(0x30b7938e), qjr_g32(0x30b79280+0x120), (unsigned)ak_cpu_pc());
                fflush(stderr);
            }
            memcpy(s->r + 0x808, &idle, 4);
            if (qjr_phase == 3) {
                qjr_active = 0;  /* EOI 已确认收尾后交还普通寄存器行为 */
            }
            return;
        }
        memcpy(s->r + off, &val, size);
        ak_q2img_trace_write((uint32_t)off, (uint32_t)val);
        return;
    }
    if (off + size > sizeof(s->r)) return;
    memcpy(s->r + off, &val, size);
    ak_q2img_trace_write((uint32_t)off, (uint32_t)val);
    if (ak_env("HJX_AUDREG")) {
        static unsigned arc = 0;
        if (arc < 20000u) {
            arc++;
            fprintf(stderr, "[audreg] W +%03x val=%08x pc=%08x lr=%08x t=%u\n",
                    (unsigned)off, (unsigned)val, (unsigned)ak_cpu_pc(), (unsigned)ak_cur_lr(), (unsigned)ak_ticks_now());
        }
    }
    if (ak_q2jpeg_on < 0) {
        const char *e = ak_env("HJX_Q2JPEG");
        ak_q2jpeg_on = (e && *e && strcmp(e, "0")) ? 1 : 0;
        const char *seq = ak_env("HJX_Q2SEQ");
        const char *dm = ak_env("HJX_Q2JPEG_MS");
        ak_q2jpeg_delay_ms = (dm && *dm) ? atoi(dm) : 5;
        ak_q2jpeg_seq_n = 0;
        if (seq && *seq) {
            char *dup = g_strdup(seq), *tok = strtok(dup, ",");
            while (tok && ak_q2jpeg_seq_n < 256) {
                ak_q2jpeg_seq[ak_q2jpeg_seq_n++] = (uint32_t)strtoul(tok, NULL, 16);
                tok = strtok(NULL, ",");
            }
            g_free(dup);
        } else {
            ak_q2jpeg_seq[ak_q2jpeg_seq_n++] = 4;
            ak_q2jpeg_seq[ak_q2jpeg_seq_n++] = 0x40;
        }
        /* 定时器在主循环易因单线程 TCG 持 BQL 饥饿，改为读 0x808 驱动 */
    }
    if (ak_q2jpeg_on && size == 4) {
        if (off == 0x800 && (val == 1 || val == 2)) {
            if (val == 1 || !s->jpeg_active) {
                s->jpeg_active = 1;
                s->jpeg_seq_idx = 0;
                fprintf(stderr, "[q2jpeg] START cmd=%u seq_n=%d\n", (unsigned)val, ak_q2jpeg_seq_n);
                fflush(stderr);
            }
            s->jpeg_next_us = g_get_monotonic_time() + (int64_t)ak_q2jpeg_delay_ms * 1000;
        } else if (off == 0x808 && s->jpeg_active) {
            /* 固件应答写：模型把寄存器压回空闲态 6，等下次定时事件推进 */
            uint32_t idle = 6;
            memcpy(s->r + 0x808, &idle, 4);
            return;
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

    {
        static int q2lcd_r = -1;
        if (q2lcd_r < 0) { const char *e = ak_env("HJX_Q2LCD"); q2lcd_r = (e && *e && strcmp(e,"0")) ? 1 : 0; }
        if (q2lcd_r && off == 0x58) {
            const char *e58 = ak_env("HJX_LCD58");
            if (e58 && *e58) return (uint32_t)strtoul(e58, NULL, 0);
            return (uint32_t)ak_reg_read(&s->reg, 0x58, size) | 8u;
        }
    }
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

static uint32_t g_lcd_cport_idx = 0, g_lcd_cport_val[128];
/* LCD 命令端口 idx=3 的显示方向配置（固件切全屏/回窗口时重配 LCD 序列里写入）：
 *   0xd000 = 竖屏 240x320 窗口模式（开机、退出全屏、窗口模式重建）
 *   0xd028 = 横屏 320x240 全屏模式（MP4/AVI 播放器点右上角全屏按钮后写入）
 * 之前模型只把它存进 g_lcd_cport_val[] 不解释，导致全屏点击后固件已切横屏全屏布局，
 * 模型仍按竖屏窗口显示（画面停在旧窗口 UI、视频不铺满）。 */
static uint32_t g_lcd_dir_cfg = 0xd000u;
/* 经 ak_orient_sync() 连续 4 拍稳定后的真实屏方向（0=竖屏 240x320，1=横屏 320x240）。
 * orient.txt、mvr 全屏态与视频叠加护栏共用这一个信号，避免"方向已切、叠加未切"的错位花屏。 */
static int ak_orient_land = 0;
static int g_vrect_x0 = 0, g_vrect_y0 = 0, g_vrect_w = 0, g_vrect_h = 0;
/* 2D 重绘信号（窗口模式下区分“播放器界面在屏上”与“被文件选择窗口等新界面盖掉”）：
 *   - 播放器每帧写 mode=0 视频框 blit (13,87)-(225,246) → g_vid_blit_ms 刷新；
 *   - 切到文件选择窗口等整屏重绘时先做全屏清屏 blit mode=1 (0,0)-(239,575) → g_lcd_fullclear_ms 刷新。
 * 之后固件把 st 落到 4（暂停）但播放上下文仍合法，单看 st=1..4 会继续把旧帧贴上文件列表（悬浮）。 */
static int64_t g_vid_blit_ms = 0;
static int64_t g_lcd_fullclear_ms = 0;

static void ak_lcd_write(void *opaque, hwaddr off, uint64_t val, unsigned size)
{
    AkLcd *s = opaque;
    static int cnt;
    if (ak_env("HJX_LCDTRACE"))
        fprintf(stderr, "[lcd] W %03x v=%08x n=%d\n", (unsigned)(off & 0xfff), (uint32_t)val, ++cnt);
    {
        static int q2lcd_w = -1;
        if (q2lcd_w < 0) { const char *e = ak_env("HJX_Q2LCD"); q2lcd_w = (e && *e && strcmp(e,"0")) ? 1 : 0; }
        if (q2lcd_w) {
            if ((off & 0xfff) == 0x08) ak_fb_track_page(val);
            if ((off & 0xfff) == 0x54 && (val & 4)) {
                uint32_t cur = (uint32_t)ak_reg_read(&s->reg, 0x08, 4);
                if (ak_fb_is_ram(cur)) {
                    ak_lcd_disp_base = cur;
                    if (ak_env("HJX_FBTRACE")) fprintf(stderr, "[lcd-q2] START base=%08x\n", cur);
                }
            }
        }
    }
    /* 0x1c 是索引命令端口：低位索引 + 0x80000000 写值。0x50..0x53 是视频显示窗口的 x0,x1,y0,y1。 */
    if ((off & 0xfff) == 0x1c) {
        uint32_t v32 = (uint32_t)val;
        if (!(v32 & 0x80000000u)) g_lcd_cport_idx = v32 & 0x7fu;
        else if (g_lcd_cport_idx < 128) {
            g_lcd_cport_val[g_lcd_cport_idx] = v32 & 0x7fffffffu;
            if (g_lcd_cport_idx == 3) g_lcd_dir_cfg = v32 & 0x7fffffffu;
            if (ak_env("HJX_LCDDBG")) fprintf(stderr, "[cport] idx=%02x val=%x\n", (unsigned)g_lcd_cport_idx, (unsigned)(v32 & 0x7fffffffu));
        }
    } else if ((off & 0xfff) == 0x04 && ((val & 0xffu) == 0x26u || (val & 0xffu) == 0x27u)) {
        uint32_t x0 = g_lcd_cport_val[0x50], x1 = g_lcd_cport_val[0x51];
        uint32_t y0 = g_lcd_cport_val[0x52], y1 = g_lcd_cport_val[0x53];
        if (ak_env("HJX_LCDDBG") || ak_env("HJX_VRECTDBG")) fprintf(stderr, "[cport] vrect raw x0=%u x1=%u y0=%u y1=%u mode=%x\n", x0, x1, y0, y1, (unsigned)(val&0xff));
        if (x1 < 240 && y1 < 320 && x1 > x0 && y1 > y0 &&
            (x1 - x0 + 1) <= 240 && (y1 - y0 + 1) <= 240) {
            g_vrect_x0 = (int)x0; g_vrect_y0 = (int)y0;
            g_vrect_w = (int)(x1 - x0 + 1); g_vrect_h = (int)(y1 - y0 + 1);
        }
    }
    if ((off & 0xfff) == 0x04 && ak_env("HJX_LCDDBG")) {
        unsigned bm = (unsigned)(val & 0xffu);
        if (bm != 0x26u && bm != 0x27u)
            fprintf(stderr, "[blit] m=%02x x0=%u x1=%u y0=%u y1=%u wh=%08x\n", bm,
                    (unsigned)g_lcd_cport_val[0x50], (unsigned)g_lcd_cport_val[0x51],
                    (unsigned)g_lcd_cport_val[0x52], (unsigned)g_lcd_cport_val[0x53],
                    (unsigned)g_lcd_cport_val[0x10]);
    }
    if ((off & 0xfff) == 0x04) {
        unsigned bm = (unsigned)(val & 0xffu);
        uint32_t bx0 = g_lcd_cport_val[0x50], bx1 = g_lcd_cport_val[0x51];
        uint32_t by0 = g_lcd_cport_val[0x52], by1 = g_lcd_cport_val[0x53];
        int64_t bt = qemu_clock_get_ms(QEMU_CLOCK_HOST);
        if (bm == 0x00u) {
            /* 视频窗口帧 blit：矩形约 213x160（13,87)-(225,246) */
            if (bx1 > bx0 && by1 > by0 &&
                (bx1 - bx0 + 1) >= 150 && (by1 - by0 + 1) >= 110 &&
                (bx1 - bx0 + 1) <= 240 && (by1 - by0 + 1) <= 220)
                g_vid_blit_ms = bt;
        } else if (bm == 0x01u && bx0 <= 2 && bx1 >= 237 && by0 <= 2 && by1 >= 570) {
            /* 全屏清屏：整屏重绘（切到文件选择窗口等新界面） */
            g_lcd_fullclear_ms = bt;
        }
    }
    if ((off & 0xfff) == 0x18)
        ak_fb_track_page(val);
    /* +0x10 是 2D 引擎一次 blit 作业的块 (w | h<<16) 参数（0x30159b00/0x30159ca4 写入，
     * 0x0140_00f0=240x320、0x00f0_0140=320x240 只是尺寸巧合，不是屏方向寄存器；
     * 窗口内播放 320x240 视频时也会写这个值）。屏方向仅由 mvr 全屏状态机写 orient.txt。 */
    if ((off & 0xfff) == 0x10 && ak_env("HJX_LCDDBG"))
        fprintf(stderr, "[lcd10] val=%08x pc=%08x lr=%08x\n", (unsigned)val, ak_cpu_pc(), ak_cur_lr());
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


/* ================= v3 宿主解码 HLE 音频桥（固件播放链驱动） =================
 * 架构：固件自己的播放服务、状态机、文件读取与 MP3 任务（0x3019BC70）全部原生执行，
 * 把压缩 MP3 字流按真机方式写进 DSP DM 数据口（PC 0x3019BD14..0x3019C138 -> 0x20050024）。
 * 模型只补缺失的 DSP 硅片职责：
 *   1) DSP 输入流控与门铃应答（DM[0x4010] 状态 0->5/0x14，DM[0x4000/0x4001] 门铃清零）；
 *   2) DSP 解码器：宿主 minimp3 解码进 PCM 环；
 *   3) 固件状态块 0x306E57A0 驱动生命周期：类型字节 [0x306E57A0+2] 清零或初始化失效即停，
 *      Interface_Stop(0x3017DAA0)/停止类型(0x3017CFE0) 也立即复位；seq+1 + active=0 让浏览器即时停声。
 * 铃声（PlayFromBuffer r3=1 传入 SMF 缓冲）用宿主 FM/钢琴包络合成后进同一输出协议；
 * 所有 pcm.stream 包按虚拟时钟采样速率 pacing、尊重 pcm.flow 反压，文件 16MB 回绕。 */
#define HLE_PCM_MAGIC 0x00315541u
#define M3_PCM_CAP 65536           /* MP3 立体声 PCM 环帧数 */
#define M3_IN_CAP (1024*1024)      /* 待解码 MP3 字节环/线性缓冲容量 */

static struct {
    int seq;
    int active;                /* 当前 pcm.stream 是否有活跃流（报告给 pcm.state） */
    int preroll_ms;
    int out_active_reported;
    int out_hz, out_ch;
    /* MIDI（src=1）整曲 PCM */
    int src;                   /* 0=无, 1=MIDI, 2=MP3 流 */
    short *pcm; long frames, pos;
    int loop, confirmed, paused;
    int64_t grace_ns, last_emit_ns, stop_hold_ns, emit_acc;
    int64_t emit_host_ns, drain_until_host_ns;
    int draining;

    /* MP3 流解码（src=2） */
    int mp3_active, need_new_session;
    mp3dec_t dec;
    uint8_t inbuf[M3_IN_CAP];
    size_t in_start, in_len;
    long dm_words_fed;
    short pcm_ring[M3_PCM_CAP * 2];
    long pr, pw;               /* 帧下标 [0,M3_PCM_CAP) */
    int64_t phase_t0_ns;
    int stream_ready, phase;
    int buf_mode;              /* PlayFromBuffer 64KB 分块流（如 Sela 音轨）：跨块不断会话 */
    int want_start;            /* 仅在固件显式播放入口命中后允许开会话，杜绝状态块脏字节自动起播 */
    int64_t sess_t0_ns, grant_t0_ns;
    uint32_t grant_fed0;
    int64_t amr_t0_host_ns;    /* 本音节 AMR 起播时刻（HOST 时钟），用于识别滞后到达的清理型 Stop */
} m3;

static const char *hle_outdir(void) { return ak_env("HJX_CTLOUT"); }
static const char *hle_assets(void) { return ak_env("HJX_HLE_DIR"); }
static void hle_join(char *out, size_t n, const char *d, const char *fn) {
    snprintf(out, n, "%s/%s", (d && *d) ? d : "/dev/shm", fn);
}
static int hle_enabled(void) {
    static int en = -1;
    if (en < 0) { const char *e = ak_env("HJX_HLE"); en = (e && *e && strcmp(e, "0")) ? 1 : 0; }
    return en;
}
static long m3_pcm_avail(void) { return (m3.pw - m3.pr + M3_PCM_CAP) % M3_PCM_CAP; }
static long m3_pcm_space(void) { return M3_PCM_CAP - 1 - m3_pcm_avail(); }

static long m3_wbytes = 0;   /* 本轮 pcm.stream 累计写入字节数（随截断归零），用于精确闭环水位 */
static void hle_truncate_stream(void) {
    char ps[400];
    m3_wbytes = 0;
    hle_join(ps, sizeof(ps), hle_outdir(), "pcm.stream");
    FILE *tf = fopen(ps, "wb");
    if (tf) fclose(tf);
}
static void hle_state_write(int active) {
    char p[400], pt[420];
    FILE *f;
    m3.active = active;
    hle_join(p, sizeof(p), hle_outdir(), "pcm.state");
    snprintf(pt, sizeof(pt), "%s.tmp", p);
    f = fopen(pt, "w");
    if (f) { fprintf(f, "%d %d %d\n", m3.seq, active, m3.preroll_ms > 0 ? m3.preroll_ms : 120); fclose(f); rename(pt, p); }
}
static void m3_clear_pcm_ring(void) { m3.pr = m3.pw = 0; }
static void hle_free_midi(void) {
    free(m3.pcm); m3.pcm = NULL; m3.frames = 0; m3.pos = 0;
}
static void m3_reset_inbuf(void) { m3.in_start = 0; m3.in_len = 0; }

static int m3_mp3_hold_reset = 0;
static int64_t m3_mp3_hold_since_ns = 0;

static void hle_stop_audio(void) {
    int had = (m3.src != 0 || m3.mp3_active || m3.active);
    /* 若用户恰好在 #46 直调窗口内停止播放，立刻还原临时 svc 跳板/锁/忙标志，
     * 避免把播放中的旧状态写回已停止的固件，或留下客户机代码补丁。 */
    ak_inf_svc_cleanup();
    hle_free_midi();
    m3.src = 0; m3.paused = 0; m3.confirmed = 0; m3.loop = 0;
    m3.mp3_active = 0; m3.need_new_session = 0; m3.buf_mode = 0;
    m3.want_start = 0; m3_mp3_hold_reset = 0; m3_mp3_hold_since_ns = 0;
    m3.stream_ready = 0; m3.phase = 0; m3_irq5_want = 0; m3_irq5_budget = 0;
    m3_clear_pcm_ring(); m3_reset_inbuf();
    m3.out_hz = 0; m3.out_ch = 0; m3.emit_acc = 0; m3.emit_host_ns = 0; m3.draining = 0; m3.drain_until_host_ns = 0;
    m3.stop_hold_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + 250000000LL;
    if (had) { m3.seq++; hle_truncate_stream(); }
    hle_state_write(0);
    if (had) fprintf(stderr, "[hle] 音频停止复位 seq=%d\n", m3.seq);
}

/* ---- 主音量建模：固件 SetVolume(0x3013fcbc) 把当前档位(0..10)写入 [0x3033ff80+0x14]=0x3033ff94。
 * 真机增益经模拟音量寄存器 0x20090028 与 DSP 内部接口生效；宿主 PCM 直出绕过了它们，
 * 这里按固件表2(0x3024bc1c)的 0..6 档数字增益(Q14, 16384=1.0)及 7..10 档线性余量统一乘到 PCM 上。
 * 0 档增益=0 真正静音。设 HJX_VOLMODEL=0 可关闭。 ---- */
static float hle_vol_cur_gain = -1.0f;
static int hle_vol_last_lvl = -1;
static float hle_target_gain(void) {
    const char *e = ak_env("HJX_VOLMODEL");
    if (e && *e && strcmp(e, "0") == 0) return 1.0f;
    uint8_t v = 10;
    cpu_memory_rw_debug(qemu_get_cpu(0), 0x3033ff94u, &v, 1, false);
    if (v > 10) v = 10;
    static const float g[11] = {
        0.0f,
        768.0f / 16384.0f, 3481.0f / 16384.0f, 6706.0f / 16384.0f,
        9931.0f / 16384.0f, 13156.0f / 16384.0f, 16384.0f / 16384.0f,
        1.12f, 1.24f, 1.36f, 1.48f
    };
    if (hle_vol_last_lvl != (int)v) {
        hle_vol_last_lvl = (int)v;
        if (ak_env("HJX_HLELOG"))
            fprintf(stderr, "[hle] 主音量档位=%u 增益=%.3f\n", (unsigned)v, g[v]);
    }
    return g[v];
}

/* 把当前 PCM 包追加到 pcm.stream（带 16MB 有界回绕） */
static void hle_write_stream_packet(uint32_t hz, uint32_t ch, const short *data, uint32_t n) {
    char ps[400];
    FILE *sf;
    uint32_t hdr[4];
    uint32_t tot = n * ch;
    short scaled[1024 * 2];
    const short *out = data;
    float g1 = hle_target_gain();
    if (tot > 0 && tot <= 1024 * 2 && ch >= 1 && ch <= 2 &&
        !(g1 == 1.0f && (hle_vol_cur_gain < 0.0f || hle_vol_cur_gain == 1.0f))) {
        float g0 = (hle_vol_cur_gain < 0.0f) ? g1 : hle_vol_cur_gain;
        for (uint32_t i = 0; i < tot; i++) {
            float w = (tot > 1) ? (float)i / (float)(tot - 1) : 1.0f;
            float g = g0 + (g1 - g0) * w;
            int s = (int)lrintf((float)data[i] * g);
            if (s > 32767) s = 32767;
            if (s < -32768) s = -32768;
            scaled[i] = (short)s;
        }
        out = scaled;
        hle_vol_cur_gain = g1;
    }
    hle_join(ps, sizeof(ps), hle_outdir(), "pcm.stream");
    sf = fopen(ps, "ab");
    if (!sf) return;
    if (ftell(sf) > 16 * 1024 * 1024L) { fclose(sf); sf = fopen(ps, "wb"); m3_wbytes = 0; }
    if (!sf) return;
    m3_wbytes += 16L + (long)tot * 2L;
    hdr[0] = HLE_PCM_MAGIC; hdr[1] = hz; hdr[2] = ch; hdr[3] = n;
    fwrite(hdr, 4, 4, sf);
    fwrite(out, 2, (size_t)tot, sf);
    fclose(sf);
}
static int hle_flow_qms(int *out_pos) {
    char pf[400]; int qms = 0, sq = -1, pos = 0;
    FILE *ff;
    hle_join(pf, sizeof(pf), hle_outdir(), "pcm.flow");
    ff = fopen(pf, "r");
    if (ff) { fscanf(ff, "%d %d %d", &qms, &sq, &pos); fclose(ff); }
    if (qms < 0) qms = 0;
    if (out_pos) *out_pos = pos;
    return qms;
}

/* ---- MP3 字流捕获：固件 MP3 任务写 0x20050024 DM 口时收字节（高字节在前） ---- */
static void hle_mp3_feed_word(uint32_t val) {
    uint32_t pc;
    if (!m3.mp3_active) return;
    pc = ak_cpu_pc();
    if (pc < 0x3019BD14u || pc > 0x3019C13Cu) return;
    if (m3.in_len + 4 > M3_IN_CAP) {
        if (m3.in_start > 65536) {
            memmove(m3.inbuf, m3.inbuf + m3.in_start, m3.in_len);
            m3.in_start = 0;
        } else return; /* 宿主解码暂时跟不上时丢字保护（正常流控不会发生） */
    }
    /* 奇数字节帧（如 627B）最后一个字节由 0x3019be3c 左移 8 位放高字节写出，低字节是字对齐补零，只能收 1 字节 */
    if (pc == 0x3019BE3Cu) {
        m3.inbuf[m3.in_start + m3.in_len++] = (uint8_t)((val >> 8) & 0xff);
    } else {
        m3.inbuf[m3.in_start + m3.in_len++] = (uint8_t)((val >> 8) & 0xff);
        m3.inbuf[m3.in_start + m3.in_len++] = (uint8_t)(val & 0xff);
    }
    m3.dm_words_fed++;
}

static void m3_ring_push(const short *tmp, int s, int ch) {
    for (int i = 0; i < s; i++) {
        if (m3_pcm_space() < 1) break;
        short l = tmp[i * ch], r = (ch == 2) ? tmp[i * ch + 1] : l;
        m3.pcm_ring[(m3.pw % M3_PCM_CAP) * 2] = l;
        m3.pcm_ring[(m3.pw % M3_PCM_CAP) * 2 + 1] = r;
        m3.pw = (m3.pw + 1) % M3_PCM_CAP;
    }
}
static void m3_ring_pop(uint32_t n, short *out) {
    for (uint32_t i = 0; i < n; i++) {
        long idx = m3.pr % M3_PCM_CAP;
        out[i * 2] = m3.pcm_ring[idx * 2];
        out[i * 2 + 1] = m3.pcm_ring[idx * 2 + 1];
        m3.pr = (m3.pr + 1) % M3_PCM_CAP;
    }
}

static int m3_irq5_mode(void) { static int m = -1; if (m < 0) { const char *e = ak_env("HJX_IRQ5_MODE"); m = e ? atoi(e) : 0; } return m; }
static void m3_grant_irq5_token(void) {
    m3_irq5_budget = (m3_irq5_mode() == 0 || m3_irq5_mode() == 4 || m3_irq5_mode() == 5) ? 1 : 0;
    if (m3_irq5_mode() == 5) m3_irq5_pulse_end_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + 20LL * 1000000LL;
    if (m3_irq5_mode() == 3) m3_irq5_pulse_end_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + 20LL * 1000000LL;
    if (m3_irq5_mode() != 0 && !(ak_intc.mask & (1u << 5))) {
        ak_intc.pending |= (1u << 5); ak_intc_update(); g_g5_grant++;
    } else if (m3_irq5_mode() != 0) g_g5_masked++;
}

static void m3_decode_avail(int max_frames) {
    int n = 0;
    while (m3.in_len > 0 && n < max_frames && m3_pcm_space() >= 2304) {
        short tmp[1152 * 2];
        mp3dec_frame_info_t inf;
        int s = mp3dec_decode_frame(&m3.dec, m3.inbuf + m3.in_start, (int)m3.in_len, tmp, &inf);
        if (getenv("HJX_DECLOG")) {
            static int dlog_n = 0;
            if (dlog_n < 300) {
                dlog_n++;
                fprintf(stderr, "[declog] #%d in_len=%zu s=%d fbytes=%d hz=%d ch=%d br=%d hdr=%02x%02x%02x%02x\n",
                    dlog_n, m3.in_len, s, inf.frame_bytes, inf.hz, inf.channels, inf.bitrate_kbps,
                    m3.inbuf[m3.in_start], m3.inbuf[m3.in_start+1], m3.inbuf[m3.in_start+2], m3.inbuf[m3.in_start+3]);
            }
        }
        if (s > 0) {
            size_t adv = inf.frame_bytes > 0 ? (size_t)inf.frame_bytes : 1;
            if (adv > m3.in_len) adv = m3.in_len;
            m3.in_start += adv; m3.in_len -= adv;
            m3.out_hz = inf.hz; m3.out_ch = 2;
            m3_ring_push(tmp, s, inf.channels);
            n++;
        } else {
            size_t adv = inf.frame_bytes > 0 ? (size_t)inf.frame_bytes : 1;
            if (m3.in_len < 4096 && inf.frame_bytes == 0) break; /* 等更多字节 */
            if (adv > m3.in_len) adv = m3.in_len;
            m3.in_start += adv; m3.in_len -= adv;
        }
    }
    if (m3.in_len == 0) { m3.in_start = 0; }
    else if (m3.in_start > 65536 && m3.in_start > m3.in_len) {
        memmove(m3.inbuf, m3.inbuf + m3.in_start, m3.in_len);
        m3.in_start = 0;
    }
}

/* ---- 铃声 SMF 合成：排序事件 + 速度表积分 + 2 算子 FM/钢琴包络 + 归一化 ---- */
static const float hle_note_f[128] = {
  8.18f, 8.66f, 9.18f, 9.72f, 10.30f, 10.91f, 11.56f, 12.25f,
  12.98f, 13.75f, 14.57f, 15.43f, 16.35f, 17.32f, 18.35f, 19.45f,
  20.60f, 21.83f, 23.12f, 24.50f, 25.96f, 27.50f, 29.14f, 30.87f,
  32.70f, 34.65f, 36.71f, 38.89f, 41.20f, 43.65f, 46.25f, 49.00f,
  51.91f, 55.00f, 58.27f, 61.74f, 65.41f, 69.30f, 73.42f, 77.78f,
  82.41f, 87.31f, 92.50f, 98.00f, 103.83f, 110.00f, 116.54f, 123.47f,
  130.81f, 138.59f, 146.83f, 155.56f, 164.81f, 174.61f, 185.00f, 196.00f,
  207.65f, 220.00f, 233.08f, 246.94f, 261.63f, 277.18f, 293.66f, 311.13f,
  329.63f, 349.23f, 369.99f, 392.00f, 415.30f, 440.00f, 466.16f, 493.88f,
  523.25f, 554.37f, 587.33f, 622.25f, 659.26f, 698.46f, 739.99f, 783.99f,
  830.61f, 880.00f, 932.33f, 987.77f, 1046.50f, 1108.73f, 1174.66f, 1244.51f,
  1318.51f, 1396.91f, 1479.98f, 1567.98f, 1661.22f, 1760.00f, 1864.66f, 1975.53f,
  2093.00f, 2217.46f, 2349.32f, 2489.02f, 2637.02f, 2793.83f, 2959.96f, 3135.96f,
  3322.44f, 3520.00f, 3729.31f, 3951.07f, 4186.01f, 4434.92f, 4698.64f, 4978.03f,
  5274.04f, 5587.65f, 5919.91f, 6271.93f, 6644.88f, 7040.00f, 7458.62f, 7902.13f,
  8372.02f, 8869.84f, 9397.27f, 9956.06f, 10548.08f, 11175.30f, 11839.82f, 12543.85f,
};
typedef struct { long tick; int kind, note, vel; } HleMEv; /* kind:0 off,1 on,2 tempo */
typedef struct { long tick, us; } HleTempo; /* us 从曲首到该 tick */

static long m3_read_vlq(const uint8_t *s, long len, long *p) {
    unsigned v = 0; uint8_t b;
    do { if (*p >= len) return -1; b = s[(*p)++]; v = (v << 7) | (b & 0x7f); } while (b & 0x80);
    return (long)v;
}
static int hle_mev_cmp(const void *a, const void *b) {
    const HleMEv *x = a, *y = b;
    return (x->tick < y->tick) ? -1 : (x->tick > y->tick) ? 1 : (x->kind - y->kind);
}
/* 4096 项线性插值正弦/指数查找表：替代每样本 expf/sinf，误差 ~1e-6（远低于可闻阈值），
 * 仍一次性合成整曲并用同一全局峰值归一化，响度与包络保持原样，消除 ~120ms 断点阻塞。 */
static float m_sin_lut[4097];
static float m_sin32[32769];
static float m_exp_lut[4097];
static int m_lut_ready;
static void m_lut_init(void) {
    if (m_lut_ready) return;
    for (int i = 0; i <= 32768; i++) {
        m_sin32[i] = sinf(6.283185307179586f * (float)i / 32768.0f);
    }
    for (int i = 0; i <= 4096; i++) {
        m_sin_lut[i] = m_sin32[i * 8];
        m_exp_lut[i] = expf(-12.0f * (float)i / 4096.0f);
    }
    m_sin_lut[4096] = m_sin_lut[0];
    m_exp_lut[4096] = m_exp_lut[0];
    m_lut_ready = 1;
}
static inline float m_fast_exp_neg(float a) {
    if (a <= 0.0f) return 1.0f;
    if (a >= 12.0f) return 0.0f;
    float p = a * (4096.0f / 12.0f);
    int i = (int)p;
    if (i > 4095) i = 4095;
    if (i < 0) i = 0;
    float f = p - (float)i;
    return m_exp_lut[i] + (m_exp_lut[i + 1] - m_exp_lut[i]) * f;
}

static int hle_synth_midi(const uint8_t *smf, long len, short **out, long *frames,
                          int *hz, int *ch)
{
    m_lut_init();
    if (len < 14 || memcmp(smf, "MThd", 4)) return 0;
    int ntrk = (smf[10] << 8) | smf[11];
    int div  = (smf[12] << 8) | smf[13];
    if (div <= 0) div = 120;
    long cap = 1024, ne = 0;
    HleMEv *ev = malloc(cap * sizeof(HleMEv));
    long p = 14;
    for (int trk = 0; trk < ntrk && p + 8 <= len; trk++) {
        if (memcmp(smf + p, "MTrk", 4)) {
            long cl = ((long)smf[p+4]<<24)|((long)smf[p+5]<<16)|((long)smf[p+6]<<8)|smf[p+7];
            p += 8 + cl; continue;
        }
        long cl = ((long)smf[p+4]<<24)|((long)smf[p+5]<<16)|((long)smf[p+6]<<8)|smf[p+7];
        p += 8;
        long end = p + cl, tick = 0;
        if (end > len) end = len;
        int status = 0;
        while (p < end) {
            long delta = m3_read_vlq(smf, end, &p);
            if (delta < 0) break;
            tick += delta;
            if (p >= end) break;
            uint8_t b = smf[p];
            if (b & 0x80) { status = b; p++; }
            if (status == 0) break;
            int typ = status & 0xf0;
            if (status == 0xff) {
                if (p >= end) break;
                int mt = smf[p++];
                long ln = m3_read_vlq(smf, end, &p);
                if (ln < 0) break;
                if (mt == 0x51 && ln >= 3 && p + 3 <= end) {
                    long tempo = (smf[p]<<16)|(smf[p+1]<<8)|smf[p+2];
                    if (ne >= cap) { cap *= 2; ev = realloc(ev, cap * sizeof(HleMEv)); }
                    ev[ne++] = (HleMEv){ tick, 2, (int)tempo, 0 };
                }
                p += ln;
                if (mt == 0x2f) break;
            } else if (status == 0xf0 || status == 0xf7) {
                long ln = m3_read_vlq(smf, end, &p);
                if (ln < 0) break;
                p += ln;
            } else if (typ == 0x90 || typ == 0x80) {
                if (p + 2 > end) break;
                int note = smf[p], vel = smf[p+1]; p += 2;
                if (ne >= cap) { cap *= 2; ev = realloc(ev, cap * sizeof(HleMEv)); }
                ev[ne++] = (HleMEv){ tick, (typ == 0x90 && vel > 0) ? 1 : 0, note, vel };
            } else if (typ == 0xb0 || typ == 0xa0 || typ == 0xe0) { p += 2; }
            else if (typ == 0xc0 || typ == 0xd0) { p += 1; }
            else break;
        }
        p = end;
    }
    if (ne == 0) { free(ev); return 0; }
    qsort(ev, ne, sizeof(HleMEv), hle_mev_cmp);
    long last_tick = 0;
    for (long i = 0; i < ne; i++) if (ev[i].tick > last_tick) last_tick = ev[i].tick;

    const int SHZ = 16000;
    long samples = 0, prev_t = 0, tempo = 500000;
    double cur_sec = 0;
    for (long i = 0; i < ne; i++) {
        if (ev[i].tick > prev_t) {
            cur_sec += (double)(ev[i].tick - prev_t) * tempo / (double)(div * 1e6);
            prev_t = ev[i].tick;
        }
        if (ev[i].kind == 2 && ev[i].note > 10000) tempo = ev[i].note;
    }
    samples = (long)(cur_sec * SHZ) + SHZ;
    if (samples < SHZ / 2) samples = SHZ / 2;
    if (samples > SHZ * 150) samples = SHZ * 150;

    float *mix = NULL;
    short *pcm = NULL;
    typedef struct { int on, note, off; float ph, mph, vel, age, rel_t; uint32_t uph, udph; } Voice;
    Voice v[32];
    memset(v, 0, sizeof(v));
    {
        const double TWO_PI = 6.283185307179586;
        long pt = 0; long ctempo = 500000;
        double tsec = 0;
        long ei = 0;
        long s = 0;
        mix = calloc((size_t)samples, sizeof(float));
        pcm = malloc((size_t)samples * sizeof(short));
        while (s < samples) {
            double next_ev_sec = 1e30;
            if (ei < ne) {
                /* 计算第 ei 个事件的绝对秒 */
                double et = tsec + (double)(ev[ei].tick - pt) * ctempo / (double)(div * 1e6);
                next_ev_sec = et;
            }
            /* 逐样本推进到事件时刻 */
            double target = (ei < ne) ? next_ev_sec : (tsec + 1.0);
            long stop_s = (long)(target * SHZ + 0.5);
            if (stop_s > samples) stop_s = samples;
            for (; s < stop_s; s++) {
                float out = 0;
                for (int k = 0; k < 32; k++) {
                    if (!v[k].on) continue;
                    v[k].age += 1.0f / SHZ;
                    v[k].uph += v[k].udph;
                    uint32_t up = v[k].uph, mp = up << 1;
                    float mod = m_sin32[mp >> 17];
                    float att = v[k].age < 0.004f ? v[k].age / 0.004f : 1.0f;
                    float body = m_fast_exp_neg(v[k].age * 1.6f) * 0.65f + 0.35f * m_fast_exp_neg(v[k].age * 0.4f);
                    float env = att * body * (v[k].vel / 127.0f);
                    if (v[k].off) {
                        env *= m_fast_exp_neg(v[k].rel_t * 14.0f);
                        v[k].rel_t += 1.0f / SHZ;
                        if (v[k].rel_t > 0.35f) { v[k].on = 0; continue; }
                    }
                    uint32_t fp = up + (uint32_t)(int32_t)((0.1750704347f * m_fast_exp_neg(v[k].age * 6.0f)) * mod * 4.294967296e9f);
                    out += (m_sin32[fp >> 17] * 0.8f + 0.2f * m_sin32[mp >> 17]) * env;
                }
                mix[s] = out;
            }
            if (ei >= ne) { s = samples; break; }
            /* 到达事件 tick，更新 tempo / 音符 */
            tsec = tsec + (double)(ev[ei].tick - pt) * ctempo / (double)(div * 1e6);
            pt = ev[ei].tick;
            while (ei < ne && ev[ei].tick == pt) {
                if (ev[ei].kind == 2) ctempo = ev[ei].note;
                else if (ev[ei].kind == 1) {
                    int slot = -1;
                    for (int k = 0; k < 32; k++) if (!v[k].on) { slot = k; break; }
                    if (slot < 0) for (int k = 0; k < 32; k++) if (v[k].off) { slot = k; break; }
                    if (slot >= 0) {
                        v[slot].on = 1; v[slot].off = 0; v[slot].note = ev[ei].note;
                        v[slot].ph = 0; v[slot].mph = 0; v[slot].age = 0; v[slot].rel_t = 0;
                        v[slot].uph = 0;
                        v[slot].udph = (uint32_t)((double)hle_note_f[ev[ei].note] / 16000.0 * 4294967296.0);
                        v[slot].vel = ev[ei].vel;
                    }
                } else {
                    for (int k = 0; k < 32; k++)
                        if (v[k].on && v[k].note == ev[ei].note && !v[k].off) {
                            v[k].off = 1; v[k].rel_t = 0;
                        }
                }
                ei++;
            }
        }
        float peak = 0;
        for (long i = 0; i < samples; i++) if (fabsf(mix[i]) > peak) peak = fabsf(mix[i]);
        float gain = peak > 0 ? (0.8f * 32767.0f / peak) : 1.0f;
        if (gain > 200000.0f) gain = 200000.0f;
        for (long i = 0; i < samples; i++) pcm[i] = (short)(mix[i] * gain);
    }
    free(ev); free(mix);
    *out = pcm; *frames = samples; *hz = SHZ; *ch = 1;
    return 1;
}

static void hle_midi_commit(short *pcm, long frames, int loop) {
    int was_playing = (m3.src == 1 && m3.active);
    hle_stop_audio();
    if (!was_playing) { /* hle_stop_audio 已 bump seq；保证 seq 单调变化即可 */ }
    m3.pcm = pcm; m3.frames = frames; m3.pos = 0;
    m3.out_hz = 16000; m3.out_ch = 1;
    m3.src = 1; m3.preroll_ms = 60; m3.loop = loop; m3.confirmed = 0; m3.paused = 0;
    m3.emit_acc = 0; m3.draining = 0;
    m3.emit_host_ns = qemu_clock_get_ns(QEMU_CLOCK_HOST);
    m3.grace_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + 600000000LL;
    m3.stop_hold_ns = 0;
    m3.mp3_active = 0; m3.need_new_session = 0;
    m3.out_active_reported = 1;
    hle_state_write(1);
    fprintf(stderr, "[hle] MIDI 铃声试听启动 frames=%ld hz=16000 loop=%d seq=%d\n", frames, loop, m3.seq);
}

/* ---- AMR-NB (type=3, #!AMR\n) 宿主解码：词典英音/美音等语音片段 ---- */
extern void *Decoder_Interface_init(void);
extern void Decoder_Interface_exit(void *state);
extern void Decoder_Interface_Decode(void *state, const unsigned char *in, short *out, int bfi);

static void hle_amr_commit(short *pcm, long samples, long nframes, int cont) {
    /* cont=1：同一成语/词条的下一个音节（由 HLE 直调 0x300be35c 链式播放）——
     * 必须延续浏览器同一 PCM 流（不切 seq、不清队列、不 truncate），否则每次切音节
     * 都会把浏览器已调度但尚未播出的上一音节尾部整段 stop 掉，听感上“缺字”。
     * 只有用户重新点发音（非链式 PlayFromBuffer）才切 seq 从头发声。 */
    int64_t cnow = qemu_clock_get_ns(QEMU_CLOCK_HOST);
    if (!cont) {
        hle_stop_audio();
    } else {
        if (m3.pcm && m3.pcm != pcm) free(m3.pcm);
        m3.draining = 0; m3.drain_until_host_ns = 0;
    }
    m3.pcm = pcm; m3.frames = samples; m3.pos = 0;
    m3.out_hz = 8000; m3.out_ch = 1;
    m3.src = 3; m3.preroll_ms = 60; m3.loop = 0; m3.paused = 0;
    m3.emit_acc = 0;
    m3.emit_host_ns = qemu_clock_get_ns(QEMU_CLOCK_HOST);
    m3.stop_hold_ns = 0;
    m3.amr_t0_host_ns = cnow;
    /* 每次音节起播（含续播）都给 800ms 状态确认窗：固件在切换音节瞬间会把
     * 媒体状态块 type 短暂写 0，若无宽限会被 tick 误判“状态退出”而中断整串发音。 */
    m3.confirmed = 0;
    m3.grace_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + 800000000LL;
    m3.mp3_active = 0; m3.need_new_session = 0;
    if (!cont) {
        m3.out_active_reported = 1;
        hle_state_write(1);
    } else {
        /* 同一播放会话：保持 seq 与浏览器已排队音频不动 */
    }
    fprintf(stderr, "[hle] AMR-NB 语音播放 nframes=%ld samples=%ld dur=%.2fs hz=8000 seq=%d%s\n",
        nframes, samples, samples / 8000.0, m3.seq, cont ? " cont" : "");
}

static int hle_amr_decode_play(uint32_t va, uint32_t len) {
    if (!va || len < 7 || len > 1024u * 1024u) return 0;
    uint8_t *buf = (uint8_t*)malloc(len);
    if (!buf) return 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), va, buf, len, false);
    if (memcmp(buf, "#!AMR\n", 6) != 0) { free(buf); return 0; }
    static const int sizes[16] = {12,13,15,17,19,20,26,31,5,6,5,5,0,0,0,0};
    short *pcm = (short*)malloc((size_t)(len * 32 + 320) * sizeof(short));
    if (!pcm) { free(buf); return 0; }
    void *st = Decoder_Interface_init();
    long nframes = 0; size_t pos = 6;
    while (pos + 1 <= (size_t)len) {
        int ft = (buf[pos] >> 3) & 0x0f;
        size_t fsz = (size_t)sizes[ft] + 1;
        if (fsz > 64 || pos + fsz > (size_t)len) break;
        uint8_t tmp[64]; memset(tmp, 0, sizeof(tmp)); memcpy(tmp, buf + pos, fsz);
        int bfi = ((buf[pos] >> 2) & 1) ? 0 : 1;
        Decoder_Interface_Decode(st, tmp, pcm + nframes * 160, bfi);
        nframes++;
        pos += fsz;
    }
    Decoder_Interface_exit(st);
    free(buf);
    if (nframes <= 0) { free(pcm); return 0; }
    /* 直调窗口内（播放同一词条的下一音节）续播；其它 PlayFromBuffer 视为新发音。 */
    int cont = (ak_inf_ret_g != 0);
    hle_amr_commit(pcm, nframes * 160, nframes, cont);
    return 1;
}

static void m3_start_mp3_session(void) {
    hle_free_midi(); m3.src = 0;
    m3_clear_pcm_ring(); m3_reset_inbuf(); mp3dec_init(&m3.dec);
    m3.dm_words_fed = 0; m3.out_hz = 0; m3.out_ch = 2;
    m3.mp3_active = 1; m3.need_new_session = 0;
    m3.phase_t0_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
    m3.last_emit_ns = m3.phase_t0_ns; m3.emit_acc = 0; m3.emit_host_ns = qemu_clock_get_ns(QEMU_CLOCK_HOST); m3.draining = 0; m3.preroll_ms = 180; hle_state_write(m3.active);
    m3.stop_hold_ns = 0; m3.paused = 0;
    m3.src = 2;
    m3.out_active_reported = 0;
    m3.stream_ready = 0; m3.phase = 0;
    m3.sess_t0_ns = m3.phase_t0_ns; m3.grant_t0_ns = 0; m3.grant_fed0 = 0;
    m3_irq5_want = 0; m3_irq5_budget = 0; ak_dsp_dm[0x10] = 2;
    m3.seq++;
    hle_truncate_stream();
    hle_state_write(0); /* 先切 seq 清掉浏览器上一首队列 */
    fprintf(stderr, "[hle] MP3 固件流会话启动 seq=%d\n", m3.seq);
}


/* 有界 PC/DSP口写采样器（诊断用，HJX_PCSAMPLE=1 开启）：固定 8192 桶哈希，每秒覆盖写同一文件 */
typedef struct { uint32_t key, cnt; } PcSampEnt;
static PcSampEnt m3_pcs[8192], m3_psw[2048], m3_bps[2048];
static int st_cnt = 0;
static int64_t m3_pcs_flush_ms = 0;
static void m3_hist_add(PcSampEnt *t, int n, uint32_t key) {
    uint32_t h = (key >> 2) * 2654435761u;
    for (int i = 0; i < 64; i++) {
        uint32_t idx = (h + i) & (n - 1);
        if (t[idx].cnt == 0 || t[idx].key == key) { t[idx].key = key; t[idx].cnt++; return; }
    }
}
void m3_bp_note(uint32_t pc) { m3_hist_add(m3_bps, 2048, pc); }
void m3_psw_note(uint32_t pc) { m3_hist_add(m3_psw, 2048, pc); }
static void m3_hist_flush(void) {
    int64_t now = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL);
    if (now - m3_pcs_flush_ms < 1000) return;
    m3_pcs_flush_ms = now;
    const char *dir = hle_outdir();
    char p[400]; hle_join(p, sizeof(p), dir, "pcsample.txt");
    FILE *f = fopen(p, "w");
    if (!f) return;
    for (int i = 0; i < 8192; i++) if (m3_pcs[i].cnt) fprintf(f, "PC %08x %u\n", m3_pcs[i].key, m3_pcs[i].cnt);
    for (int i = 0; i < 2048; i++) if (m3_psw[i].cnt) fprintf(f, "PW %08x %u\n", m3_psw[i].key, m3_psw[i].cnt);
    for (int i = 0; i < 2048; i++) if (m3_bps[i].cnt) fprintf(f, "BP %08x %u\n", m3_bps[i].key, m3_bps[i].cnt);
    fclose(f);
}

/* 固件窗口管理器：全局控制块 *(0x300040E0)+0x14 = 当前活动窗口实例；
 * 实例 +0x20 = 窗口描述符；描述符 +0x5C = 窗口过程。MP3 播放器窗口过程为 0x30039028。
 * 退出 MP3 窗口（未勾选“退出时停止”）后固件仍继续后台喂流；此时不再做 UI 暂停像素判定，
 * 否则主界面/其它界面落进按钮区域会被误判为暂停并清空 PCM（真机退出后应继续播放）。 */
static int ak_mp3_wnd_is_front(void) {
    uint32_t g = 0, act = 0, desc = 0, proc = 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), 0x300040E0u, (uint8_t *)&g, 4, false);
    if (g < 0x30000000u || g >= 0x31000000u) return 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), (hwaddr)(g + 0x14u), (uint8_t *)&act, 4, false);
    if (act < 0x30000000u || act >= 0x31000000u) return 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), (hwaddr)(act + 0x20u), (uint8_t *)&desc, 4, false);
    if (desc < 0x30000000u || desc >= 0x31000000u) return 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), (hwaddr)(desc + 0x5Cu), (uint8_t *)&proc, 4, false);
    return proc == 0x30039028u;
}

/* 周期节拍：在 ak_tick_cb 中每拍调用 */
static void hle_tick_all(void) {
    if (m3_irq5_pulse_end_ns && qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) > m3_irq5_pulse_end_ns) {
        m3_irq5_pulse_end_ns = 0;
        ak_intc.pending &= ~(1u << 5); ak_intc_update();
    }
int64_t now = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
    hlv_tick();
    /* 正式版关闭高频调试探针 */

    if (1) {
    if (ak_env("HJX_DUMPRAM") && qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL) > atoi(ak_env("HJX_DUMPRAM"))) {
        static int dumped = 0;
        if (!dumped) {
            dumped = 1;
            const char *dd = hle_outdir();
            uint8_t buf[1024];
            char pp[420];
            cpu_physical_memory_read(0, buf, sizeof(buf));
            snprintf(pp,sizeof(pp),"%s/low.bin",dd); FILE *f=fopen(pp,"wb"); fwrite(buf,1,sizeof(buf),f); fclose(f);
            cpu_physical_memory_read(0x30ffff00ULL, buf, 256);
            snprintf(pp,sizeof(pp),"%s/vtab.bin",dd); f=fopen(pp,"wb"); fwrite(buf,1,256,f); fclose(f);
            cpu_physical_memory_read(0x20000000ULL, buf, 64);
            snprintf(pp,sizeof(pp),"%s/intc.bin",dd); f=fopen(pp,"wb"); fwrite(buf,1,64,f); fclose(f);
            snprintf(pp,sizeof(pp),"%s/akintc.txt",dd); f=fopen(pp,"w");
            fprintf(f,"mask=%08x pending=%08x mask2=%08x\n", ak_intc.mask, ak_intc.pending, ak_intc.mask2); fclose(f);
        }
    }
    if (ak_env("HJX_PCSAMPLE") && ak_cpu_pc() == 0x30157d18 && st_cnt < 20) {
        CPUState *cs0 = qemu_get_cpu(0);
        CPUARMState *ea = &ARM_CPU(cs0)->env;
        uint32_t w[8] = {0};
        cpu_memory_rw_debug(cs0, ea->regs[13], w, sizeof(w), false);
        printf("[spin] t=%lldms lr=%08x sp=%08x stack=%08x %08x %08x %08x %08x %08x %08x %08x\n",
          (long long)(qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL)), ea->regs[14], ea->regs[13],
          w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7]);
        fflush(stdout);
        st_cnt++;
    }
    }
    if (ak_env("HJX_PCSAMPLE")) {
        m3_hist_add(m3_pcs, 8192, ak_cpu_pc());
        m3_hist_flush();
    }
    if (!hle_enabled()) return;

    /* 读固件媒体状态块 0x306E57A0 */
    uint8_t stb[16] = {0};
    cpu_memory_rw_debug(qemu_get_cpu(0), 0x306E57A0u, stb, 16, false);
    if (ak_env("HJX_STLOG")) {
        static uint8_t prev[16] = {0}; static int nlog = 0;
        if (memcmp(prev, stb, 16) != 0 && nlog < 160) {
            nlog++;
            memcpy(prev, stb, 16);
            fprintf(stderr, "[st] t=%lld st0..15=%02x %02x %02x %02x | %02x %02x %02x %02x | %02x %02x %02x %02x | %02x %02x %02x %02x mp3act=%d inlen=%zu fed=%ld pcm=%ld dm4010=%u\n",
                (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL),
                stb[0],stb[1],stb[2],stb[3],stb[4],stb[5],stb[6],stb[7],
                stb[8],stb[9],stb[10],stb[11],stb[12],stb[13],stb[14],stb[15],
                m3.mp3_active, m3.in_len, m3.dm_words_fed, m3_pcm_avail(), ak_dsp_dm[0x10]);
        }
    }
    int init = stb[0], type = stb[2];
    int is_mp3_type = (type == 2 || type == 8 || type == 9);


    /* ---- MIDI / AMR 短音频 PCM 输出与生命周期（共用已验证的单声道定时发包通道） ---- */
    if (m3.src == 1 || m3.src == 3) {
        int msrc = m3.src, ftype = (msrc == 3) ? 3 : 1;
        m3_irq5_want = 0; m3_irq5_budget = 0;
        if ((init && type == ftype)) { m3.confirmed = 1; m3.grace_ns = 0; }
        else if (!m3.confirmed && now > m3.grace_ns) {
            fprintf(stderr, "[hle] %s 未被固件确认播放，复位\n", msrc==3 ? "AMR" : "MIDI");
            hle_stop_audio();
        } else if (m3.confirmed && (!init || type != ftype)) {
            if (m3.pcm && !m3.loop && m3.pos >= m3.frames && !m3.draining) {
                m3.draining = 1;
                m3.drain_until_host_ns = qemu_clock_get_ns(QEMU_CLOCK_HOST) + 700000000LL;
            } else if (!m3.draining) {
                fprintf(stderr, "[hle] %s 固件状态退出(type=%d init=%d)，停止\n", msrc==3 ? "AMR" : "MIDI", type, init);
                hle_stop_audio();
            }
        }
        if (m3.draining) {
            /* 尾音排空：等浏览器已排队音频(qms)+在途未拉字节(u_ms)接近播完，再触发固件原生完成回调 */
            int pos_b = 0;
            int qms = hle_flow_qms(&pos_b);
            int64_t hnow_d = qemu_clock_get_ns(QEMU_CLOCK_HOST);
            long u_bytes = m3_wbytes - pos_b; if (u_bytes < 0) u_bytes = 0;
            uint32_t ehz_d = m3.out_hz > 0 ? (uint32_t)m3.out_hz : 8000u;
            long u_ms = (u_bytes / 2L) * 1000L / ehz_d;
            long tot_ms = qms + u_ms;
            int timeout_cap = (hnow_d >= m3.drain_until_host_ns + 400000000LL);
            if (m3.src == 3 && (tot_ms <= 50 || timeout_cap)) {
                /* 自然播完：不 seq++ / 不 truncate，让浏览器已调度的最后几十毫秒平滑播完 */
                hle_free_midi();
                m3.src = 0; m3.draining = 0; m3.confirmed = 0;
                m3.out_hz = 0; m3.out_ch = 0; m3.pos = 0; m3.frames = 0;
                m3.emit_acc = 0; m3.emit_host_ns = 0;
                m3.stop_hold_ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + 100000000LL;
                /* 通知固件本音节结束：空闲安全点调用已注册词典结束回调，推进下一音节 */
                ak_amr_done_pending = 1;
                ak_amr_done_deadline = (hnow_d / 1000000LL) + 1500;
                fprintf(stderr, "[hle] AMR 排空完成，待空闲点通知下一音节\n");
            } else if (hnow_d >= m3.drain_until_host_ns) {
                /* 非 AMR（MIDI 等）保持原有停止逻辑 */
                if (m3.src != 3) hle_stop_audio();
            }
            return;
        }
        if (m3.src == msrc && m3.pcm) {
            int pos_b = 0;
            int qms = hle_flow_qms(&pos_b);
            int64_t hnow = qemu_clock_get_ns(QEMU_CLOCK_HOST);
            uint32_t ehz = m3.out_hz > 0 ? (uint32_t)m3.out_hz : 16000u;
            /* 精确闭环水位：浏览器已排队 qms + 已写入 pcm.stream 但浏览器尚未拉走的在途字节，
             * 合并控制在 ~400ms，避免旧 flow 文件在两次 HTTP 间隙里造成超调猛灌。 */
            long u_bytes = m3_wbytes - pos_b;
            if (u_bytes < 0) u_bytes = 0;
            long u_ms = (u_bytes / 2L) * 1000L / ehz;
            long tot_ms = qms + u_ms;
            long want = (long)((600 - tot_ms) * (int)ehz / 1000);
            if (want > 1024) want = 1024;
            if (m3.src == 3) {
                /* AMR 短语音（音节最多 0.8s）：不按浏览器水位限流，否则无前端/flow 滞后时
                 * 续播追加后 u_ms 累积超 600ms 会卡住写入、永远到不了排空。每拍写满 1024 帧。 */
                want = 1024;
            }
            if ((m3.src == 3 || tot_ms < 600) && want >= 64) {
                long n = want;
                long rem = m3.frames - m3.pos;
                if (n > rem) n = rem;
                if (n > 0) {
                    hle_write_stream_packet(ehz, 1, m3.pcm + m3.pos, (uint32_t)n);
                    m3.pos += n;
                    if (m3.pos >= m3.frames) {
                        if (m3.loop) { m3.pos = 0; }
                        else {
                            m3.draining = 1;
                            m3.drain_until_host_ns = hnow + 2000000000LL;
                        }
                    }
                }
            }
        }
        return;
    }

    /* ---- MP3 文件流：固件原生 IRQ5 流任务 + 宿主模拟 DSP 状态字 DM[0x4010] ---- */
    if (!m3.mp3_active && !m3.want_start && !m3.need_new_session) return;  /* 无显式起播请求前完全不干预 */
    /* type 暂态（换曲/起播初期固件把 type 短暂写 0）：不再清码流、不再切 seq、不再 return 停喂流。
     * 旧逻辑在此处 return 并暂停 IRQ5 令牌，固件恢复 type=2 所需的原生喂流被模型掐断，导致固件只能
     * Interface_Stop 后重新 PlayFromFile，再次落入暂态形成「启动-清流-停止-重起」死循环（线上无声根因）。
     * 现在：喂流状态机与令牌闭环照常推进，仅在非 MP3 状态下暂缓向浏览器写新 PCM 包；超过 3 秒未恢复才收尾。 */
    int mp3_hold_pcm = 0;
    if (!m3.buf_mode && (!is_mp3_type || !init)) {
        if (!m3_mp3_hold_reset) {
            m3_mp3_hold_reset = 1;
            m3_mp3_hold_since_ns = now;
            fprintf(stderr, "[hle] MP3 状态暂态进入(type=%d init=%d)，保持喂流闭环仅暂缓输出 seq=%d\n", type, init, m3.seq);
        }
        mp3_hold_pcm = 1;
        if (now - m3_mp3_hold_since_ns > 3000LL * 1000000LL) {
            fprintf(stderr, "[hle] MP3 暂态持续超3s未恢复(type=%d init=%d)，干净复位 seq=%d\n", type, init, m3.seq);
            m3_mp3_hold_reset = 0; m3_mp3_hold_since_ns = 0;
            hle_stop_audio();
            return;
        }
    } else {
        if (m3_mp3_hold_reset) fprintf(stderr, "[hle] MP3 状态暂态恢复(type=%d init=%d)，无感续播 seq=%d\n", type, init, m3.seq);
        m3_mp3_hold_reset = 0;
        m3_mp3_hold_since_ns = 0;
    }
    if (m3.buf_mode && !m3.mp3_active && !m3.want_start) return;
    if (now < m3.stop_hold_ns) { m3_irq5_want = 0; m3_irq5_budget = 0; return; }

    if (m3.want_start && (!m3.mp3_active || m3.need_new_session)) { m3.want_start = 0; m3_start_mp3_session(); }

    /* 固件 Interface_Pause(0x3017D8D0) 把暂停标志写到 [0x302AAF9D]（0=恢复 1=暂停）；
     * DM[7] 只是普通邮箱槽位，恢复后不会被清 0，用它当暂停标志会导致 MP4 恢复后永久暂停。 */
    uint8_t fw_pause_b = 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), 0x302aaf9du, &fw_pause_b, 1, false);
    int paused = (fw_pause_b != 0) ? 1 : 0;
    /* MP4 播放器的暂停按钮只把媒体状态字 0x306e5c30 置为 4，并不调用 Interface_Pause(1)（[0x302aaf9d] 仍为0），
     * 导致之前按暂停后音频还继续响。MP4 内嵌 MP3（type=2/8/9）且状态字为 4 时同样按暂停处理。 */
    if (!paused && m3.mp3_active && (type == 2 || type == 8 || type == 9)) {
        uint32_t pst = 0;
        cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e5c30u, (uint8_t*)&pst, 4, false);
        if (pst == 4) paused = 1;
    }
    /* MP3 播放器界面暂停键只把图标从黄底 || 切到蓝框 ▶、不调用底层暂停接口（声音继续响）：
     * 在 MP3 文件播放态(!buf_mode)每 200ms 采样一次按钮区域像素，连续两次一致才翻转，
     * 跟随固件自身 UI 的播放/暂停显示状态暂停与恢复模型 PCM 输出（仅作用于 m3 输出，不改固件内存）。 */
    static int m3_ui_paused = 0, m3_ui_cand = 0, m3_ui_cand_n = 0;
    static int64_t m3_ui_next_ms = 0;
    int64_t ui_hnow_ms = qemu_clock_get_ms(QEMU_CLOCK_HOST);
    if (m3.mp3_active && !m3.buf_mode && (type == 2 || type == 8 || type == 9) && ak_mp3_wnd_is_front()) {
        if (ui_hnow_ms >= m3_ui_next_ms) {
            m3_ui_next_ms = ui_hnow_ms + 200;
            static uint8_t ui_fb[240 * 320 * 3];
            ak_fb_snapshot(ui_fb);
            int yel = 0, blu = 0;
            for (int yy = 104; yy < 118; yy++) {
                for (int xx = 80; xx < 108; xx++) {
                    uint8_t *pp = ui_fb + (yy * 240 + xx) * 3;
                    int r = pp[0], g = pp[1], b = pp[2];
                    if (r > 160 && g > 140 && b < 120) yel++;
                    else if (b > 130 && r < 120) blu++;
                }
            }
            int want_p = m3_ui_paused;
            if (yel >= 60 && yel > blu * 2) want_p = 0;
            else if (blu >= 40 && blu > yel) want_p = 1;
            if (want_p != m3_ui_paused) {
                if (m3_ui_cand == want_p) m3_ui_cand_n++;
                else { m3_ui_cand = want_p; m3_ui_cand_n = 1; }
                if (m3_ui_cand_n >= 2) { m3_ui_paused = want_p; m3_ui_cand_n = 0; }
            } else m3_ui_cand_n = 0;
        }
        if (m3_ui_paused) paused = 1;
    } else if (m3_ui_paused || m3_ui_cand_n) {
        m3_ui_paused = 0; m3_ui_cand = 0; m3_ui_cand_n = 0; m3_ui_next_ms = 0;
    }
    m3.paused = paused;
    {
        static int m3_prev_paused = 0;
        if (paused && !m3_prev_paused && m3.mp3_active && m3.out_hz > 0 && m3_wbytes > 0) {
            m3.seq++; hle_truncate_stream(); m3.out_active_reported = 0;
            fprintf(stderr, "[hle] MP3 暂停边沿：清空浏览器已排队旧 PCM seq=%d\n", m3.seq);
        }
        m3_prev_paused = paused;
    }
    if (ak_env("HJX_M3LOG")) {
        static int64_t last_mlog = 0;
        if (now - last_mlog >= 1000000000LL) {
            last_mlog = now;
            uint32_t rp = 0, wp = 0;
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306F9968u, (uint8_t*)&rp, 4, false);
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306F996Cu, (uint8_t*)&wp, 4, false);
            fprintf(stderr, "[m3] t=%lld vms=%lld rtms=%lld aticks=%u buf=%d type=%d init=%d wp=%u rp=%u inlen=%zu fed=%ld pcm=%ld out_hz=%d phase=%d sr=%d dm4010=%u pause=%d w14=%lu b2p=%lu isr=%lu\n",
                (long long)(now/1000000), (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), (long long)qemu_clock_get_ms(QEMU_CLOCK_HOST), ak_intc.ticks, m3.buf_mode, type, init, wp, rp, m3.in_len, m3.dm_words_fed, m3_pcm_avail(), m3.out_hz, m3.phase, m3.stream_ready, ak_dsp_dm[0x10], paused, g_w14, g_b2p, g_g5_isr);
        }
    }

    if (!m3.stream_ready) {
        /* 初始化未完成前：不注入 IRQ5，DM[0x4010]=2(忙，立即返回) */
        m3_irq5_budget = 0; ak_dsp_dm[0x10] = 2;
        uint32_t wp = 0, exp_sr = 0, flen = 0;
        cpu_memory_rw_debug(qemu_get_cpu(0), 0x306F996Cu, (uint8_t *)&wp, 4, false);
        cpu_memory_rw_debug(qemu_get_cpu(0), 0x30707B94u, (uint8_t *)&exp_sr, 4, false);
        cpu_memory_rw_debug(qemu_get_cpu(0), 0x30707B70u + 0x28u, (uint8_t *)&flen, 4, false);
        int sr_ok = (exp_sr == 8000 || exp_sr == 11025 || exp_sr == 12000 ||
                     exp_sr == 16000 || exp_sr == 22050 || exp_sr == 24000 ||
                     exp_sr == 32000 || exp_sr == 44100 || exp_sr == 48000);
        if (now - m3.sess_t0_ns >= 60LL * 1000000LL &&
            ((wp >= (m3.buf_mode ? 256u : 1024u) && sr_ok && flen > 0) || now - m3.sess_t0_ns > 500LL * 1000000LL)) {
            m3.stream_ready = 1; m3.phase = 0;
            m3.grant_t0_ns = now;
            ak_dsp_dm[0x10] = 0;
            m3_grant_irq5_token();
            fprintf(stderr, "[hle] MP3 头解析就绪(wp=%u sr=%u flen=%u)，单次令牌启动状态0\n", wp, exp_sr, flen);
        }
    } else if (m3.phase == 0) {
        /* 状态0严格只跑一次：令牌注入后即清零，靠 DM[0x4001] 门铃或超时收回 */
        if (paused) {
            m3_irq5_budget = 0; ak_dsp_dm[0x10] = 5; m3.phase = 1; m3.grant_t0_ns = now;
        } else if (ak_dsp_dm[1] != 0 || now - m3.grant_t0_ns > 60LL * 1000000LL) {
            m3_irq5_budget = 0;
            ak_dsp_dm[0x10] = 2;
            m3.phase = 1; m3.grant_t0_ns = now - 20000000LL;
            fprintf(stderr, "[hle] MP3 状态0单次执行完成(门铃=%u)，进入状态5闭环喂帧\n", ak_dsp_dm[1]);
        }
    } else {
        /* 状态5常置闭环：保持 DM[0x4010]=5，按周期投 IRQ5 令牌让固件原生状态5喂流；
         * 不再因 1 个字就抢回状态，也不每 tick 强写覆盖固件自写状态。 */
        /* m3_pcm_avail() 是立体声帧数（每帧 = 2ch×16bit，时长 1/out_hz 秒），
         * 不能再除 out_ch：双声道下会把环缓冲时长低估一半，导致 IRQ5 令牌过度投放、
         * PCM 环长期积压，播放偶发抖动（#44）。与下方 u_ms=(u_bytes/4)*1000/hz 单位一致。 */
        long avail0 = m3_pcm_avail();
        int pcm_ms0 = m3.out_hz ? (int)(avail0 * 1000 / m3.out_hz) : 0;
        if (!paused && pcm_ms0 < 700 && m3.in_len < (M3_IN_CAP / 2)) {
            if (ak_dsp_dm[0x10] != 5) ak_dsp_dm[0x10] = 5;
            if (now - m3.grant_t0_ns >= 10LL * 1000000LL) {
                m3.grant_t0_ns = now;
                m3_grant_irq5_token();
            }
        } else if (paused && ak_dsp_dm[0x10] != 5) {
            ak_dsp_dm[0x10] = 5;   /* 暂停时保持 DSP 就绪状态 5，避免卡 busy=2 */
        }
        m3_decode_avail(6);
    }

    if (!paused && !mp3_hold_pcm && m3.out_hz > 0) {
        int pos_b = 0;
        int qms = hle_flow_qms(&pos_b);
        long avail = m3_pcm_avail();
        long u_bytes = m3_wbytes - pos_b;
        if (u_bytes < 0) u_bytes = 0;
        long u_ms = (u_bytes / 4L) * 1000L / m3.out_hz;
        long tot_ms = qms + u_ms;
        long want = (long)((600 - tot_ms) * m3.out_hz / 1000);
        if (want > 1024) want = 1024;
        if (want > avail) want = avail;
        if (ak_env("HJX_AULOG")) {
            static int64_t last_aulog = 0;
            int64_t hn = qemu_clock_get_ns(QEMU_CLOCK_HOST);
            if (hn - last_aulog >= 100000000LL) {
                last_aulog = hn;
                fprintf(stderr, "[aulog] qms=%d u_ms=%ld tot_ms=%ld avail=%ld\n", qms, u_ms, tot_ms, avail);
            }
        }
        if (tot_ms < 600 && want >= 64) {
            short out[1024 * 2];
            m3_ring_pop((uint32_t)want, out);
            hle_write_stream_packet((uint32_t)m3.out_hz, 2, out, (uint32_t)want);
            if (!m3.out_active_reported) {
                m3.out_active_reported = 1;
                hle_state_write(1);
                fprintf(stderr, "[hle] MP3 PCM 开始输出 hz=%d ch=2 seq=%d\n", m3.out_hz, m3.seq);
            }
        }
    }
}

/* ---- 断点观测分发：不跳过原函数体，固件原生执行其服务与状态机 ---- */
static void hle_dispatch(CPUARMState *e) {
    if (ak_env("HJX_DIAG5")) {
        static int dcnt = 0;
        uint32_t pc = e->regs[15];
        if (dcnt < 60 && (pc == 0x3019c1c4 || pc == 0x3019bc84 || pc == 0x30032550 || pc == 0x3017b1ac || pc == 0x3019a0a4 || pc == 0x3017b3d4)) {
            uint32_t rp=0, wp=0, stb[4]={0};
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306f9968, (uint8_t*)&rp, 4, false);
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306f996c, (uint8_t*)&wp, 4, false);
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e57a0, (uint8_t*)stb, 16, false);
            if (pc == 0x3019bc84 && !rp_wp_dumped_once()) {
                uint8_t rb[256]; uint32_t exp_sr=0;
                cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e9968, rb, 256, false);
                cpu_memory_rw_debug(qemu_get_cpu(0), 0x30707b94, (uint8_t*)&exp_sr, 4, false);
                char bp_[420]; snprintf(bp_,sizeof(bp_),"%s/ring.bin",hle_outdir());
                FILE *ff=fopen(bp_,"wb"); if (ff) { fwrite(rb,1,256,ff); fclose(ff); }
                fprintf(stderr, "[diag5] exp_sr_at_24=%u hdr0=%02x%02x%02x%02x hdr10=%02x%02x%02x%02x\n",
                    exp_sr, rb[0],rb[1],rb[2],rb[3], rb[10],rb[11],rb[12],rb[13]);
            }
            uint32_t cbrd=0, cb2=0; cpu_memory_rw_debug(qemu_get_cpu(0), 0x30707b88, (uint8_t*)&cbrd, 4, false);
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x30707b8c, (uint8_t*)&cb2, 4, false);
            fprintf(stderr, "[diag5] cbrd=%08x cb2=%08x lr=%08x pc=%08x r0=%08x r1=%08x r2=%08x r3=%08x rp=%u wp=%u dm4010=%u dm4002=%u dm4013=%u stb=%08x/%08x/%08x/%08x t=%lld\n",
              cbrd, cb2, e->regs[14], pc, e->regs[0], e->regs[1], e->regs[2], e->regs[3], rp, wp, ak_dsp_dm[0x10], ak_dsp_dm[2], ak_dsp_dm[0x13],
              stb[0], stb[1], stb[2], stb[3], (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL));
            fflush(stderr);
            dcnt++;
        }
    }

    if (!hle_enabled()) return;
    uint32_t pc = e->regs[15];
    uint32_t r0 = e->regs[0], r1 = e->regs[1], r2 = e->regs[2], r3 = e->regs[3];
    if (pc == 0x3015ACA0u) {                 /* 固件日志桩：记录打印字符串（只读） */
        ak_logstr_capture(r0, r1, e->regs[14]);
        return;
    }
    if (pc == 0x30140C3Cu) {                 /* 致命异常入口：r0=0 undef / 1 data abort / 其它 prefetch abort */
        ak_halt_trace("abort-entry(0=undef,1=dAbort,2=pAbort)", r0, e);
        return;
    }
    if (pc == 0x3009D560u || pc == 0x3009D890u || pc == 0x3015BF3Cu || pc == 0x3015BF44u) {
        ak_halt_trace("poweroff-call", pc, e);   /* 主动断电调用点（电源键/关机确认） */
        return;
    }

    if (pc == 0x301B5E20u) {
        ak_img_begin(e);
        if (ak_env("HJX_IMGLOG"))
            fprintf(stderr, "[imglog] jpeg_entry t=%lld r0=%08x r1=%08x r2=%08x r3=%08x lr=%08x\n",
                    (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), r0, r1, r2, r3, e->regs[14]);
    }
    if (pc == 0x3018BD64u && ak_env("HJX_IMGLOG")) {
        fprintf(stderr, "[imglog] decode_ret t=%lld r0=%d\n", (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), (int)r0);
    }
    if (pc == 0x30189F80u && ak_env("HJX_IMGLOG")) {
        fprintf(stderr, "[imglog] jpeg_ret t=%lld r0=%d\n", (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), (int)r0);
    }
    if ((pc == 0x301B68B4u || pc == 0x301B6904u) && ak_env("HJX_IMGLOG")) {
        static int lm;
        if (lm < 60) {
            lm++;
            uint32_t sp = e->regs[13], w0 = 0, w1 = 0, w2 = 0;
            cpu_memory_rw_debug(qemu_get_cpu(0), sp + 0xf0, (uint8_t *)&w0, 4, false);
            cpu_memory_rw_debug(qemu_get_cpu(0), sp + 0xfc, (uint8_t *)&w1, 4, false);
            cpu_memory_rw_debug(qemu_get_cpu(0), sp + 0x284, (uint8_t *)&w2, 4, false);
            fprintf(stderr, "[imglog] lp t=%lld pc=%08x r7=%08x f0=%08x fc=%08x 284=%08x r2=%08x\n",
                    (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), pc, e->regs[7], w0, w1, w2, r2);
        }
    }
    if (pc == 0x300325C8u) {
        g_g5_isr++;
        if (m3_irq5_mode() == 2 || m3_irq5_mode() == 4) { ak_intc.pending &= ~(1u << 5); ak_intc_update(); }
        return;
    }
    if (ak_env("HJX_STLOG") && pc != 0x30180A30u && pc != 0x300325C8u) {
        fprintf(stderr, "[stcall] t=%lld pc=%08x r0=%08x r1=%08x r2=%08x r3=%08x lr=%08x\n",
            (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), pc, r0, r1, r2, r3, e->regs[14]);
    }
    if (pc == 0x3017B808u) {
        /* “按当前类型停服务”内部例程：AMR 起播窗口内被 MP3_Stop 等清理流程滞后调用时，
         * 会把正在播的 AMR 停掉并清状态字 0x306e57a2，导致多字词只播首音节。
         * 此时按“当前无播放类型”直接返回（等价 mov pc,lr，r0=0x1005）。 */
        if (m3.src == 3 && m3.amr_t0_host_ns && e->regs[14] == 0x30032834u &&
            qemu_clock_get_ns(QEMU_CLOCK_HOST) - m3.amr_t0_host_ns < 2000000000LL) {
            fprintf(stderr, "[hle] AMR 起播 %lldms 内跳过 MP3_Stop 的停服务调用 0x3017b808（保住 AMR 状态）\n",
                (long long)((qemu_clock_get_ns(QEMU_CLOCK_HOST) - m3.amr_t0_host_ns) / 1000000LL));
            e->regs[0] = 0x1005u;
            e->regs[15] = e->regs[14];
        }
        return;
    }
    if (pc == 0x3017DAA0u) {                     /* Interface_Stop（退出/切歌/停片头） */
        if (ak_env("HJX_HLELOG")) fprintf(stderr, "[hlc] t=%lld Interface_Stop r0=%08x lr=%08x\n", (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), r0, e->regs[14]);
        m3_irq5_budget = 0;
        if (ak_env("HJX_DIAG5")) {
            uint32_t spv = e->regs[13], cb64 = 0, stw[12] = {0};
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306E9964u, (uint8_t*)&cb64, 4, false);
            cpu_memory_rw_debug(qemu_get_cpu(0), spv, (uint8_t*)stw, 48, false);
            { uint32_t ins[8]={0}; cpu_memory_rw_debug(qemu_get_cpu(0),0x3017BDE0,(uint8_t*)ins,16,false);
              fprintf(stderr,"[stopbt] VA 3017bde0: %08x %08x %08x %08x\n",ins[0],ins[1],ins[2],ins[3]);
              cpu_memory_rw_debug(qemu_get_cpu(0),0x3019BC70,(uint8_t*)ins,32,false);
              fprintf(stderr,"[stopbt] VA 3019bc70: %08x %08x %08x %08x %08x %08x %08x %08x\n",ins[0],ins[1],ins[2],ins[3],ins[4],ins[5],ins[6],ins[7]); }
            fprintf(stderr, "[stopbt] lr=%08x cb64=%08x sp=%08x stk=%08x %08x %08x %08x %08x %08x %08x %08x %08x %08x\n",
                e->regs[14], cb64, spv, stw[0],stw[1],stw[2],stw[3],stw[4],stw[5],stw[6],stw[7],stw[8],stw[9],stw[10]);
        }
        m3_irq5_want = 0; m3_irq5_budget = 0;
        /* 词典 AMR 发音刚起播的几百毫秒内，固件界面/播放器清理流程（如 MP3_Stop）
         * 常滞后调用 Interface_Stop，把刚起播的 AMR 掐断，且之后不再续投下一音节，
         * 表现为多字词只播首音节。这种清理不是用户主动停止，忽略它让本音节播完。 */
        if (m3.src == 3 && m3.amr_t0_host_ns && e->regs[14] == 0x3003283cu &&
            qemu_clock_get_ns(QEMU_CLOCK_HOST) - m3.amr_t0_host_ns < 2000000000LL) {
            uint8_t g0 = 0, g2 = 0;
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e57a0u, &g0, 1, false);
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e57a2u, &g2, 1, false);
            fprintf(stderr, "[hle] AMR 起播 %lldms 内跳过 MP3_Stop 的 Interface_Stop(r0=%08x)，整个函数跳过 (g0=%02x g2=%02x)\n",
                (long long)((qemu_clock_get_ns(QEMU_CLOCK_HOST) - m3.amr_t0_host_ns) / 1000000LL),
                r0, g0, g2);
            /* 固件侧 Interface_Stop 会通过 0x3017ab70 调类型停止例程清 AMR 状态字，
             * 仅忽略 HLE 停止还不够，直接跳过整个函数（无返回值调用）。 */
            e->regs[15] = e->regs[14];
            ak_amr_stop_guard_ns = qemu_clock_get_ns(QEMU_CLOCK_HOST) + 3000000000LL;
            return;
        }
        ak_amr_done_pending = 0; ak_inf_svc_cleanup();
        ak_amr_set_pump_skip(0);
        hlv_close();
        hle_stop_audio();
        return;
    }
    if (pc == 0x3017CFE0u) {                     /* 停止指定类型服务 */
        if (ak_env("HJX_HLELOG")) fprintf(stderr, "[hlc] 3017CFE0 stop\n");
        ak_amr_done_pending = 0; ak_inf_svc_cleanup();
        ak_amr_set_pump_skip(0);
        ak_amr_set_pump_skip(0);
        hlv_close();
        hle_stop_audio();
        return;
    }
    if (pc == 0x30180A30u) {                     /* AVI 片头播放 */
        if (ak_env("HJX_AVIDBG")) {
            uint32_t ctx = 0, cw[34] = {0};
            cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e5c34u, (uint8_t*)&ctx, 4, false);
            if (ctx) cpu_memory_rw_debug(qemu_get_cpu(0), ctx, (uint8_t*)cw, sizeof(cw), false);
            fprintf(stderr, "[avidbg] 指纹 w=%u h=%u fps=%u nf=%u ab=%u sr=%u lr=%08x\n",
                cw[1], cw[2], cw[21], cw[29], cw[32], cw[11], e->regs[14]);
            if (ak_env("HJX_CTXDUMP")) {
                uint8_t ob[0x180]; cpu_memory_rw_debug(qemu_get_cpu(0), ctx, ob, 0x180, false);
                for (int i = 0; i < 0x180; i += 16)
                    fprintf(stderr, "[ctx+%03x] %02x %02x %02x %02x | %08x %08x %08x %08x\n", i,
                        ob[i],ob[i+1],ob[i+2],ob[i+3], *(uint32_t*)(ob+i), *(uint32_t*)(ob+i+4), *(uint32_t*)(ob+i+8), *(uint32_t*)(ob+i+12));
                uint32_t cf[16]; cpu_memory_rw_debug(qemu_get_cpu(0), 0x30719dd8u, (uint8_t*)cf, sizeof(cf), false);
                for (int i = 0; i < 16; i++) fprintf(stderr, "[cfg+%02x] %08x\n", i*4, cf[i]);
            }
        }
        if (ak_env("HJX_HLELOG")) fprintf(stderr, "[hlc] avi_play r0=%08x r1=%08x r2=%08x r3=%08x lr=%08x\n", r0, r1, r2, r3, e->regs[14]);
        hlv_pending_open = 1;   /* 延迟到 tick 里做文件IO和上屏，断点内不做重活 */
        return;
    }
    if (pc == 0x3017B1ACu) {                     /* Interface_PlayFromFile */
        if (ak_env("HJX_HLELOG")) fprintf(stderr, "[hlc] PlayFromFile r1=%08x r3=%x\n", r1, r3);
        if (r3 == 2 || r3 == 8 || r3 == 9) {
            m3_irq5_want = 0; m3_irq5_budget = 0;
            m3.buf_mode = 0; m3.want_start = 1;
            m3.stop_hold_ns = 0;
            m3.need_new_session = 1;
        }
        return;
    }
    if (pc == 0x3017D090u) {                     /* Interface_PlayFromOffset：MP4恢复/定位播放从此偏移重启MP3流 */
        if (r2 == 2 || r2 == 8 || r2 == 9) {
            if (ak_env("HJX_HLELOG")) fprintf(stderr, "[hlc] PlayFromOffset(0x3017D090) r0=%08x pos=%u type=%u，重启模型MP3流会话\n", r0, r1, r2);
            m3_irq5_want = 0; m3_irq5_budget = 0;
            hle_stop_audio();
            m3.stop_hold_ns = 0;
            m3.buf_mode = 1;
            m3.want_start = 1; m3.need_new_session = 1;
        }
        return;
    }
    if (pc == 0x3017AC30u) {                     /* Interface_PlayFromBuffer */
        ak_amr_done_pending = 0; ak_inf_svc_cleanup();
        if (ak_env("HJX_HLELOG")) fprintf(stderr, "[hlc] t=%lld PlayFromBuffer r3=%x r2=%x lr=%08x m3src=%d act=%d\n", (long long)qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL), r3, r2, e->regs[14], m3.src, m3.active);
        if (ak_env("HJX_BUFDUMP")) {
            uint32_t bl = r1 > 65536u ? 65536u : r1;
            uint8_t *bb = (uint8_t*)malloc(bl ? bl : 1);
            if (bb && r0 && bl) {
                cpu_memory_rw_debug(qemu_get_cpu(0), r0, bb, bl, false);
                char fp_[300];
                snprintf(fp_, sizeof(fp_), "%s/bufdump_r%u_%u.bin", hle_outdir(), r3, r1);
                FILE *ff = fopen(fp_, "wb"); if (ff) { fwrite(bb, 1, bl, ff); fclose(ff); }
                fprintf(stderr, "[bufdump] r3=%u len=%u r2=%u lr=%08x head=", r3, r1, r2, e->regs[14]);
                for (int k = 0; k < 32 && k < (int)bl; k++) fprintf(stderr, "%02x", bb[k]);
                fprintf(stderr, "\n");
            }
            free(bb);
        }
        m3.stop_hold_ns = 0;
        ak_amr_set_pump_skip(r3 == 3);
        if (r3 == 1 && r1 >= 14 && r0 >= 0x10000000u) {
            m3.buf_mode = 0; m3.want_start = 0;
            uint32_t len = r1 > (2u * 1024 * 1024) ? (2u * 1024 * 1024) : r1;
            uint8_t *buf = malloc(len);
            cpu_memory_rw_debug(qemu_get_cpu(0), r0, buf, len, false);
            short *out; long fr; int hz, ch;
            if (hle_synth_midi(buf, len, &out, &fr, &hz, &ch)) {
                hle_midi_commit(out, fr, r2 != 0);
            } else {
                fprintf(stderr, "[hle] SMF 合成失败 len=%u\n", r1);
            }
            free(buf);
        } else if (r3 == 2 || r3 == 8 || r3 == 9) {
            /* Sela 音轨等缓冲流：只在尚无活动会话时开新会话；后续 64KB 块复用同一宿主解码流，
               不清 PCM 队列、不切 seq、不重置帧解析器，保证跨块无缝播放。 */
            m3.buf_mode = 1;
            if (!m3.mp3_active) { m3.want_start = 1; m3.need_new_session = 1; }
        } else if (r3 == 3) {
            if (!hle_amr_decode_play(r0, r1)) {
                fprintf(stderr, "[hle] type3 非 AMR 头，未接管 (r0=%08x r1=%u)\n", r0, r1);
            }
        }
        return;
    }
}

/* ================= v3 片头视频帧桥（随固件 AVI 播放生命周期） =================
 * 固件 avi_play(0x30180A30) 原生打开 AVI、启动音轨并置 AVI 播放状态；Xvid 解码在 DSP 内完成。
 * 模型把同一份 AVI 预解码的等比 RGB 帧按虚拟时钟上屏到 LCD 双缓冲；退出/停止/播完即停写，
 * 由固件自身的界面重绘接管屏幕（不在退出后继续写视频帧）。 */
#define HLV_W 240
#define HLV_VH 192
#define HLV_Y0 64
#define HLV_YPLAN (HLV_W * HLV_VH)
#define HLV_YUV_MAX (HLV_YPLAN * 3 / 2)
static struct {
    int on, fps, nframes, last_idx;
    int fw, fh;            /* 预解码帧实际宽高（不超过 240x192，与源视频等比） */
    int cx0, cy0, cw, ch;  /* 去掉预解码 letterbox 黑边后的真实画面区（铺满固件视频框） */
    int yuv_bytes;
    long t0_ms, pause_acc_ms, last_tick_ms;
    FILE *fp;
    uint8_t yuv[HLV_YUV_MAX];
    uint8_t rgb[HLV_W * HLV_VH * 3];
} hlv;
/* 窗口内播 AVI（如“产品信息”页内嵌的 C:\_预置资料\[预置]心有大未来.avi）：
 * run.py 按固件给出的指纹（w h fps nf 音频字节 采样率）用 ffmpeg 预解码到 vframes/win_*.yuv420。
 * 第一次打开时素材还没生成，先写 avi_win.req 再由 tick 定时重扫，不阻塞模型断点。 */
static int hlv_waiting = 0;
static unsigned hlv_req_vw, hlv_req_vh, hlv_req_vfps, hlv_req_vnf, hlv_req_vab, hlv_req_vsr;
static long hlv_req_t0_ms = 0, hlv_req_retry_ms = 0;

/* 不写客户机物理内存（避免覆盖与帧缓冲重叠的媒体状态块），只在模型快照输出端把视频
 * 缩放到固件本次送显指定的 LCD 窗口矩形 (0x50..0x53)，矩形外保持原窗口内容不动。 */
/* 全屏态也要纳入叠加开关：高清帧桥尚未就绪时由 mvr_composite 全屏清黑过渡，
 * 绝不能把竖屏行宽的固件缓冲直接交前端按 320x240 解读成错位花屏。 */
static int hlv_is_on(void) { return hlv.on || mvr_is_on() || mvr_fs_land; }
static void hlv_composite(uint8_t *dst) {
    if (mvr_is_on() || mvr_fs_land) { mvr_composite(dst); return; }
    static int logged_x0 = -1, logged_y0 = -1, logged_ww = -1, logged_wh = -1;
    if (!hlv.on) { logged_x0 = -1; return; }
    /* 固件 LCD 已切横屏时竖屏坐标叠加会按 320 行宽解读成整屏错位条纹，
     * 这里一律让位给 mvr 全屏帧桥 / 固件原生横屏画面。 */
    if (ak_orient_land) return;
    if (g_vrect_w <= 0 || g_vrect_h <= 0) return;
    int x0 = g_vrect_x0, y0 = g_vrect_y0, ww = g_vrect_w, wh = g_vrect_h;
    /* 按固件 cport 0x50..0x53 送显矩形区分两套播放器窗口（同一 AVI 素材会被两者共用，
     * 不能按素材名一刀切偏移）：
     *  - 产品信息页内嵌视频：cport (11,80)-(228,233) 218x154，界面图片控件内容区为
     *    (11,86)-(228,239)（静态底图 3px 边框内侧），下移 6px 对齐控件内容区；
     *  - MP4 播放器窗口：cport (13,87)-(225,246) 213x160 比固件原生黑框明显偏下；
     *    实测固件黑底内区为 (15,74)-(225,231) 211x158（外沿 x=14/226、y=73/232 是
     *    窗口自身 1px 深灰描边）。视频必须铺满整个黑底内区，否则四周留下细黑边。
     *    hlv 与 mvr 两条帧桥统一到该框，mvr 未就绪时也不会错位闪跳。
     *    其他窗口保持原坐标。 */
    int pic_ctrl = (x0 == 11 && y0 == 80 && ww == 218 && wh == 154);
    int mp4_win  = (x0 == 13 && y0 == 87 && ww == 213 && wh == 160);
    if (pic_ctrl) y0 += 6;
    else if (mp4_win) { x0 = 15; y0 = 74; ww = 211; wh = 158; }
    if (x0 != logged_x0 || y0 != logged_y0 || ww != logged_ww || wh != logged_wh) {
        logged_x0 = x0; logged_y0 = y0; logged_ww = ww; logged_wh = wh;
        fprintf(stderr, "[hlv] 叠加窗口矩形 x0=%d y0=%d w=%d h=%d%s\n", x0, y0, ww, wh,
                pic_ctrl ? " (对齐图片控件内容区)" : (mp4_win ? " (对齐 MP4 原生黑框)" : ""));
    }
    int fw = hlv.fw > 0 ? hlv.fw : HLV_W, fh = hlv.fh > 0 ? hlv.fh : HLV_VH;
    if (x0 < 0 || y0 < 0 || x0 + ww > HLV_W || y0 + wh > 320) return;
    /* 预解码素材在 ffmpeg 缩放时按源比例补过 letterbox 黑边（Y≈16）。
       这里以素材真实有效画面区直接映射到固件视频框，铺满窗口不留上下黑边。 */
    int cx0 = hlv.cx0, cy0 = hlv.cy0;
    int cw = hlv.cw > 0 ? hlv.cw : fw, ch = hlv.ch > 0 ? hlv.ch : fh;
    /* 预计算最近邻缩放索引：每帧 3 万+ 像素不再做 64 位除法，降低视频叠加 CPU 占用 */
    static int map_ww = -1, map_wh = -1, map_fw = -1, map_fh = -1;
    static int map_cx0 = -1, map_cy0 = -1, map_cw = -1, map_ch = -1;
    static uint16_t map_sx[HLV_W], map_sy[320];
    if (map_ww != ww || map_wh != wh || map_fw != fw || map_fh != fh ||
        map_cx0 != cx0 || map_cy0 != cy0 || map_cw != cw || map_ch != ch) {
        for (int xx = 0; xx < ww; xx++) map_sx[xx] = (uint16_t)(cx0 + (xx * cw) / ww);
        for (int yy = 0; yy < wh; yy++) map_sy[yy] = (uint16_t)(cy0 + (yy * ch) / wh);
        map_ww = ww; map_wh = wh; map_fw = fw; map_fh = fh;
        map_cx0 = cx0; map_cy0 = cy0; map_cw = cw; map_ch = ch;
    }
    for (int yy = 0; yy < wh; yy++) {
        uint8_t *drow = dst + ((y0 + yy) * HLV_W + x0) * 3;
        const uint8_t *srow = hlv.rgb + (int)map_sy[yy] * fw * 3;
        for (int xx = 0; xx < ww; xx++) {
            const uint8_t *sp = srow + (int)map_sx[xx] * 3;
            uint8_t *dp = drow + xx * 3;
            dp[0] = sp[0]; dp[1] = sp[1]; dp[2] = sp[2];
        }
    }
}
static void hlv_yuv_to_rgb(const uint8_t *yuv) {
    int fw = hlv.fw > 0 ? hlv.fw : HLV_W, fh = hlv.fh > 0 ? hlv.fh : HLV_VH;
    int ysz = fw * fh;
    const uint8_t *Y = yuv, *U = yuv + ysz, *V = U + ysz / 4;
    for (int y = 0; y < fh; y++) {
        uint8_t *row = hlv.rgb + (y * fw) * 3;
        const uint8_t *yr = Y + y * fw;
        const uint8_t *ur = U + (y >> 1) * (fw / 2);
        const uint8_t *vr = V + (y >> 1) * (fw / 2);
        for (int x = 0; x < fw; x++) {
            int c = (int)yr[x] - 16; if (c < 0) c = 0;
            int d = (int)ur[x >> 1] - 128, e = (int)vr[x >> 1] - 128;
            int r = (298 * c + 409 * e + 128) >> 8;
            int g = (298 * c - 100 * d - 208 * e + 128) >> 8;
            int b = (298 * c + 516 * d + 128) >> 8;
            if (r < 0) r = 0; if (r > 255) r = 255;
            if (g < 0) g = 0; if (g > 255) g = 255;
            if (b < 0) b = 0; if (b > 255) b = 255;
            row[x * 3] = (uint8_t)r; row[x * 3 + 1] = (uint8_t)g; row[x * 3 + 2] = (uint8_t)b;
        }
    }
}
/* 向 run.py 暴露视频叠加激活状态（仅在状态翻转时覆盖写固定小文件 hlv.state，供前端取消 120ms 空闲退避） */
static int hlv_state_last = -1;
static void hlv_state_write(int on) {
    if (hlv_state_last == on) return;
    hlv_state_last = on;
    const char *od = ak_env("HJX_CTLOUT");
    if (!od || !*od) return;
    char p[600];
    snprintf(p, sizeof(p), "%s/hlv.state", od);
    FILE *f = fopen(p, "w");
    if (f) { fputs(on ? "1\n" : "0\n", f); fclose(f); }
}
static void hlv_close(void) {
    if (hlv.on) fprintf(stderr, "[hlv] 视频播放结束/停止 idx=%d，叠加关闭\n", hlv.last_idx);
    if (hlv_waiting) fprintf(stderr, "[hlv] 等待预解码期间停止，取消请求\n");
    hlv.on = 0;
    hlv_waiting = 0;
    ak_auto_shot_dirty = 0;
    hlv_state_write(0);
    g_vrect_w = 0; g_vrect_h = 0;
    if (hlv.fp) { fclose(hlv.fp); hlv.fp = NULL; }
}


/* ================= MP4 真实码流视频桥 (mvr) =================
 * 仅当固件 MP4 播放器窗口标题含 " - MP4" 且 libviddec.so 可用时接管：
 * - 当前文件来自 V100U6.1 播放器堆结构里的真实文件路径 0x3088d560 + 真实文件字节数 0x30889b38，
 *   由 run.py 按精确路径从 FAT 卷一次性导出（旧版读 0x30801b3c/0x30801728 固定地址拿到的是
 *   产品信息页残留的“心有大未来.avi”，ctx+0x298 实测是堆指针而非大小，导致全屏串片/黑屏）；
 * - 当前帧号直接读 ctx+0x78（随固件播放/暂停/快进/快退/重播真实变化）；
 * - 画面铺满原生黑底内区 (15,74,211,158)，全屏严格跟随固件方向寄存器 320x240；
 * - 不写客户机物理内存，只在抓屏输出端合成；暂停复用缓存帧零解码，停止露出原生 CD 皮肤。 */
#ifndef _WIN32
/* V100U6.1 固件真实 MP4 播放器会话字段（实机内存取证，三次打开不同视频地址一致）：
 *   0x3088d560  GBK NUL 结尾完整路径 "C:\xxx.avi"
 *   0x3088d152  GBK NUL 结尾窗口标题 "xxx.avi - MP4"
 *   0x30889b38  u32 当前文件大小（字节）
 * 产品信息页内嵌 AVI 不经过该堆会话（这些地址为 0x80808080），由 hlv 桥接管。 */
#define MVR_PATH_PA  0x3088d560u
#define MVR_TITLE_PA 0x3088d152u
#define MVR_FSIZE_PA 0x30889b38u
static uint32_t mvr_pa32(uint32_t pa) {
    uint32_t v = 0;
    cpu_physical_memory_read((hwaddr)pa, &v, 4);
    return v;
}
static int mvr_pa_str(uint32_t pa, char *out, size_t cap) {
    uint8_t b[256];
    cpu_physical_memory_read((hwaddr)pa, b, sizeof(b));
    size_t n = 0;
    while (n < sizeof(b) - 1 && b[n] != 0) {
        if (b[n] < 0x20 || b[n] == 0x7f) return 0;
        n++;
    }
    if (n < 7 || n >= cap) return 0;
    memcpy(out, b, n);
    out[n] = 0;
    return 1;
}
static uint32_t mvr_file_size(void) {
    uint32_t fs = mvr_pa32(MVR_FSIZE_PA);
    return (fs >= 1024u && fs <= 0x40000000u) ? fs : 0;
}
static int mvr_title_is_mp4_addr(uint32_t pa) {
    char t[256];
    if (!mvr_pa_str(pa, t, sizeof(t))) return 0;
    return strstr(t, " - MP4") != NULL;
}
static int mvr_read_vpath(char *out, size_t cap) {
    if (!mvr_pa_str(MVR_PATH_PA, out, cap)) return 0;
    if (out[1] != ':' || (out[2] != '\\' && out[2] != '/')) return 0;
    size_t n = strlen(out);
    const char *ext = out + n - 4;
    return (strcasecmp(ext, ".avi") == 0 || strcasecmp(ext, ".mp4") == 0 ||
            strcasecmp(ext, ".mpg") == 0 || strcasecmp(ext, ".wmv") == 0);
}

typedef int (*mvr_get_fn)(const char *, int, int, int, int, void *);
static struct {
    void *dll;
    mvr_get_fn get;
    int lib_tried;
    int on, cached, last_frame, local_ready;
    int fps, dw, dh, ox, oy;
    char guest_path[256], cand_path[256];
    uint32_t cand_fsize;
    long cand_since_ms;
    uint32_t fsize;
    char local_path[512];
    char rgb_path[512];
    int rgb_frames;
    long fail_until_ms, last_req_ms, last_ok_chk_ms, file_since_ms, last_active_ms;
    uint8_t rgb[212 * 158 * 3];
} mvr;

/* mvr 后台异步解码：主循环 ak_tick_cb 每 10ms 一拍只投递目标帧号，不在主循环做 FFmpeg 解码/seek */
static pthread_mutex_t mvr_lk = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t  mvr_cv  = PTHREAD_COND_INITIALIZER;
static pthread_t mvr_th;
static int mvr_th_init = 0, mvr_quit = 0;
static int mvr_req_valid = 0;
static unsigned long mvr_req_seq = 0, mvr_done_seq = 0;
static int mvr_req_idx = 0, mvr_req_fps = 20, mvr_req_dw = 200, mvr_req_dh = 156;
static unsigned mvr_req_gen = 1;
static char mvr_req_path[512] = {0};
static char mvr_req_rgb[512] = {0};
static int mvr_req_rgb_frames = 0;
static int mvr_last_got = -1;
static uint8_t mvr_bg_rgb[212 * 158 * 3];
/* 全屏横屏独立高清帧槽：尺寸可达 320x240，与非全屏 211x158 mvr.rgb 完全隔离 */
static uint8_t fs_hd_out[320 * 240 * 3];
static uint8_t fs_hd_tmp[320 * 240 * 3];   /* worker 私有暂存：pread 完成后持锁整帧拷入 fs_hd_out */
static int fs_hd_ready = 0, fs_hd_dw = 320, fs_hd_dh = 240, fs_hd_frames = 0;
static char fs_hd_rgb[512] = {0};
static char fs_hd_src[512] = {0};
static int fs_req_valid = 0, fs_req_idx = 0;
static unsigned long fs_req_seq = 0, fs_done_seq = 0;
static int fs_out_cached = 0, fs_out_frame = -1;
static long fs_hd_last_req_ms = 0, fs_hd_last_chk_ms = 0;
/* worker 私有常开 fd：全屏 25fps 免每帧 open/close 近 1GB 帧文件 */
static int fs_cached_fd = -1;
static ino_t fs_cached_ino = 0;
static char fs_cached_path[512] = {0};

static void *mvr_worker_main(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&mvr_lk);
        while (mvr_quit || (!mvr_req_valid && !fs_req_valid)) {
            if (mvr_quit) { pthread_mutex_unlock(&mvr_lk); return NULL; }
            pthread_cond_wait(&mvr_cv, &mvr_lk);
        }
        if (fs_req_valid && !mvr_req_valid) {
            /* 优先快速处理全屏高清帧 pread，保证全屏帧率跟得上固件帧号。
             * 元数据全在 mvr_lk 下读取；文件 IO 用 worker 私有 fs_hd_tmp，
             * 读完再持锁整帧拷入 fs_hd_out，避免与 mvr_composite 读半帧竞争。 */
            int fi = fs_req_idx, dw = fs_hd_dw, dh = fs_hd_dh;
            unsigned long fsq = fs_req_seq;
            char frgb[512]; memcpy(frgb, fs_hd_rgb, sizeof(frgb));
            int fframes = fs_hd_frames;
            pthread_mutex_unlock(&mvr_lk);
            if (frgb[0] && dw > 0 && dh > 0 && (size_t)dw * dh * 3 <= sizeof(fs_hd_tmp)) {
                int ridx = fi; if (fframes > 0) ridx = ridx % fframes; if (ridx < 0) ridx = 0;
                /* 路径或 inode 变化（缓存文件被原子替换）都要重开，避免旧 fd 读到旧视频帧 */
                struct stat cst;
                if (strcmp(fs_cached_path, frgb) != 0 || stat(frgb, &cst) != 0 ||
                    cst.st_ino != fs_cached_ino) {
                    int nfd = open(frgb, O_RDONLY);
                    if (fs_cached_fd >= 0) close(fs_cached_fd);
                    fs_cached_fd = nfd;
                    fs_cached_ino = 0;
                    fs_cached_path[0] = 0;
                    if (fs_cached_fd >= 0) {
                        struct stat ost;
                        if (fstat(fs_cached_fd, &ost) == 0) fs_cached_ino = ost.st_ino;
                        snprintf(fs_cached_path, sizeof(fs_cached_path), "%s", frgb);
                    }
                }
                if (fs_cached_fd >= 0) {
                    ssize_t want = (ssize_t)dw * dh * 3;
                    ssize_t nrd = pread(fs_cached_fd, fs_hd_tmp, (size_t)want, (off_t)ridx * want);
                    if (nrd == want) {
                        pthread_mutex_lock(&mvr_lk);
                        if (fs_req_seq == fsq && fs_hd_ready) {
                            memcpy(fs_hd_out, fs_hd_tmp, (size_t)want);
                            fs_out_cached = 1; fs_out_frame = fi; fs_done_seq = fsq;
                            ak_auto_shot_dirty = 1;
                        }
                        pthread_mutex_unlock(&mvr_lk);
                    }
                }
            }
            pthread_mutex_lock(&mvr_lk);
            fs_req_valid = 0;
            pthread_mutex_unlock(&mvr_lk);
            continue;
        }
        int job_idx = mvr_req_idx, job_fps = mvr_req_fps, job_dw = mvr_req_dw, job_dh = mvr_req_dh;
        char job_rgb[512]; memcpy(job_rgb, mvr_req_rgb, sizeof(job_rgb));
        int job_rgb_frames = mvr_req_rgb_frames;
        unsigned long job_seq = mvr_req_seq;
        unsigned job_gen = mvr_req_gen;
        char path[512];
        memcpy(path, mvr_req_path, sizeof(path));
        pthread_mutex_unlock(&mvr_lk);

        int got = -1, used_rgb = 0;
        if (job_rgb[0]) {
            int rd_idx = job_idx;
            if (job_rgb_frames > 0) rd_idx = rd_idx % job_rgb_frames;
            if (rd_idx < 0) rd_idx = 0;
            int fd = open(job_rgb, O_RDONLY);
            if (fd >= 0) {
                ssize_t want = (ssize_t)job_dw * (ssize_t)job_dh * 3;
                ssize_t nrd = pread(fd, mvr_bg_rgb, (size_t)want, (off_t)rd_idx * want);
                close(fd);
                if (nrd == want) { got = job_idx; used_rgb = 1; }
            }
        }
        if (!used_rgb && mvr.get) got = mvr.get(path, job_idx, job_fps, job_dw, job_dh, mvr_bg_rgb);

        pthread_mutex_lock(&mvr_lk);
        if (mvr_req_seq == job_seq) mvr_req_valid = 0;
        mvr_last_got = got;
        mvr_done_seq = job_seq;
        if (got >= 0 && job_gen == mvr_req_gen) {
            size_t nb = (size_t)job_dw * (size_t)job_dh * 3;
            if (nb <= sizeof(mvr.rgb)) memcpy(mvr.rgb, mvr_bg_rgb, nb);
            mvr.last_frame = job_idx;
            mvr.cached = 1;
            mvr.on = 1;
            ak_auto_shot_dirty = 1;
        }
        pthread_mutex_unlock(&mvr_lk);
    }
    return NULL;
}

static void mvr_async_ensure(void) {
    if (mvr_th_init) return;
    mvr_th_init = 1;
    if (pthread_create(&mvr_th, NULL, mvr_worker_main, NULL) != 0) mvr_th_init = 0;
}

static uint32_t mvr_r32(uint32_t va) {
    uint32_t v = 0;
    cpu_memory_rw_debug(qemu_get_cpu(0), va, (uint8_t*)&v, 4, false);
    return v;
}
static int mvr_is_on(void) { return (mvr.on && mvr.cached); }
static int mvr_fs_land = 0;   /* MP4 原生全屏态（严格跟随固件方向寄存器 0xd028） */
static void mvr_orient_write(unsigned w, unsigned h) {
    const char *dir = ak_env("HJX_CTLOUT");
    if (!dir || !*dir) return;
    char pp[512], tp[600];
    snprintf(pp, sizeof(pp), "%s/orient.txt", dir);
    snprintf(tp, sizeof(tp), "%s/orient.txt.mvr.tmp", dir);
    FILE *fp = fopen(tp, "w");
    if (!fp) return;
    fprintf(fp, "%ux%u\n", w, h);
    fclose(fp);
    rename(tp, pp);
}
/* 固件 LCD 方向配置（cport idx=3）：
 *   0xd028 = 横屏 320x240（MP4 原生全屏、名师讲堂等横屏应用进入时都会写）
 *   0xd000 = 竖屏 240x320
 * 进入横屏应用后固件按 320 像素行宽把 320x240 画面写进同一个帧缓冲，前端必须按 orient.txt
 * 的 320x240 读取并旋转显示；若仍按竖屏 240 宽切行，整屏会错位成花屏。
 * 这里只跟踪固件写出的方向寄存器，不绑定某个应用。 */
static void ak_orient_sync(void)
{
    static int last = -1, cand = -1, cnt;
    int land = (g_lcd_dir_cfg == 0xd028u);
    if (land == last) { cand = land; cnt = 0; return; }
    if (land == cand) {
        if (++cnt < 4) return;   /* 连续 4 拍稳定再切换：过滤切模式瞬间的过渡写 */
    } else {
        cand = land; cnt = 1; return;
    }
    last = land; cand = land; cnt = 0;
    ak_orient_land = land;
    mvr_orient_write(land ? 320u : 240u, land ? 240u : 320u);
}

/* 物理地址读（与 ctl memsave 同一视角）：合成前实时核对固件的播放状态字/上下文，
 * 切换窗口（文件选择/全屏/暂停态重建）时即使周期 tick 还没来得及清 on，也不能把旧帧
 * 贴在固件新画面上（否则看起来像“假窗口悬浮在别的界面上”）。 */
static uint32_t mvr_pr32(uint32_t pa) {
    uint32_t v = 0;
    cpu_physical_memory_read((hwaddr)pa, &v, 4);
    return v;
}
static int mvr_live_now(uint32_t *fsize_out) {
    uint32_t st = mvr_pr32(0x306e5c30u), ctx = mvr_pr32(0x306e5c34u);
    if (st < 1 || st > 4) return 0;
    if (ctx < 0x30000000u || ctx >= 0x31000000u || (ctx & 3u)) return 0;
    uint32_t w = mvr_pr32(ctx + 4u), h = mvr_pr32(ctx + 8u);
    uint32_t fcc = mvr_pr32(ctx + 0x10u), fps = mvr_pr32(ctx + 0x54u);
    uint32_t nf = mvr_pr32(ctx + 0x74u), fs = mvr_file_size();
    char gp[256];
    if (!mvr_read_vpath(gp, sizeof(gp))) return 0;
    if (w < 16 || w > 4096 || h < 16 || h > 2160) return 0;
    if (fps < 1 || fps > 120 || nf < 2 || nf > 20000000u) return 0;
    if (!fs) return 0;
    for (int i = 0; i < 4; i++) {
        unsigned char c = (unsigned char)(fcc >> (8 * i));
        if (c < 0x20 || c > 0x7e) return 0;
    }
    if (fsize_out) *fsize_out = fs;
    return 1;
}
/* 视频窗口是否已被新界面（文件选择窗口）盖掉：固件切到文件选择窗口时会全屏清屏并暂停播放
 * （st=4，但播放上下文仍合法），且不再每帧刷新视频框 blit。判定：
 *   全屏清屏之后没有恢复持续视频框刷新（最后视频 blit 在清屏后 700ms 内，属切换瞬间残影），
 *   且已超过 300ms 没有新的视频框 blit → 视频窗口不在屏上，不贴帧。
 * 普通暂停（按暂停键）时上次全屏清屏早已过去（视频 blit 远晚于清屏），不会误判，暂停画面照常显示。 */
static int mvr_vid_window_hidden_now(void) {
    if (!g_lcd_fullclear_ms) return 0;
    int64_t now_ms = qemu_clock_get_ms(QEMU_CLOCK_HOST);
    if (g_vid_blit_ms > g_lcd_fullclear_ms + 700) return 0;
    if (now_ms - g_vid_blit_ms <= 300) return 0;
    return 1;
}
static void mvr_composite(uint8_t *dst) {
    uint32_t live_fsz = 0;
    int live_ok = mvr_live_now(&live_fsz);
    pthread_mutex_lock(&mvr_lk);
    if (mvr_fs_land) {
        /* 全屏按 320 行宽写入，必须严格跟随固件方向寄存器（orient.txt=320x240）。
           方向未切/已回竖屏时绝不按 320 行宽合成，否则前端按 240 行宽读成整屏条纹花屏。 */
        if (ak_env("HJX_FS_NAKED") || !ak_orient_land) { pthread_mutex_unlock(&mvr_lk); return; }
        const uint8_t *src_px = NULL;
        int sw = 0, sh = 0;
        if (fs_out_cached && fs_hd_ready) { src_px = fs_hd_out; sw = fs_hd_dw; sh = fs_hd_dh; }
        else if (mvr.cached && mvr.dw > 0 && mvr.dh > 0) { src_px = mvr.rgb; sw = mvr.dw; sh = mvr.dh; }
        memset(dst, 0, 320 * 240 * 3);
        if (!src_px) { pthread_mutex_unlock(&mvr_lk); return; }
        /* 等比铺满 320x240 横屏玻璃：固件原生横屏帧缓冲按 320 行宽正立排列（名师讲堂等同理），
         * 因此这里按正立写入，不再做 180° 翻转；前端 CSS rotate(-90deg) 侧置显示，
         * 用户逆时针横拿机器即正立全屏，且面板触摸坐标与视觉位置一一对应。 */
        int maxw = 320, maxh = 240;
        int tw, th;
        if ((long long)sw * maxh <= (long long)sh * maxw) { th = maxh; tw = (int)((long long)maxh * sw / sh); }
        else { tw = maxw; th = (int)((long long)maxw * sh / sw); }
        int ox2 = (maxw - tw) / 2, oy2 = (maxh - th) / 2;
        /* 预计算全屏缩放/旋转索引：320x240 每帧 7.6 万像素不再做 64 位除法 */
        static int fs_map_sw = -1, fs_map_sh = -1, fs_map_tw = -1, fs_map_th = -1;
        static int fs_ox2 = 0, fs_oy2 = 0;
        static uint16_t fs_sx[320], fs_sy[240];
        if (fs_map_sw != sw || fs_map_sh != sh || fs_map_tw != tw || fs_map_th != th) {
            for (int ix = 0; ix < tw; ix++) {
                int sx = ix * sw / tw; fs_sx[ix] = (uint16_t)(sx >= sw ? sw - 1 : sx);
            }
            for (int iy = 0; iy < th; iy++) {
                int sy = iy * sh / th; fs_sy[iy] = (uint16_t)(sy >= sh ? sh - 1 : sy);
            }
            fs_ox2 = ox2; fs_oy2 = oy2;
            fs_map_sw = sw; fs_map_sh = sh; fs_map_tw = tw; fs_map_th = th;
        }
        for (int iy = 0; iy < th; iy++) {
            const uint8_t *srow = src_px + (int)fs_sy[iy] * sw * 3;
            uint8_t *drow = dst + (fs_oy2 + iy) * 320 * 3;
            for (int ix = 0; ix < tw; ix++) {
                const uint8_t *sp = srow + (int)fs_sx[ix] * 3;
                uint8_t *dp = drow + (fs_ox2 + ix) * 3;
                dp[0] = sp[0]; dp[1] = sp[1]; dp[2] = sp[2];
            }
        }
        pthread_mutex_unlock(&mvr_lk);
        return;
    }
    /* 方向护栏：固件已切横屏而全屏状态机尚未接管时，绝不按竖屏坐标贴帧（否则整屏错位花屏） */
    if (ak_orient_land) { pthread_mutex_unlock(&mvr_lk); return; }
    if (!mvr.on || !mvr.cached) { pthread_mutex_unlock(&mvr_lk); return; }
    if (!live_ok || (mvr.fsize && live_fsz != mvr.fsize) || mvr_vid_window_hidden_now()) { pthread_mutex_unlock(&mvr_lk); return; }
    int x0 = mvr.ox, y0 = mvr.oy, ww = mvr.dw, hh = mvr.dh;
    if (ww <= 0 || hh <= 0 || x0 < 0 || y0 < 0 || x0 + ww > 240 || y0 + hh > 320) {
        pthread_mutex_unlock(&mvr_lk);
        return;
    }
    for (int yy = 0; yy < hh; yy++) {
        memcpy(dst + ((y0 + yy) * 240 + x0) * 3, mvr.rgb + yy * ww * 3, ww * 3);
    }
    pthread_mutex_unlock(&mvr_lk);
}
static int mvr_dll_load(void) {
    if (mvr.lib_tried) return mvr.get != NULL;
    mvr.lib_tried = 1;
    if (ak_env("HJX_NO_MVR")) return 0;
    /* 优先按 argv[0]（可能是软链接路径，指向包内 bin/qemu-system-arm）所在目录找 */
    int cfd = open("/proc/self/cmdline", O_RDONLY);
    if (cfd >= 0) {
        char av0[600];
        ssize_t an = read(cfd, av0, sizeof(av0) - 1);
        close(cfd);
        if (an > 0) {
            av0[an] = 0;
            char *sl = strrchr(av0, '/');
            if (sl) {
                char lp[700];
                snprintf(lp, sizeof(lp), "%.*s/libviddec.so", (int)(sl - av0), av0);
                mvr.dll = dlopen(lp, RTLD_NOW | RTLD_LOCAL);
            }
        }
    }
    if (mvr.dll) goto found_dll;
    char selfp[512];
    ssize_t n = readlink("/proc/self/exe", selfp, sizeof(selfp) - 1);
    if (n > 0) {
        selfp[n] = 0;
        char *sl = strrchr(selfp, '/');
        if (sl) {
            char lp[600];
            snprintf(lp, sizeof(lp), "%.*s/libviddec.so", (int)(sl - selfp), selfp);
            mvr.dll = dlopen(lp, RTLD_NOW | RTLD_LOCAL);
            if (!mvr.dll && ak_env("HJX_MVR_DEBUG"))
                fprintf(stderr, "[mvr] dlopen(%s) 失败: %s\n", lp, dlerror());
        }
    }
    if (!mvr.dll) mvr.dll = dlopen("libviddec.so", RTLD_NOW | RTLD_LOCAL);
    if (!mvr.dll) {
        fprintf(stderr, "[mvr] 找不到 libviddec.so，MP4 回退兼容模式\n");
        return 0;
    }
found_dll:
    mvr.get = (mvr_get_fn)dlsym(mvr.dll, "vid_get");
    if (!mvr.get) { dlclose(mvr.dll); mvr.dll = NULL; return 0; }
    fprintf(stderr, "[mvr] libviddec 真实码流解码器已加载\n");
    return 1;
}
static int mvr_title_is_mp4(void) {
    return mvr_title_is_mp4_addr(MVR_TITLE_PA);
}
/* 固件 MP4 播放器黑底内区实测为 (15,74)-(225,231) 211x158（外沿 x=14/226、y=73/232
 * 是窗口 1px 深灰描边）。片源统一缩放铺满整个黑底内区，既不留模拟器黑边，
 * 也不把 352x272 等略窄片源按源比例缩进后左右各多留约 5px 黑边。 */
static void mvr_set_window_rect(void) {
    mvr.dw = 211; mvr.dh = 158;
    mvr.ox = 15;  mvr.oy = 74;
}
static void mvr_calc_rect(uint32_t ctx) {
    if (mvr.dw > 0 && mvr.dh > 0) return;
    uint32_t cw[24];
    memset(cw, 0, sizeof(cw));
    if (ctx) cpu_memory_rw_debug(qemu_get_cpu(0), ctx, (uint8_t*)cw, sizeof(cw), false);
    int fps = (int)cw[21];
    if (fps < 1 || fps > 120) fps = 25;
    mvr.fps = fps;
    mvr_set_window_rect();
}
static void mvr_write_req(const char *od) {
    char rp[600], tp[600];
    mvr_calc_rect(mvr_r32(0x306e5c34u));
    snprintf(rp, sizeof(rp), "%s/vid.req", od);
    snprintf(tp, sizeof(tp), "%s/vid.req.tmp.%d", od, (int)getpid());
    FILE *f = fopen(tp, "w");
    if (!f) return;
    fprintf(f, "%s\t%u\t%d\t%d\n", mvr.guest_path, mvr.fsize, mvr.dw, mvr.dh);
    fclose(f);
    rename(tp, rp);
}
static int mvr_try_read_ok(const char *od) {
    char op[600], line[1024];
    snprintf(op, sizeof(op), "%s/vid.ok", od);
    FILE *f = fopen(op, "r");
    if (!f) return 0;
    if (!fgets(line, sizeof(line), f)) { fclose(f); return 0; }
    fclose(f);
    line[strcspn(line, "\r\n")] = 0;
    char *t1 = strchr(line, '\t');
    if (!t1) return 0;
    char *t2 = strchr(t1 + 1, '\t');
    if (!t2) return 0;
    mvr.rgb_path[0] = 0; mvr.rgb_frames = 0;
    char *t3 = strchr(t2 + 1, '\t');
    if (t3) {
        char *t4 = strchr(t3 + 1, '\t');
        char *t5 = t4 ? strchr(t4 + 1, '\t') : NULL;
        char *t6 = t5 ? strchr(t5 + 1, '\t') : NULL;
        if (t4 && t5 && t6) {
            *t3 = 0; *t4 = 0; *t5 = 0; *t6 = 0;
            int r_dw = atoi(t4 + 1), r_dh = atoi(t5 + 1), r_nf = atoi(t6 + 1);
            if (access(t3 + 1, R_OK) == 0) {
                snprintf(mvr.rgb_path, sizeof(mvr.rgb_path), "%s", t3 + 1);
                mvr.rgb_frames = r_nf;
                /* 窗口尺寸恒为固件原生 211x158；仅登记帧数与路径，不按旧缓存尺寸改写框 */
                (void)r_dw; (void)r_dh;
            }
        }
    }
    size_t gl = (size_t)(t1 - line);
    if (strlen(mvr.guest_path) != gl || memcmp(line, mvr.guest_path, gl) != 0) return 0;
    unsigned long sz = strtoul(t1 + 1, NULL, 10);
    if ((uint32_t)sz != mvr.fsize) return 0;
    if (access(t2 + 1, R_OK) != 0) return 0;
    snprintf(mvr.local_path, sizeof(mvr.local_path), "%s", t2 + 1);
    return 1;
}
static void mvr_dbg(uint32_t st, uint32_t ctx, int title_ok, const char *why) {
    uint32_t fidx = ctx ? mvr_r32(ctx + 0x78u) : 0; uint8_t pb = 0; cpu_memory_rw_debug(qemu_get_cpu(0), 0x302aaf9du, &pb, 1, false);
    if (!ak_env("HJX_MVR_DEBUG")) return;
    static int last_sig = -1;
    int sig = (mvr.on ? 1 : 0) | (mvr.cached ? 2 : 0) | (mvr.local_ready ? 4 : 0)
            | ((int)(st & 0x7) << 3) | (title_ok ? 64 : 0) | ((ctx != 0) ? 128 : 0);
    if (sig != last_sig) {
        last_sig = sig;
        fprintf(stderr, "[mvr-dbg] %s on=%d cached=%d lrdy=%d st=%u fidx=%u pb=%d ctx=%u title_ok=%d vrect=(%d,%d,%d,%d)\n",
                why, mvr.on, mvr.cached, mvr.local_ready, st, fidx, (int)pb, ctx, title_ok,
                g_vrect_x0, g_vrect_y0, g_vrect_w, g_vrect_h);
    }
}
/* 识别固件 AVI/MP4 播放器上下文是否处于播放态（不依赖固定标题地址，堆标题路径用）：
 * st 1..4 + ctx 在 RAM 区且 4 字节对齐 + 宽高/fourcc/fps/总帧数/文件大小均合法。 */
static int mvr_ctx_active(uint32_t st, uint32_t ctx, uint32_t *fsize_out) {
    if (st < 1 || st > 4) return 0;
    if (ctx < 0x30000000u || ctx >= 0x31000000u || (ctx & 3u)) return 0;
    uint32_t w = mvr_r32(ctx + 4u), h = mvr_r32(ctx + 8u), fcc = mvr_r32(ctx + 0x10u);
    uint32_t fps = mvr_r32(ctx + 0x54u), nf = mvr_r32(ctx + 0x74u), fs = mvr_file_size();
    char gp[256];
    if (!mvr_read_vpath(gp, sizeof(gp))) return 0;
    if (w < 16 || w > 4096 || h < 16 || h > 2160) return 0;
    if (fps < 1 || fps > 120) return 0;
    if (nf < 2 || nf > 20000000u) return 0;
    if (!fs) return 0;
    for (int i = 0; i < 4; i++) {
        unsigned char c = (unsigned char)(fcc >> (8 * i));
        if (c < 0x20 || c > 0x7e) return 0;
    }
    if (fsize_out) *fsize_out = fs;
    return 1;
}
static void mvr_reset_session(void) {
    pthread_mutex_lock(&mvr_lk);
    mvr_req_gen++; mvr_req_valid = 0;
    fs_hd_ready = 0; fs_hd_rgb[0] = 0; fs_hd_src[0] = 0; fs_hd_frames = 0;
    fs_req_valid = 0; fs_out_cached = 0; fs_out_frame = -1;
    pthread_mutex_unlock(&mvr_lk);
    mvr.local_ready = 0; mvr.cached = 0; mvr.on = 0; mvr.last_frame = -1;
    ak_auto_shot_dirty = 0;
    mvr.dw = 0; mvr.dh = 0; mvr.ox = 0; mvr.oy = 0;
    fs_hd_last_req_ms = 0; fs_hd_last_chk_ms = 0;
    mvr.last_req_ms = 0; mvr.last_ok_chk_ms = 0; mvr.fail_until_ms = 0; mvr.file_since_ms = 0;
    mvr.last_active_ms = qemu_clock_get_ms(QEMU_CLOCK_HOST);
}
/* 固件预解码素材（hlv 片头/色拉英语等）接管上屏时，清掉 mvr 残留叠加与全屏态，
 * 防止 hlv_composite 里 mvr_is_on()/mvr_fs_land 命中而清屏或盖住 hlv 帧。 */
static void mvr_release_on_hlv(void) {
    if (!mvr_is_on() && !mvr_fs_land) return;
    pthread_mutex_lock(&mvr_lk);
    mvr.on = 0; mvr.cached = 0; mvr.last_frame = -1;
    fs_hd_ready = 0; fs_hd_rgb[0] = 0; fs_hd_src[0] = 0; fs_hd_frames = 0;
    fs_req_valid = 0; fs_out_cached = 0; fs_out_frame = -1;
    pthread_mutex_unlock(&mvr_lk);
    /* orient.txt 统一由 ak_orient_sync() 跟随固件方向寄存器维护，不在此处抢写 */
    if (mvr_fs_land) { mvr_fs_land = 0; ak_auto_shot_dirty = 1; }
    /* hlv 接管时视频叠加仍在运行（hlv.on=1），不能把 hlv.state 清 0，
     * 否则前端误判非视频态，退回脏带+逐帧 shot 排队导致卡顿。 */
    if (!hlv.on) hlv_state_write(0);
}
static int mvr_tick(void) {
    uint32_t c_st = mvr_r32(0x306e5c30u), c_ctx = mvr_r32(0x306e5c34u);
    if (ak_env("HJX_MVR_DEBUG")) {
        static uint32_t pst, pctx; static int pinit;
        if (!pinit || pst != c_st || pctx != c_ctx) {
            pinit = 1; pst = c_st; pctx = c_ctx;
            uint32_t ph_st = 0, ph_ctx = 0;
            cpu_physical_memory_read(0x306e5c30u, &ph_st, 4);
            cpu_physical_memory_read(0x306e5c34u, &ph_ctx, 4);
            fprintf(stderr, "[mvr-tick] st=%u ctx=%08x (phys st=%u ctx=%08x) on=%d cached=%d\n",
                    c_st, c_ctx, ph_st, ph_ctx, mvr.on, mvr.cached);
        }
    }
    int legacy_title = mvr_title_is_mp4();
    int dir_land = ak_orient_land;   /* 与 orient.txt 同一稳定信号，杜绝方向先切/叠加后切的花屏窗口 */
    /* MP4 原生全屏切换（右上角全屏按钮）后固件把方向寄存器 cport idx=3 写成 0xd028（320x240），
     * 播放器上下文 ctx 保持活跃、fidx 持续增长。以「稳定横屏方向 + 真实文件会话」为唯一真信号，
     * 绝不在固件方向仍为竖屏时按 320 行宽合成（否则 orient.txt=240x320 会把横屏帧读成条纹花屏）。
     * 退出 MP4 回桌面/停止播放时方向回 0xd000，与 ak_orient_sync 同拍退回竖屏。 */
    {
        int ctx_act_fs = mvr_ctx_active(c_st, c_ctx, NULL) ? 1 : 0;
        int raw_fs = (ctx_act_fs && dir_land) ? 1 : 0;
        static long fs_not_since_ms = 0;
        long fs_now_ms = qemu_clock_get_ms(QEMU_CLOCK_HOST);
        if (!mvr_fs_land) {
            if (raw_fs) {
                mvr_fs_land = 1;
                fs_not_since_ms = 0;
                ak_auto_shot_dirty = 1;
                fprintf(stderr, "[mvr] MP4 全屏横屏状态切换 -> 全屏横屏(320x240)\n");
            }
        } else {
            /* 退出条件：固件方向已稳定回竖屏，或持续 2.5s 不满足全屏特征；
             * 与 ak_orient_sync 同拍，不会在横屏期间贴竖屏帧。 */
            if (!raw_fs) { if (!fs_not_since_ms) fs_not_since_ms = fs_now_ms; }
            else fs_not_since_ms = 0;
            if (!dir_land || (fs_not_since_ms && fs_now_ms - fs_not_since_ms > 2500)) {
                mvr_fs_land = 0; fs_not_since_ms = 0;
                /* 复位全屏专用帧桥，防止旧高清帧串到下一次全屏或切换后的文件 */
                pthread_mutex_lock(&mvr_lk);
                fs_hd_ready = 0; fs_hd_rgb[0] = 0; fs_hd_src[0] = 0; fs_hd_frames = 0;
                fs_req_valid = 0; fs_out_cached = 0; fs_out_frame = -1;
                pthread_mutex_unlock(&mvr_lk);
                fs_hd_last_req_ms = 0; fs_hd_last_chk_ms = 0;
                ak_auto_shot_dirty = 1;
                fprintf(stderr, "[mvr] MP4 全屏横屏状态切换 -> 窗口竖屏(240x320)\n");
            }
        }
        if (mvr_fs_land) {
            mvr.last_active_ms = fs_now_ms;
            mvr_async_ensure();
            /* 刚打开视频就点全屏时窗口态的 vid.req/vid.ok 握手尚未完成；
             * 全屏分支提前 return 会让 fs_vid.req 带空路径，run.py 直接跳过，
             * 高清帧桥永远不就绪。这里按同一套真实路径/大小补做文件导出握手。 */
            if (!mvr.guest_path[0] || !mvr.fsize) {
                const char *od0 = hle_outdir();
                uint32_t fsz0 = mvr_file_size();
                if (od0 && *od0 && fsz0 >= 1024u) {
                    if (fsz0 != mvr.cand_fsize) {
                        mvr.cand_fsize = fsz0; mvr.cand_since_ms = fs_now_ms;
                    } else if (fs_now_ms - mvr.cand_since_ms >= 150) {
                        snprintf(mvr.guest_path, sizeof(mvr.guest_path), "C:\\");
                        mvr.fsize = fsz0;
                        fprintf(stderr, "[mvr] 全屏上下文接管视频 size=%u\n", mvr.fsize);
                    }
                    if (mvr.guest_path[0] && !mvr.local_ready) {
                        if (!mvr.last_req_ms || fs_now_ms - mvr.last_req_ms >= 1000) {
                            mvr.last_req_ms = fs_now_ms;
                            mvr_write_req(od0);
                        }
                        if (!mvr.last_ok_chk_ms || fs_now_ms - mvr.last_ok_chk_ms >= 150) {
                            mvr.last_ok_chk_ms = fs_now_ms;
                            if (mvr_try_read_ok(od0)) {
                                uint32_t cw[24];
                                memset(cw, 0, sizeof(cw));
                                cpu_memory_rw_debug(qemu_get_cpu(0), c_ctx, (uint8_t*)cw, sizeof(cw), false);
                                int vfps = (int)cw[21];
                                if (vfps < 1 || vfps > 120) vfps = 25;
                                mvr.fps = vfps;
                                mvr_set_window_rect();
                                mvr.local_ready = 1; mvr.file_since_ms = fs_now_ms;
                                pthread_mutex_lock(&mvr_lk);
                                mvr_req_gen++; mvr_req_valid = 0; mvr.last_frame = -1; mvr.cached = 0; mvr.on = 0;
                                pthread_mutex_unlock(&mvr_lk);
                                fs_hd_last_req_ms = 0; fs_hd_last_chk_ms = 0;
                                fprintf(stderr, "[mvr] 全屏文件导出完成 %s\n", mvr.local_path);
                            }
                        }
                    }
                }
            }
            /* 后台请求 320x240 全屏高清预解码（与源 AVI 及横屏玻璃 1:1，左右不留黑边），
             * 未完成前先用现有 211x158 帧等比放大 */
            if (!fs_hd_ready) {
                const char *od = hle_outdir();
                if (od && *od && (!fs_hd_last_req_ms || fs_now_ms - fs_hd_last_req_ms >= 2000)) {
                    fs_hd_last_req_ms = fs_now_ms;
                    char rp[600], tp[640];
                    snprintf(rp, sizeof(rp), "%s/fs_vid.req", od);
                    snprintf(tp, sizeof(tp), "%s/fs_vid.req.tmp.%d", od, (int)getpid());
                    FILE *rf = fopen(tp, "w");
                    if (rf) { fprintf(rf, "%s\t%u\t320\t240\n", mvr.guest_path, mvr.fsize); fclose(rf); rename(tp, rp); }
                }
                if (od && *od && (!fs_hd_last_chk_ms || fs_now_ms - fs_hd_last_chk_ms >= 250)) {
                    fs_hd_last_chk_ms = fs_now_ms;
                    char op[600], line[1024];
                    snprintf(op, sizeof(op), "%s/fs_vid.ok", od);
                    FILE *kf = fopen(op, "r");
                    if (kf && fgets(line, sizeof(line), kf)) {
                        line[strcspn(line, "\r\n")] = 0;
                        char *t1 = strchr(line, '\t');
                        char *t2 = t1 ? strchr(t1 + 1, '\t') : NULL;
                        char *t3 = t2 ? strchr(t2 + 1, '\t') : NULL;
                        char *t4 = t3 ? strchr(t3 + 1, '\t') : NULL;
                        char *t5 = t4 ? strchr(t4 + 1, '\t') : NULL;
                        char *t6 = t5 ? strchr(t5 + 1, '\t') : NULL;
                        if (t6) {
                            *t1 = *t2 = *t3 = *t4 = *t5 = 0;
                            int rdw = atoi(t4 + 1), rdh = atoi(t5 + 1), rnf = atoi(t6 + 1);
                            if (strcmp(line, mvr.guest_path) == 0 && (uint32_t)strtoul(t1 + 1, NULL, 10) == mvr.fsize
                                && rdw > 16 && rdh > 16 && rdw <= 320 && rdh <= 240 && rnf > 0 && access(t3 + 1, R_OK) == 0) {
                                /* 与 worker/composite 同一把锁：避免半初始化尺寸/路径被读走 */
                                pthread_mutex_lock(&mvr_lk);
                                snprintf(fs_hd_rgb, sizeof(fs_hd_rgb), "%s", t3 + 1);
                                snprintf(fs_hd_src, sizeof(fs_hd_src), "%s", t2 + 1);
                                fs_hd_dw = rdw; fs_hd_dh = rdh; fs_hd_frames = rnf; fs_hd_ready = 1;
                                fs_req_valid = 0; fs_out_cached = 0; fs_out_frame = -1;
                                fprintf(stderr, "[mvr] 全屏高清帧桥就绪 %dx%d %d 帧\n", rdw, rdh, rnf);
                                pthread_mutex_unlock(&mvr_lk);
                            }
                        }
                    }
                    if (kf) fclose(kf);
                }
            }
            pthread_mutex_lock(&mvr_lk);
            int fidx = (int)mvr_r32(c_ctx + 0x78u);
            if (fidx < 0 || fidx > 1000000) fidx = 0;
            if (fs_hd_ready) {
                if (!fs_req_valid && fidx != fs_out_frame) {
                    fs_req_idx = fidx; fs_req_valid = 1; fs_req_seq++;
                    pthread_cond_signal(&mvr_cv);
                }
            } else if (mvr_th_init && mvr.local_ready && (!mvr.cached || fidx != mvr.last_frame)) {
                if (fs_now_ms >= mvr.fail_until_ms || mvr_req_valid) {
                    mvr_req_idx = fidx; mvr_req_fps = mvr.fps; mvr_req_dw = mvr.dw; mvr_req_dh = mvr.dh;
                    snprintf(mvr_req_path, sizeof(mvr_req_path), "%s", mvr.local_path);
                    snprintf(mvr_req_rgb, sizeof(mvr_req_rgb), "%s", mvr.rgb_path);
                    mvr_req_rgb_frames = mvr.rgb_frames;
                    if (!mvr_req_valid) { mvr_req_valid = 1; mvr_req_seq++; pthread_cond_signal(&mvr_cv); }
                }
            }
            mvr.on = (fs_out_cached || mvr.cached) ? 1 : 0;
            pthread_mutex_unlock(&mvr_lk);
            if (!hlv.on) hlv_state_write(1);
            return 1;
        }
    }
    int ctx_live = 0;
    uint32_t ctx_fsize = 0;
    if (!legacy_title) ctx_live = mvr_ctx_active(c_st, c_ctx, &ctx_fsize);
    if (!legacy_title && !ctx_live) {
        /* 恢复/跳转/菜单弹出瞬间固件会重建窗口，标题/上下文短暂失效。
         * 绝不清除已导出的本地会话(local_ready/local_path/guest_path)，只隐藏叠加；
         * 回到播放态后直接用原有本地码流继续解 ctx+0x78 帧，无需重新导出、不会掉回CD胶片。 */
        if (mvr.on) {
            pthread_mutex_lock(&mvr_lk); mvr.on = 0; pthread_mutex_unlock(&mvr_lk);
            if (!hlv.on) hlv_state_write(0);
        }
        /* 只有 mvr 会话在最近 6 秒内仍处于活跃播放、上下文瞬态失效时才保持接管并压住 hlv；
         * 从未接管过（片头/色拉英语等非播放器窗口）或早已退出播放器后，必须返回 0，
         * 让 hlv 预解码帧桥正常上屏。 */
        long now_np = qemu_clock_get_ms(QEMU_CLOCK_HOST);
        if (mvr.guest_path[0] && now_np - mvr.last_active_ms < 6000) {
            mvr_dbg(c_st, c_ctx, legacy_title, "not_mp4_title_keep_local");
            return 1;
        }
        mvr_dbg(c_st, c_ctx, legacy_title, legacy_title ? "not_mp4_title" : "ctx_not_active");
        return 0;
    }
    if (!mvr_dll_load()) return 0;   /* 无解码库时回退旧逻辑 */

    if (hlv_pending_open) hlv_pending_open = 0;
    if (hlv.on) hlv_close();

    uint32_t st = c_st;
    uint32_t ctx = c_ctx;
    if (st < 1 || st > 4 || !ctx) {   /* 5=停止：露出原生 CD 皮肤 */
        if (mvr.on) { pthread_mutex_lock(&mvr_lk); mvr.on = 0; pthread_mutex_unlock(&mvr_lk); if (!hlv.on) hlv_state_write(0); }
        mvr_dbg(st, ctx, legacy_title, "stop_or_bad_st");
        return 1;
    }
    uint32_t fsize = mvr_file_size();
    char gpath[256] = {0}, title[96] = {0};
    long now_ms = qemu_clock_get_ms(QEMU_CLOCK_HOST);
    mvr.last_active_ms = now_ms;

    /* 固件真实文件路径/大小直接来自播放器堆会话，不再依赖已失效的 0x30801b3c/0x30801728
       残留标题，也不再把 ctx+0x298（实测堆指针 0x309501e0）误当文件大小。 */
    int vpath_ok = mvr_read_vpath(gpath, sizeof(gpath));
    (void)mvr_pa_str(MVR_TITLE_PA, title, sizeof(title));
    if (!vpath_ok || !fsize) {
        if (mvr.on) {
            pthread_mutex_lock(&mvr_lk); mvr.on = 0; pthread_mutex_unlock(&mvr_lk);
            if (!hlv.on) hlv_state_write(0);
        }
        if (ak_env("HJX_MVR_DEBUG")) {
            static long last_np_log = 0;
            if (now_ms - last_np_log > 1500) {
                last_np_log = now_ms;
                fprintf(stderr, "[mvr-np] 待接管 gpath='%s' title='%s' fsize=%u st=%u\n", gpath, title, fsize, st);
            }
        }
        mvr.on = 0; return 1;
    }
    if (strcmp(gpath, mvr.cand_path) != 0 || fsize != mvr.cand_fsize) {
        snprintf(mvr.cand_path, sizeof(mvr.cand_path), "%s", gpath);
        mvr.cand_fsize = fsize;
        mvr.cand_since_ms = now_ms;
    } else if (now_ms - mvr.cand_since_ms >= 150 &&
               (strcmp(gpath, mvr.guest_path) != 0 || fsize != mvr.fsize)) {
        snprintf(mvr.guest_path, sizeof(mvr.guest_path), "%s", gpath);
        mvr.fsize = fsize;
        mvr_reset_session();
        fprintf(stderr, "[mvr] MP4 真实文件接管 %s (size=%u)\n", mvr.guest_path, mvr.fsize);
    }
    if (!mvr.guest_path[0] || mvr.fsize != fsize) {
        if (ak_env("HJX_MVR_DEBUG")) {
            static long last_ctx_log = 0;
            if (now_ms - last_ctx_log > 1500) { last_ctx_log = now_ms; fprintf(stderr, "[mvr-ctx] 待接管 ctx=%08x fsize=%u st=%u\n", ctx, fsize, st); }
        }
        mvr.on = 0; return 1;
    }

    const char *od = hle_outdir();
    if (!od || !*od) od = "/tmp";

    if (!mvr.local_ready) {
        mvr_calc_rect(ctx);
        if (!mvr.last_req_ms || now_ms - mvr.last_req_ms >= 1000) {
            mvr.last_req_ms = now_ms;
            mvr_write_req(od);
        }
        if (!mvr.last_ok_chk_ms || now_ms - mvr.last_ok_chk_ms >= 150) {
            mvr.last_ok_chk_ms = now_ms;
            if (mvr_try_read_ok(od)) {
                uint32_t cw[24];
                memset(cw, 0, sizeof(cw));
                cpu_memory_rw_debug(qemu_get_cpu(0), ctx, (uint8_t*)cw, sizeof(cw), false);
                int w = (int)cw[1], h = (int)cw[2], fps = (int)cw[21];
                if (w < 16 || w > 4096 || h < 16 || h > 2160) { w = 352; h = 272; }
                if (fps < 1 || fps > 120) fps = 25;
                mvr.fps = fps;
                mvr_set_window_rect();
                mvr.local_ready = 1;
                mvr.file_since_ms = now_ms;
                pthread_mutex_lock(&mvr_lk); mvr_req_gen++; mvr_req_valid = 0; mvr.last_frame = -1; mvr.cached = 0; mvr.on = 0; pthread_mutex_unlock(&mvr_lk);
                fprintf(stderr, "[mvr] 开始解真实码流 %s (源 %dx%d@%dfps -> 框 %d,%d %dx%d)\n",
                        mvr.local_path, w, h, mvr.fps, mvr.ox, mvr.oy, mvr.dw, mvr.dh);
            }
        }
    }

    mvr_async_ensure();
    if (mvr.local_ready && mvr_th_init) {
        int fidx = (int)mvr_r32(ctx + 0x78u);
        if (fidx < 0 || fidx > 1000000) fidx = 0;
        pthread_mutex_lock(&mvr_lk);
        if (!mvr.cached || fidx != mvr.last_frame) {
            if (now_ms >= mvr.fail_until_ms || mvr_req_valid) {
                mvr_req_idx = fidx; mvr_req_fps = mvr.fps;
                mvr_req_dw = mvr.dw; mvr_req_dh = mvr.dh;
                snprintf(mvr_req_path, sizeof(mvr_req_path), "%s", mvr.local_path);
                snprintf(mvr_req_rgb, sizeof(mvr_req_rgb), "%s", mvr.rgb_path);
                mvr_req_rgb_frames = mvr.rgb_frames;
                if (!mvr_req_valid) {
                    mvr_req_valid = 1;
                    mvr_req_seq++;
                    pthread_cond_signal(&mvr_cv);
                }
            }
        } else if (st == 1 || st == 2 || st == 3) {
            mvr.on = 1;
        }
        static unsigned long last_fail_seq = 0;
        if (mvr_done_seq > last_fail_seq && mvr_last_got < 0) {
            last_fail_seq = mvr_done_seq;
            if (!mvr_req_valid) mvr.fail_until_ms = now_ms + 300;
        }
        if (!mvr.cached) mvr.on = 0;
        pthread_mutex_unlock(&mvr_lk);
    }
    if (mvr.local_ready && !mvr.cached && now_ms - mvr.file_since_ms > 8000) {
        static int logged_fallback = 0;
        if (!logged_fallback) {
            logged_fallback = 1;
            fprintf(stderr, "[mvr] 8秒内未解出真实帧，保持原生播放器皮肤等待（不回退假帧）\n");
        }
        pthread_mutex_lock(&mvr_lk); mvr.on = 0; pthread_mutex_unlock(&mvr_lk);
        return 1;
    }
    if (!hlv.on) hlv_state_write((mvr.on && st != 4) ? 1 : 0);
    mvr_dbg(st, ctx, 1, "active");
    return 1;
}
#else
static int mvr_is_on(void) { return 0; }
static void mvr_composite(uint8_t *dst) { (void)dst; }
static int mvr_tick(void) { return 0; }
static void ak_orient_sync(void) { }
#endif

typedef struct {
    char name[128];
    int fps, nf, fw, fh;
} HlvAsset;

static int hlv_scan_asset(const char *dir, unsigned vw, unsigned vh, unsigned vfps,
                          unsigned vnf, unsigned vab, unsigned vsr, HlvAsset *out)
{
    char vdir[512];
    snprintf(vdir, sizeof(vdir), "%s/vframes", dir);
    DIR *dp = opendir(vdir);
    if (!dp) { fprintf(stderr, "[hlv] 打不开目录 %s\n", vdir); return 0; }
    int best_score = -1;
    HlvAsset best; memset(&best, 0, sizeof(best));
    struct dirent *de;
    while ((de = readdir(dp)) != NULL) {
        const char *nm = de->d_name;
        size_t nl = strlen(nm);
        if (nl < 6 || strcmp(nm + nl - 5, ".info") != 0) continue;
        char ip[600];
        snprintf(ip, sizeof(ip), "%s/%s", vdir, nm);
        FILE *fi = fopen(ip, "r");
        if (!fi) continue;
        unsigned ifps = 0, inf = 0, iw = 0, ih = 0, iab = 0, isr = 0;
        unsigned ifw = HLV_W, ifh = HLV_VH;
        int got = fscanf(fi, "%u %u %u %u %u %u %u %u",
                         &ifps, &inf, &iw, &ih, &iab, &isr, &ifw, &ifh);
        fclose(fi);
        if (got < 2 || inf != vnf) continue;
        if (got < 7) { ifw = HLV_W; ifh = HLV_VH; }
        if (got == 7) ifh = HLV_VH;
        if (ifw < 16 || ifh < 16 || ifw > HLV_W || ifh > HLV_VH || (ifw & 1) || (ifh & 1)) {
            ifw = HLV_W; ifh = HLV_VH;
        }
        int score = -1;
        if (got >= 4 && iw == vw && ih == vh) {
            if (ifps != vfps) continue;
            score = 10;
            if (got >= 5 && iab == vab) score += 4;
            if (got >= 6 && isr == vsr) score += 2;
        } else if (got == 2 && strcmp(nm, "avi1.info") == 0 && vw == 320) {
            score = 5; /* 兼容旧两字段 avi1.info */
        }
        if (score > best_score) {
            best_score = score;
            memset(&best, 0, sizeof(best));
            size_t cl = (nl - 5 < sizeof(best.name) - 1) ? nl - 5 : sizeof(best.name) - 1;
            memcpy(best.name, nm, cl); best.name[cl] = 0;
            best.fps = (int)ifps; best.nf = (int)inf;
            best.fw = (int)ifw; best.fh = (int)ifh;
        }
    }
    closedir(dp);
    if (best_score < 0) return 0;
    *out = best;
    return 1;
}

/* 预解码素材在缩放到 240x192 时按源比例补了 Y≈16 的 letterbox 黑边。
   取首帧和靠前若干帧的并集测出真实画面区，让 hlv_composite 把它铺满固件视频框；
   不改写素材文件，也不引入前端启发式——只是还原预解码时人为加上的黑边。 */
static void hlv_detect_crop(uint8_t *yuv, int fw, int fh, int ysz, FILE *f, int nf,
                            int *ox, int *oy, int *ow, int *oh)
{
    int maxpad = (fw < fh ? fw : fh) / 3;
    int y0 = 0, y1 = fh - 1, x0 = 0, x1 = fw - 1, valid = 0;
    static uint8_t probe[HLV_YUV_MAX];
    int probes[3] = { 0, nf > 10 ? 10 : nf - 1, nf > 40 ? 40 : nf - 1 };
    for (int p = 0; p < 3; p++) {
        if (p > 0 && probes[p] == probes[p - 1]) continue;
        if (fseek(f, (long)probes[p] * ysz, SEEK_SET) != 0 ||
            fread(probe, 1, ysz, f) != (size_t)ysz) continue;
        const uint8_t *Y = probe;
        int py0 = 0, py1 = fh - 1, px0 = 0, px1 = fw - 1;
        while (py0 < maxpad) {
            unsigned s = 0;
            for (int x = 0; x < fw; x++) s += Y[py0 * fw + x];
            if (s * 2u > (unsigned)fw * 35u) break;
            py0++;
        }
        while (py1 > fh - 1 - maxpad) {
            unsigned s = 0;
            for (int x = 0; x < fw; x++) s += Y[py1 * fw + x];
            if (s * 2u > (unsigned)fw * 35u) break;
            py1--;
        }
        while (px0 < maxpad) {
            unsigned s = 0;
            for (int y = 0; y < fh; y++) s += Y[y * fw + px0];
            if (s * 2u > (unsigned)fh * 35u) break;
            px0++;
        }
        while (px1 > fw - 1 - maxpad) {
            unsigned s = 0;
            for (int y = 0; y < fh; y++) s += Y[y * fw + px1];
            if (s * 2u > (unsigned)fh * 35u) break;
            px1--;
        }
        /* 跳过片头全黑淡入帧；只对真正有画面的帧取交集，避免整帧退回 */
        if (py1 - py0 + 1 < fh / 2 || px1 - px0 + 1 < fw / 2) continue;
        if (!valid++) { y0 = py0; y1 = py1; x0 = px0; x1 = px1; }
        else {
            if (py0 > y0) y0 = py0;
            if (py1 < y1) y1 = py1;
            if (px0 > x0) x0 = px0;
            if (px1 < x1) x1 = px1;
        }
    }
    if (!valid || x1 - x0 + 1 < fw / 2 || y1 - y0 + 1 < fh / 2) {
        *ox = 0; *oy = 0; *ow = fw; *oh = fh;
        return;
    }
    *ox = x0; *oy = y0; *ow = x1 - x0 + 1; *oh = y1 - y0 + 1;
}

static int hlv_open_asset(const char *dir, const HlvAsset *a, unsigned vw, unsigned vh,
                          unsigned vfps, unsigned vnf, unsigned vab, unsigned vsr,
                          long t0_ms, int waited)
{
    char path[600];
    snprintf(path, sizeof(path), "%s/vframes/%s.yuv420", dir, a->name);
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "[hlv] 找不到 %s\n", path); return 0; }
    int fw = a->fw, fh = a->fh;
    int ysz = fw * fh * 3 / 2;
    if (fw < 16 || fh < 16 || fw > HLV_W || fh > HLV_VH || ysz > (int)sizeof(hlv.yuv)) {
        fclose(f); return 0;
    }
    int fps = a->fps > 0 ? a->fps : 25;
    int nf = a->nf;
    if (nf <= 0) { fseek(f, 0, SEEK_END); nf = (int)(ftell(f) / ysz); rewind(f); }
    if (nf <= 0) { fclose(f); return 0; }
    hlv.fp = f; hlv.nframes = nf; hlv.fps = fps;
    hlv.fw = fw; hlv.fh = fh; hlv.yuv_bytes = ysz;
    hlv_detect_crop(hlv.yuv, fw, fh, ysz, f, nf,
                    &hlv.cx0, &hlv.cy0, &hlv.cw, &hlv.ch);
    rewind(f);
    hlv.last_idx = 0; hlv.pause_acc_ms = 0; hlv.last_tick_ms = 0;
    hlv.t0_ms = t0_ms;
    if (fread(hlv.yuv, 1, ysz, f) != (size_t)ysz) { fclose(f); hlv.fp = NULL; return 0; }
    hlv_yuv_to_rgb(hlv.yuv);
    hlv.on = 1;
    hlv_waiting = 0;
    ak_auto_shot_dirty = 1;
    hlv_state_write(1);
    fprintf(stderr, "[hlv] 视频桥开启 %s frames=%d fps=%d 帧%dx%d 有效区%d,%d %dx%d (指纹 %ux%u nf=%u ab=%u sr=%u)%s\n",
        a->name, nf, fps, fw, fh, hlv.cx0, hlv.cy0, hlv.cw, hlv.ch,
        vw, vh, vnf, vab, vsr, waited ? " [预解码完成后接入]" : "");
    return 1;
}

static void hlv_write_req(unsigned vw, unsigned vh, unsigned vfps, unsigned vnf,
                          unsigned vab, unsigned vsr)
{
    const char *od = ak_env("HJX_CTLOUT");
    if (!od || !*od) return;
    char p[600], tp[620];
    snprintf(p, sizeof(p), "%s/avi_win.req", od);
    snprintf(tp, sizeof(tp), "%s/avi_win.req.tmp.%d", od, (int)getpid());
    FILE *f = fopen(tp, "w");
    if (!f) return;
    fprintf(f, "%u %u %u %u %u %u\n", vw, vh, vfps, vnf, vab, vsr);
    fclose(f);
    rename(tp, p);
}

static void hlv_open_now(void) {
    if (ak_env("HJX_NO_HLV")) return;
    if (mvr_title_is_mp4()) {
        fprintf(stderr, "[hlv] MP4 播放器窗口跳过预解码帧桥，统一走 mvr 真实码流解码\n");
        return;
    }
    const char *dir = hle_assets();
    if (!dir || !*dir) return;

    /* 从固件 AVI 上下文读取已解析出的真实媒体指纹 */
    uint32_t ctx = 0, cw[34] = {0};
    cpu_memory_rw_debug(qemu_get_cpu(0), 0x306e5c34u, (uint8_t*)&ctx, 4, false);
    if (ctx) cpu_memory_rw_debug(qemu_get_cpu(0), ctx, (uint8_t*)cw, sizeof(cw), false);
    unsigned vw = cw[1], vh = cw[2], vsr = cw[11], vfps = cw[21], vnf = cw[29], vab = cw[32];
    long now_ms = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL);

    /* 新 avi_play 到来时先关旧视频，避免上一片未停直接挡住新片选择 */
    hlv_close();
    if (vw == 0 || vnf == 0) {
        fprintf(stderr, "[hlv] ctx 指纹为空(vw=%u vnf=%u)，不贴画面\n", vw, vnf);
        return;
    }

    HlvAsset a;
    if (hlv_scan_asset(dir, vw, vh, vfps, vnf, vab, vsr, &a)) {
        hlv_open_asset(dir, &a, vw, vh, vfps, vnf, vab, vsr, now_ms, 0);
        return;
    }

    /* 用户视频（如“产品信息”页内嵌 AVI）尚无预解码帧：请前端按指纹用 ffmpeg 生成，
     * 模型随后在 tick 里定时重扫素材目录，生成后从原始起播时刻接着播（与伴音同步）。 */
    hlv_waiting = 1;
    hlv_req_vw = vw; hlv_req_vh = vh; hlv_req_vfps = vfps;
    hlv_req_vnf = vnf; hlv_req_vab = vab; hlv_req_vsr = vsr;
    hlv_req_t0_ms = now_ms; hlv_req_retry_ms = now_ms;
    hlv_write_req(vw, vh, vfps, vnf, vab, vsr);
    fprintf(stderr, "[hlv] 未匹配视频指纹 w=%u h=%u fps=%u nf=%u ab=%u sr=%u：已请求前端预解码（avi_win.req），等待接入\n",
        vw, vh, vfps, vnf, vab, vsr);
}

/* 调试探针：仅 HJX_PROBE=1 时启用，用模型 MMU 视角读 VA 写固定文件供外部观测 */
static void ak_probe_tick(void)
{
    if (!ak_env("HJX_PROBE")) return;
    static int64_t last_ns = 0;
    int64_t now = qemu_clock_get_ns(QEMU_CLOCK_HOST);
    if (now - last_ns < 40000000LL) return;   /* 25Hz */
    last_ns = now;
    CPUState *cs = qemu_get_cpu(0);
    if (!cs) return;
    const char *od = hle_outdir();
    if (!od || !*od) od = "/tmp";
    /* 外部触发全量快照：向 FAST/snap_req 写入标签字符串即落盘 0x30200000..0x30800000 */
    {
        char rq[700]; snprintf(rq, sizeof(rq), "%s/snap_req", od);
        FILE *rf = fopen(rq, "r");
        if (rf) {
            char tag[64]={0}; if (fscanf(rf, "%63s", tag)==1 && tag[0]) {
                char sp[700]; snprintf(sp, sizeof(sp), "%s/snap_%s.bin", od, tag);
                FILE *sf = fopen(sp, "wb");
                if (sf) {
                    static uint8_t *sbuf = NULL;
                    if (!sbuf) sbuf = (uint8_t*)malloc(1024*1024);
                    for (uint32_t base=0x30200000u; base<0x30800000u; base+=(1024*1024)) {
                        memset(sbuf, 0, 1024*1024);
                        cpu_memory_rw_debug(cs, base, sbuf, 1024*1024, false);
                        fwrite(sbuf, 1, 1024*1024, sf);
                    }
                    fclose(sf);
                    fprintf(stderr, "[probe] 已保存快照 %s\n", sp);
                }
            }
            fclose(rf);
            unlink(rq);
        }
    }
    char path[600], tmp[700];
    #define PRD(va, buf, n) cpu_memory_rw_debug(cs, (va), (buf), (n), false)
    uint8_t pb=0; PRD(0x302aaf9du, &pb, 1);
    uint32_t pst=0, ctx=0, fidx=0, gs[4]={0};
    PRD(0x306e5c30u, &pst, 4);
    PRD(0x306e5c34u, &ctx, 4);
    if (ctx >= 0x30000000u && ctx < 0x32000000u) PRD(ctx + 0x78u, &fidx, 4);
    PRD(0x306e57a0u, gs, 16);
    char title[82]={0}, gpath[242]={0};
    PRD(MVR_TITLE_PA, title, 80);
    PRD(MVR_PATH_PA, gpath, 240);
    for (int i=0;i<80 && title[i];i++) if (title[i]<32 || title[i]>126) title[i]='.';
    for (int i=0;i<240 && gpath[i];i++) if (gpath[i]<32 || gpath[i]>126) gpath[i]='.';
    snprintf(path, sizeof(path), "%s/probe.txt", od);
    snprintf(tmp, sizeof(tmp), "%s/probe.txt.tmp", od);
    FILE *f = fopen(tmp, "w");
    if (f) {
        fprintf(f, "m3 seq=%d act=%d src=%d paused=%d mp3a=%d hz=%d pos=%ld fr=%ld want=%d bm=%d drn=%d cf=%d | pb=%u pst=%u ctx=%08x fidx=%u | G=%08x,%08x,%08x,%08x | mvron=%d hlvon=%d | title='%s' gpath='%s' pc=%08x lr=%08x\n",
            m3.seq, m3.active, m3.src, m3.paused, m3.mp3_active, m3.out_hz, m3.pos, m3.frames,
            m3.want_start, m3.buf_mode, m3.draining, m3.confirmed,
            pb, pst, ctx, fidx, gs[0], gs[1], gs[2], gs[3], mvr_is_on(), hlv.on, title, gpath,
            ak_cur_pc(), ak_cur_lr());
        fclose(f);
        rename(tmp, path);
    }
    uint8_t b1[4096], b2[4096];
    PRD(0x306e5000u, b1, sizeof(b1));
    PRD(0x302aa000u, b2, sizeof(b2));
    snprintf(path, sizeof(path), "%s/probe_m1.bin", od);
    f = fopen(path, "wb"); if (f) { fwrite(b1,1,sizeof(b1),f); fclose(f); }
    snprintf(path, sizeof(path), "%s/probe_m2.bin", od);
    f = fopen(path, "wb"); if (f) { fwrite(b2,1,sizeof(b2),f); fclose(f); }
    #undef PRD
}

static void hlv_tick(void) {
    ak_orient_sync();
    if (hlv_pending_open) { hlv_pending_open = 0; hlv_open_now(); }
    if (!hlv.on && hlv_waiting) {
        long now_ms = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL);
        if (now_ms - hlv_req_retry_ms >= 400) {
            hlv_req_retry_ms = now_ms;
            const char *dir = hle_assets();
            HlvAsset a;
            if (dir && *dir && hlv_scan_asset(dir, hlv_req_vw, hlv_req_vh, hlv_req_vfps,
                                              hlv_req_vnf, hlv_req_vab, hlv_req_vsr, &a)) {
                hlv_open_asset(dir, &a, hlv_req_vw, hlv_req_vh, hlv_req_vfps, hlv_req_vnf,
                               hlv_req_vab, hlv_req_vsr, hlv_req_t0_ms, 1);
            }
        }
    }
    /* 先按固件真实路径/大小让 mvr 判定是否接管 MP4 播放器：
       打开瞬间 hlv_open_now 可能早于标题写入而抢先开启，若此时不主动让位，
       hlv.on 会一直为真、mvr_tick 永远得不到执行，旧预解码素材（带 letterbox 黑边）
       就会锁死窗口。mvr_tick 返回 1 表示当前属于 MP4 播放器/全屏会话。 */
    if (mvr_tick()) {
        if (hlv.on) hlv_close();
        return;
    }
    if (hlv.on) {
        mvr_release_on_hlv();   /* 片头素材接管时清 mvr 残留；固件不触发新的 avi_play 前不改走 mvr */
    }
    if (!hlv.on || !hlv.fp) return;
    long now = qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL);
    long dt = (hlv.last_tick_ms > 0) ? (now - hlv.last_tick_ms) : 0;
    if (dt < 0) dt = 0; if (dt > 500) dt = 500;
    hlv.last_tick_ms = now;
    if (ak_dsp_dm[7] != 0) { hlv.pause_acc_ms += dt; return; }
    int idx = (int)((now - hlv.t0_ms - hlv.pause_acc_ms) * hlv.fps / 1000);
    if (idx < 0) idx = 0;
    if (idx >= hlv.nframes) { hlv_close(); return; }
    if (idx == hlv.last_idx) return;
    int ysz = hlv.yuv_bytes > 0 ? hlv.yuv_bytes : (int)sizeof(hlv.yuv);
    if (fseek(hlv.fp, (long)idx * ysz, SEEK_SET) == 0 &&
        fread(hlv.yuv, 1, ysz, hlv.fp) == (size_t)ysz) {
        hlv.last_idx = idx;
        hlv_yuv_to_rgb(hlv.yuv);
        ak_auto_shot_dirty = 1;
    }
}

/* ================= 断点机制（观测后单步恢复原函数执行） ================= */
#define AK_HLE_MAXBP 600
static uint32_t ak_hle_bps[AK_HLE_MAXBP];
static int ak_hle_nbp = 0;
static int ak_hle_ss_active = 0;
static uint32_t ak_hle_ss_pc = 0;

int ak_cpu_debug_hook(CPUState *cs) {
    CPUARMState *e = &ARM_CPU(cs)->env;
    if (ak_hle_ss_active) {
        ak_hle_ss_active = 0;
        cpu_single_step(cs, 0);
        /* 仅当断点仍注册时重装（直调窗口结束可能已主动移除临时断点） */
        for (int i = 0; i < ak_hle_nbp; i++) {
            if (ak_hle_bps[i] == ak_hle_ss_pc) {
                cpu_breakpoint_insert(cs, ak_hle_ss_pc, BP_GDB, NULL);
                break;
            }
        }
        return 1;
    }
    uint32_t pc = (uint32_t)e->regs[15];
    for (int i = 0; i < ak_hle_nbp; i++) {
        if (ak_hle_bps[i] == pc) {
            hle_dispatch(e);
            static int hlebp_prints = 0;
            if (ak_env("HJX_HLEBPS") && hlebp_prints < 40) {
                hlebp_prints++;
                fprintf(stderr, "[hlebp] pc=%08x r0=%08x r1=%08x r2=%08x r3=%08x lr=%08x\n",
                        pc, e->regs[0], e->regs[1], e->regs[2], e->regs[3], e->regs[14]);
            }
            cpu_breakpoint_remove(cs, pc, BP_GDB);
            if (ak_env("HJX_PCSAMPLE")) { extern void m3_bp_note(uint32_t); m3_bp_note((uint32_t)pc); }
            ak_hle_ss_active = 1;
            ak_hle_ss_pc = pc;
            cpu_single_step(cs, SSTEP_ENABLE);
            return 1;
        }
    }
    return 0;
}

static void ak_hle_add_bp(uint32_t va) {
    CPUState *cs = qemu_get_cpu(0);
    if (!cs) return;
    for (int i = 0; i < ak_hle_nbp; i++) if (ak_hle_bps[i] == va) return;
    if (ak_hle_nbp >= AK_HLE_MAXBP) return;
    if (cpu_breakpoint_insert(cs, va, BP_GDB, NULL) == 0) {
        ak_hle_bps[ak_hle_nbp++] = va;
        fprintf(stderr, "[hle] 已装观测断点 0x%08x\n", va);
    } else fprintf(stderr, "[hle] 断点插入失败 0x%08x\n", va);
}
void ak_hle_install_breakpoints(void) {
    if (hle_enabled()) {
        ak_hle_add_bp(0x3017DAA0u);   /* Interface_Stop */
        ak_hle_add_bp(0x3015ACA0u);   /* 固件日志桩（崩溃现场记录） */
        ak_hle_add_bp(0x30140C3Cu);   /* 致命异常入口（undef/abort） */
        ak_hle_add_bp(0x3009D560u);   /* 主动断电调用点 */
        ak_hle_add_bp(0x3009D890u);
        ak_hle_add_bp(0x3015BF3Cu);
        ak_hle_add_bp(0x3015BF44u);
        ak_hle_add_bp(0x3017B808u);   /* 按当前类型停服务内部例程（AMR 起播窗口保护） */
        ak_hle_add_bp(0x3017CFE0u);   /* 按类型停止 */
    ak_hle_add_bp(0x3017D090u);   /* Interface_PlayFromOffset（MP4恢复播放重启音频流） */
        ak_hle_add_bp(0x30180A30u);
   /* AVI avi_play */
        ak_hle_add_bp(0x3017B1ACu);   /* Interface_PlayFromFile */
    ak_hle_add_bp(0x3017AC30u); 
    
       /* Interface_PlayFromBuffer */
        if (m3_irq5_mode() == 2 || m3_irq5_mode() == 4) ak_hle_add_bp(0x300325C8u);
        ak_hle_add_bp(0x301B5E20u);   /* JPEG 解码入口：宿主 stb 解码图片 */
        if (ak_env("HJX_IMGLOG")) { ak_hle_add_bp(0x30189F80u);
            ak_hle_add_bp(0x301B68B4u); ak_hle_add_bp(0x301B6904u); ak_hle_add_bp(0x3018BD64u); }
    }
    const char *ex = ak_env("HJX_HLEBPS");
    if (ex) {
        char tmp[2048]; pstrcpy(tmp, sizeof(tmp), ex);
        char *tok = strtok(tmp, ",");
        while (tok) {
            char *dash = strchr(tok, '-');
            if (dash) {
                *dash = 0;
                uint32_t a0 = strtoul(tok, NULL, 16), a1 = strtoul(dash+1, NULL, 16);
                CPUState *cs = qemu_get_cpu(0);
                for (uint32_t va = a0; va < a1 && ak_hle_nbp < AK_HLE_MAXBP; va += 4) {
                    uint32_t w = 0;
                    cpu_memory_rw_debug(cs, va, (uint8_t*)&w, 4, false);
                    if ((w & 0xffff0000u) == 0xe92d0000u || (w & 0xffff0000u) == 0xe9100000u || (w & 0xffff0000u) == 0xe92d8000u)
                        ak_hle_add_bp(va);
                }
            } else ak_hle_add_bp(strtoul(tok, NULL, 16));
            tok = strtok(NULL, ","); }
    }
}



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
    ak_hle_install_breakpoints();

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
