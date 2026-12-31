/*
 * glibc 2.38+ 在 _GNU_SOURCE 下把 strtol/sscanf/fscanf 重定向到 __isoc23_*，
 * 使二进制要求 GLIBC_2.38。为让构建产物仍能在较老服务器（glibc 2.34/2.35）
 * 上启动，这里提供转发到旧版 glibc 符号的实现（C23 的 0b 前缀等特性本项目不用）。
 */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>

int __isoc23_sscanf(const char *s, const char *fmt, ...);
int __isoc23_fscanf(FILE *fp, const char *fmt, ...);
long int __isoc23_strtol(const char *n, char **e, int b);
unsigned long int __isoc23_strtoul(const char *n, char **e, int b);
long long int __isoc23_strtoll(const char *n, char **e, int b);
unsigned long long int __isoc23_strtoull(const char *n, char **e, int b);

extern long int host_strtol(const char *n, char **e, int b) __asm__("strtol");
extern unsigned long int host_strtoul(const char *n, char **e, int b) __asm__("strtoul");
extern long long int host_strtoll(const char *n, char **e, int b) __asm__("strtoll");
extern unsigned long long int host_strtoull(const char *n, char **e, int b) __asm__("strtoull");
extern int host_vsscanf(const char *s, const char *fmt, va_list ap) __asm__("__isoc99_vsscanf");
extern int host_vfscanf(FILE *fp, const char *fmt, va_list ap) __asm__("__isoc99_vfscanf");

int __isoc23_sscanf(const char *s, const char *fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = host_vsscanf(s, fmt, ap);
    va_end(ap);
    return r;
}

int __isoc23_fscanf(FILE *fp, const char *fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = host_vfscanf(fp, fmt, ap);
    va_end(ap);
    return r;
}

long int __isoc23_strtol(const char *n, char **e, int b)
{
    return host_strtol(n, e, b);
}

unsigned long int __isoc23_strtoul(const char *n, char **e, int b)
{
    return host_strtoul(n, e, b);
}

long long int __isoc23_strtoll(const char *n, char **e, int b)
{
    return host_strtoll(n, e, b);
}

unsigned long long int __isoc23_strtoull(const char *n, char **e, int b)
{
    return host_strtoull(n, e, b);
}
