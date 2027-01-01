/*
 * gdp_wired_kernel.c — Pure ISO C23 Zero-Solver-Trust Kernel, Interchange v1.2 Checker,
 *                      SosLeaf Quadratic Checker, RUP/DRAT Checker, Policy Shield & Rule Builder.
 *
 * Zero external dependencies. Thread-safe (zero mutable global state).
 * Compiles cleanly under FTLC (-O3/-fsanitize=undefined/-fhardened), Clang (-std=c23 -Wall -Wextra -Werror),
 * and GCC (-std=c23 -Wall -Wextra -Werror).
 */

#include "gdp_wired.h"

#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * 1. Bounded Arena Allocator & Dynamic String Builder
 * ========================================================================= */

#define GDP_ARENA_DEFAULT_CHUNK ((size_t)(64u * 1024u))

struct gdp_arena_chunk {
    struct gdp_arena_chunk *next;
    size_t cap;
    size_t used;
    uint8_t data[];
};

static size_t align_up(size_t val, size_t align) {
    if (align <= 1) return val;
    size_t mask = align - 1u;
    if (val > SIZE_MAX - mask) return SIZE_MAX;
    return (val + mask) & ~mask;
}

void gdp_arena_init_heap(gdp_arena_t *arena, size_t max_bytes) {
    if (!arena) return;
    memset(arena, 0, sizeof(*arena));
    arena->max_bytes = max_bytes > 0 ? max_bytes : GDP_DEFAULT_ARENA_LIMIT;
    arena->is_fixed = false;
}

void gdp_arena_init_fixed(gdp_arena_t *arena, void *buf, size_t cap) {
    if (!arena) return;
    memset(arena, 0, sizeof(*arena));
    arena->fixed_buf = (uint8_t *)buf;
    arena->fixed_cap = buf ? cap : 0;
    arena->max_bytes = arena->fixed_cap;
    arena->is_fixed = true;
}

void gdp_arena_reset(gdp_arena_t *arena) {
    if (!arena) return;
    if (arena->is_fixed) {
        arena->fixed_used = 0;
        arena->total_allocated = 0;
        arena->oom = false;
        return;
    }
    gdp_arena_chunk_t *c = arena->head;
    while (c) {
        c->used = 0;
        c = c->next;
    }
    arena->total_allocated = 0;
    arena->oom = false;
}

void gdp_arena_destroy(gdp_arena_t *arena) {
    if (!arena) return;
    if (!arena->is_fixed) {
        gdp_arena_chunk_t *c = arena->head;
        while (c) {
            gdp_arena_chunk_t *next = c->next;
            free(c);
            c = next;
        }
    }
    memset(arena, 0, sizeof(*arena));
}

void *gdp_arena_alloc(gdp_arena_t *arena, size_t size, size_t align) {
    if (!arena || arena->oom) return NULL;
    if (align == 0) align = sizeof(void *);
    if (size == 0) size = 1;

    if (arena->is_fixed) {
        uintptr_t base = (uintptr_t)arena->fixed_buf;
        size_t off = align_up(base + arena->fixed_used, align) - base;
        if (off > arena->fixed_cap || size > arena->fixed_cap - off) {
            arena->oom = true;
            return NULL;
        }
        void *p = arena->fixed_buf + off;
        arena->fixed_used = off + size;
        arena->total_allocated = arena->fixed_used;
        return p;
    }

    gdp_arena_chunk_t *c = arena->head;
    if (c) {
        uintptr_t base = (uintptr_t)c->data;
        size_t off = align_up(base + c->used, align) - base;
        if (off <= c->cap && size <= c->cap - off) {
            void *p = c->data + off;
            c->used = off + size;
            arena->total_allocated += size;
            return p;
        }
    }

    size_t want = size + align;
    size_t chunk_cap = GDP_ARENA_DEFAULT_CHUNK;
    if (want > chunk_cap) chunk_cap = want;
    if (arena->total_allocated > arena->max_bytes ||
        chunk_cap > arena->max_bytes - arena->total_allocated) {
        if (want <= arena->max_bytes - arena->total_allocated) {
            chunk_cap = want;
        } else {
            arena->oom = true;
            return NULL;
        }
    }
    if (chunk_cap > SIZE_MAX - sizeof(gdp_arena_chunk_t)) {
        arena->oom = true;
        return NULL;
    }
    gdp_arena_chunk_t *nc = (gdp_arena_chunk_t *)malloc(sizeof(gdp_arena_chunk_t) + chunk_cap);
    if (!nc) {
        arena->oom = true;
        return NULL;
    }
    nc->next = arena->head;
    nc->cap = chunk_cap;
    nc->used = 0;
    arena->head = nc;

    uintptr_t base = (uintptr_t)nc->data;
    size_t off = align_up(base, align) - base;
    if (off > nc->cap || size > nc->cap - off) {
        arena->oom = true;
        return NULL;
    }
    nc->used = off + size;
    arena->total_allocated += size;
    return nc->data + off;
}

void *gdp_arena_calloc(gdp_arena_t *arena, size_t count, size_t size) {
    if (count == 0 || size == 0) {
        void *p = gdp_arena_alloc(arena, 1, sizeof(void *));
        if (p) memset(p, 0, 1);
        return p;
    }
    if (count > SIZE_MAX / size) {
        if (arena) arena->oom = true;
        return NULL;
    }
    size_t total = count * size;
    void *p = gdp_arena_alloc(arena, total, sizeof(void *));
    if (p) memset(p, 0, total);
    return p;
}

char *gdp_arena_strndup(gdp_arena_t *arena, const char *s, size_t n) {
    if (!s && n > 0) return NULL;
    char *out = (char *)gdp_arena_alloc(arena, n + 1u, 1u);
    if (!out) return NULL;
    if (n > 0) memcpy(out, s, n);
    out[n] = '\0';
    return out;
}

char *gdp_arena_strdup(gdp_arena_t *arena, const char *s) {
    if (!s) return NULL;
    return gdp_arena_strndup(arena, s, strlen(s));
}

typedef struct gdp_sb {
    char *buf;
    size_t len;
    size_t cap;
    bool oom;
} gdp_sb_t;

static void sb_init(gdp_sb_t *sb) {
    sb->buf = NULL;
    sb->len = 0;
    sb->cap = 0;
    sb->oom = false;
}

static void sb_free(gdp_sb_t *sb) {
    free(sb->buf);
    sb->buf = NULL;
    sb->len = 0;
    sb->cap = 0;
}

static bool sb_reserve(gdp_sb_t *sb, size_t extra) {
    if (sb->oom) return false;
    if (extra > SIZE_MAX - sb->len - 1u) {
        sb->oom = true;
        return false;
    }
    size_t need = sb->len + extra + 1u;
    if (need <= sb->cap) return true;
    size_t ncap = sb->cap ? sb->cap : 128u;
    while (ncap < need) {
        if (ncap > SIZE_MAX / 2u) {
            ncap = need;
            break;
        }
        ncap *= 2u;
    }
    char *nb = (char *)realloc(sb->buf, ncap);
    if (!nb) {
        sb->oom = true;
        return false;
    }
    sb->buf = nb;
    sb->cap = ncap;
    return true;
}

static void sb_putc(gdp_sb_t *sb, char c) {
    if (!sb_reserve(sb, 1u)) return;
    sb->buf[sb->len++] = c;
    sb->buf[sb->len] = '\0';
}

static void sb_puts_n(gdp_sb_t *sb, const char *s, size_t n) {
    if (n == 0) {
        if (!sb->buf) sb_reserve(sb, 0);
        if (sb->buf) sb->buf[sb->len] = '\0';
        return;
    }
    if (!sb_reserve(sb, n)) return;
    memcpy(sb->buf + sb->len, s, n);
    sb->len += n;
    sb->buf[sb->len] = '\0';
}

static void sb_puts(gdp_sb_t *sb, const char *s) {
    if (!s) return;
    sb_puts_n(sb, s, strlen(s));
}

static void sb_put_i64(gdp_sb_t *sb, int64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%lld", (long long)v);
    if (n > 0) sb_puts_n(sb, tmp, (size_t)n);
}

static void sb_put_u64(gdp_sb_t *sb, uint64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%llu", (unsigned long long)v);
    if (n > 0) sb_puts_n(sb, tmp, (size_t)n);
}

static void sb_put_json_str(gdp_sb_t *sb, const char *s, size_t n) {
    sb_putc(sb, '"');
    for (size_t i = 0; i < n; i++) {
        unsigned char ch = (unsigned char)s[i];
        switch (ch) {
            case '"':  sb_puts_n(sb, "\\\"", 2); break;
            case '\\': sb_puts_n(sb, "\\\\", 2); break;
            case '\b': sb_puts_n(sb, "\\b", 2); break;
            case '\f': sb_puts_n(sb, "\\f", 2); break;
            case '\n': sb_puts_n(sb, "\\n", 2); break;
            case '\r': sb_puts_n(sb, "\\r", 2); break;
            case '\t': sb_puts_n(sb, "\\t", 2); break;
            default:
                if (ch < 0x20u) {
                    char esc[8];
                    int k = snprintf(esc, sizeof(esc), "\\u%04x", (unsigned)ch);
                    if (k > 0) sb_puts_n(sb, esc, (size_t)k);
                } else {
                    sb_putc(sb, (char)ch);
                }
                break;
        }
    }
    sb_putc(sb, '"');
}

static char *sb_finish_arena(gdp_sb_t *sb, gdp_arena_t *a, size_t *out_len) {
    if (sb->oom) {
        sb_free(sb);
        return NULL;
    }
    char *res = gdp_arena_strndup(a, sb->buf ? sb->buf : "", sb->len);
    if (out_len) *out_len = sb->len;
    sb_free(sb);
    return res;
}

/* =========================================================================
 * 2. Exact Arbitrary-Precision Signed Integer (Base 2^32)
 * ========================================================================= */

static void bi_trim(gdp_bigint_t *x) {
    while (x->len > 0 && x->limbs[x->len - 1] == 0) {
        x->len--;
    }
    if (x->len == 0) {
        x->sign = 0;
        x->limbs = NULL;
    }
}

gdp_bigint_t gdp_bi_zero(void) {
    gdp_bigint_t z = {0, 0, NULL};
    return z;
}

gdp_bigint_t gdp_bi_from_i64(gdp_arena_t *a, int64_t v) {
    if (v == 0) return gdp_bi_zero();
    gdp_bigint_t out = {0, 0, NULL};
    uint64_t mag;
    if (v < 0) {
        out.sign = -1;
        mag = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        out.sign = 1;
        mag = (uint64_t)v;
    }
    uint32_t lo = (uint32_t)(mag & 0xFFFFFFFFULL);
    uint32_t hi = (uint32_t)(mag >> 32);
    size_t len = hi ? 2u : 1u;
    uint32_t *limbs = (uint32_t *)gdp_arena_alloc(a, len * sizeof(uint32_t), sizeof(uint32_t));
    if (!limbs) return gdp_bi_zero();
    limbs[0] = lo;
    if (hi) limbs[1] = hi;
    out.len = len;
    out.limbs = limbs;
    return out;
}

static int bi_cmp_mag(const gdp_bigint_t *x, const gdp_bigint_t *y) {
    if (x->len != y->len) return x->len < y->len ? -1 : 1;
    for (size_t i = x->len; i > 0; i--) {
        uint32_t a = x->limbs[i - 1];
        uint32_t b = y->limbs[i - 1];
        if (a != b) return a < b ? -1 : 1;
    }
    return 0;
}

bool gdp_bi_is_zero(const gdp_bigint_t *x) {
    return !x || x->sign == 0 || x->len == 0;
}

bool gdp_bi_is_pos(const gdp_bigint_t *x) {
    return x && x->sign > 0 && x->len > 0;
}

bool gdp_bi_is_neg(const gdp_bigint_t *x) {
    return x && x->sign < 0 && x->len > 0;
}

int gdp_bi_cmp(const gdp_bigint_t *x, const gdp_bigint_t *y) {
    int sx = gdp_bi_is_zero(x) ? 0 : (x->sign > 0 ? 1 : -1);
    int sy = gdp_bi_is_zero(y) ? 0 : (y->sign > 0 ? 1 : -1);
    if (sx != sy) return sx < sy ? -1 : 1;
    if (sx == 0) return 0;
    int mc = bi_cmp_mag(x, y);
    return sx > 0 ? mc : -mc;
}

gdp_bigint_t gdp_bi_neg(gdp_arena_t *a, const gdp_bigint_t *x) {
    if (gdp_bi_is_zero(x)) return gdp_bi_zero();
    gdp_bigint_t out = *x;
    out.sign = (int8_t)(-x->sign);
    if (a && x->len > 0) {
        uint32_t *copy = (uint32_t *)gdp_arena_alloc(a, x->len * sizeof(uint32_t), sizeof(uint32_t));
        if (copy) {
            memcpy(copy, x->limbs, x->len * sizeof(uint32_t));
            out.limbs = copy;
        }
    }
    return out;
}

static gdp_bigint_t bi_add_mag(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y, int8_t sign) {
    size_t max_len = x->len > y->len ? x->len : y->len;
    uint32_t *limbs = (uint32_t *)gdp_arena_alloc(a, (max_len + 1u) * sizeof(uint32_t), sizeof(uint32_t));
    if (!limbs) return gdp_bi_zero();
    uint64_t carry = 0;
    for (size_t i = 0; i < max_len; i++) {
        uint64_t xv = i < x->len ? (uint64_t)x->limbs[i] : 0ULL;
        uint64_t yv = i < y->len ? (uint64_t)y->limbs[i] : 0ULL;
        uint64_t s = xv + yv + carry;
        limbs[i] = (uint32_t)(s & 0xFFFFFFFFULL);
        carry = s >> 32;
    }
    size_t len = max_len;
    if (carry) limbs[len++] = (uint32_t)carry;
    gdp_bigint_t out = {sign, len, limbs};
    bi_trim(&out);
    return out;
}

/* Assumes |x| >= |y| */
static gdp_bigint_t bi_sub_mag(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y, int8_t sign) {
    if (x->len == 0) return gdp_bi_zero();
    uint32_t *limbs = (uint32_t *)gdp_arena_alloc(a, x->len * sizeof(uint32_t), sizeof(uint32_t));
    if (!limbs) return gdp_bi_zero();
    int64_t borrow = 0;
    for (size_t i = 0; i < x->len; i++) {
        int64_t xv = (int64_t)x->limbs[i];
        int64_t yv = i < y->len ? (int64_t)y->limbs[i] : 0LL;
        int64_t d = xv - yv - borrow;
        if (d < 0) {
            d += (1LL << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        limbs[i] = (uint32_t)d;
    }
    gdp_bigint_t out = {sign, x->len, limbs};
    bi_trim(&out);
    return out;
}

gdp_bigint_t gdp_bi_add(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y) {
    if (gdp_bi_is_zero(x)) {
        if (gdp_bi_is_zero(y)) return gdp_bi_zero();
        gdp_bigint_t ny = gdp_bi_neg(a, y);
        ny.sign = y->sign;
        return ny;
    }
    if (gdp_bi_is_zero(y)) {
        gdp_bigint_t nx = gdp_bi_neg(a, x);
        nx.sign = x->sign;
        return nx;
    }
    if (x->sign == y->sign) return bi_add_mag(a, x, y, x->sign);
    int c = bi_cmp_mag(x, y);
    if (c == 0) return gdp_bi_zero();
    if (c > 0) return bi_sub_mag(a, x, y, x->sign);
    return bi_sub_mag(a, y, x, y->sign);
}

gdp_bigint_t gdp_bi_sub(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y) {
    gdp_bigint_t ny = *y;
    ny.sign = (int8_t)(-y->sign);
    return gdp_bi_add(a, x, &ny);
}

gdp_bigint_t gdp_bi_mul(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y) {
    if (gdp_bi_is_zero(x) || gdp_bi_is_zero(y)) return gdp_bi_zero();
    size_t len = x->len + y->len;
    uint32_t *limbs = (uint32_t *)gdp_arena_calloc(a, len, sizeof(uint32_t));
    if (!limbs) return gdp_bi_zero();
    for (size_t i = 0; i < x->len; i++) {
        uint64_t xi = (uint64_t)x->limbs[i];
        uint64_t carry = 0;
        for (size_t j = 0; j < y->len; j++) {
            uint64_t cur = (uint64_t)limbs[i + j] + xi * (uint64_t)y->limbs[j] + carry;
            limbs[i + j] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        size_t k = i + y->len;
        while (carry && k < len) {
            uint64_t cur = (uint64_t)limbs[k] + carry;
            limbs[k] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
            k++;
        }
    }
    gdp_bigint_t out = {(int8_t)(x->sign * y->sign), len, limbs};
    bi_trim(&out);
    return out;
}

bool gdp_bi_parse_dec(gdp_arena_t *a, const char *s, size_t len, gdp_bigint_t *out) {
    if (!s || len == 0 || !out) return false;
    size_t i = 0;
    int8_t sign = 1;
    if (s[i] == '-') {
        sign = -1;
        i++;
        if (i >= len) return false;
    }
    if (s[i] == '0' && i + 1 < len) return false; /* no leading zeros */
    if (s[i] == '0' && sign < 0) return false;    /* reject -0 in rational decimal */
    gdp_bigint_t acc = gdp_bi_zero();
    gdp_bigint_t ten = gdp_bi_from_i64(a, 10);
    for (; i < len; i++) {
        if (s[i] < '0' || s[i] > '9') return false;
        uint32_t d = (uint32_t)(s[i] - '0');
        acc = gdp_bi_mul(a, &acc, &ten);
        if (d > 0) {
            gdp_bigint_t dv = gdp_bi_from_i64(a, (int64_t)d);
            acc = gdp_bi_add(a, &acc, &dv);
        }
        if (a->oom) return false;
    }
    if (!gdp_bi_is_zero(&acc)) acc.sign = sign;
    *out = acc;
    return true;
}

bool gdp_bi_to_i64(const gdp_bigint_t *x, int64_t *out) {
    if (!out) return false;
    if (gdp_bi_is_zero(x)) {
        *out = 0;
        return true;
    }
    if (x->len > 2u) return false;
    uint64_t mag = (uint64_t)x->limbs[0];
    if (x->len == 2u) mag |= ((uint64_t)x->limbs[1]) << 32;
    if (x->sign > 0) {
        if (mag > (uint64_t)INT64_MAX) return false;
        *out = (int64_t)mag;
        return true;
    } else {
        if (mag > (uint64_t)INT64_MAX + 1ULL) return false;
        if (mag == (uint64_t)INT64_MAX + 1ULL) {
            *out = INT64_MIN;
        } else {
            *out = -(int64_t)mag;
        }
        return true;
    }
}

/* Shift right by 1 bit in place on mutable copy */
static void bi_shr1_mut(gdp_bigint_t *x) {
    uint32_t carry = 0;
    for (size_t i = x->len; i > 0; i--) {
        uint32_t v = x->limbs[i - 1];
        x->limbs[i - 1] = (v >> 1) | (carry << 31);
        carry = v & 1u;
    }
    bi_trim(x);
}

static gdp_bigint_t bi_shl_bits(gdp_arena_t *a, const gdp_bigint_t *x, size_t bits) {
    if (gdp_bi_is_zero(x) || bits == 0) {
        gdp_bigint_t c = gdp_bi_neg(a, x);
        c.sign = x->sign;
        return c;
    }
    size_t word_shift = bits / 32u;
    size_t bit_shift = bits % 32u;
    size_t nlen = x->len + word_shift + (bit_shift ? 1u : 0u);
    uint32_t *limbs = (uint32_t *)gdp_arena_calloc(a, nlen, sizeof(uint32_t));
    if (!limbs) return gdp_bi_zero();
    uint32_t carry = 0;
    for (size_t i = 0; i < x->len; i++) {
        uint32_t v = x->limbs[i];
        if (bit_shift == 0) {
            limbs[i + word_shift] = v;
        } else {
            limbs[i + word_shift] = (v << bit_shift) | carry;
            carry = v >> (32u - bit_shift);
        }
    }
    if (bit_shift && carry) limbs[x->len + word_shift] = carry;
    gdp_bigint_t out = {x->sign, nlen, limbs};
    bi_trim(&out);
    return out;
}

static gdp_bigint_t bi_abs_copy(gdp_arena_t *a, const gdp_bigint_t *x) {
    if (gdp_bi_is_zero(x)) return gdp_bi_zero();
    uint32_t *limbs = (uint32_t *)gdp_arena_alloc(a, x->len * sizeof(uint32_t), sizeof(uint32_t));
    if (!limbs) return gdp_bi_zero();
    memcpy(limbs, x->limbs, x->len * sizeof(uint32_t));
    gdp_bigint_t out = {1, x->len, limbs};
    return out;
}

static gdp_bigint_t bi_gcd(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *y) {
    gdp_bigint_t u = bi_abs_copy(a, x);
    gdp_bigint_t v = bi_abs_copy(a, y);
    if (gdp_bi_is_zero(&u)) return v;
    if (gdp_bi_is_zero(&v)) return u;
    size_t shift = 0;
    while (((u.limbs[0] | v.limbs[0]) & 1u) == 0) {
        bi_shr1_mut(&u);
        bi_shr1_mut(&v);
        shift++;
    }
    while ((u.limbs[0] & 1u) == 0) bi_shr1_mut(&u);
    while (!gdp_bi_is_zero(&v)) {
        while ((v.limbs[0] & 1u) == 0) bi_shr1_mut(&v);
        if (bi_cmp_mag(&u, &v) > 0) {
            gdp_bigint_t tmp = u;
            u = v;
            v = tmp;
        }
        v = bi_sub_mag(a, &v, &u, 1);
    }
    return bi_shl_bits(a, &u, shift);
}

/* Exact division x / d where d > 0 divides |x| evenly */
static gdp_bigint_t bi_div_exact(gdp_arena_t *a, const gdp_bigint_t *x, const gdp_bigint_t *d) {
    if (gdp_bi_is_zero(x)) return gdp_bi_zero();
    gdp_bigint_t rem = bi_abs_copy(a, x);
    gdp_bigint_t div = bi_abs_copy(a, d);
    if (bi_cmp_mag(&rem, &div) < 0) return gdp_bi_zero();
    size_t nbits = rem.len * 32u;
    size_t qlen = rem.len;
    uint32_t *qlimbs = (uint32_t *)gdp_arena_calloc(a, qlen, sizeof(uint32_t));
    if (!qlimbs) return gdp_bi_zero();
    gdp_bigint_t cur = gdp_bi_zero();
    gdp_bigint_t one = gdp_bi_from_i64(a, 1);
    for (size_t bi = nbits; bi > 0; bi--) {
        size_t idx = bi - 1u;
        cur = bi_shl_bits(a, &cur, 1u);
        uint32_t bit = (rem.limbs[idx / 32u] >> (idx % 32u)) & 1u;
        if (bit) cur = gdp_bi_add(a, &cur, &one);
        if (bi_cmp_mag(&cur, &div) >= 0) {
            cur = bi_sub_mag(a, &cur, &div, 1);
            qlimbs[idx / 32u] |= (1u << (idx % 32u));
        }
    }
    gdp_bigint_t out = {x->sign, qlen, qlimbs};
    bi_trim(&out);
    return out;
}

/* =========================================================================
 * 3. Pure-C23 FIPS 180-4 SHA-256
 * ========================================================================= */

static const uint32_t GDP_SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t sha_rotr(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_block(uint32_t h[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[i * 4] << 24) |
               ((uint32_t)block[i * 4 + 1] << 16) |
               ((uint32_t)block[i * 4 + 2] << 8) |
               ((uint32_t)block[i * 4 + 3]);
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = sha_rotr(w[i - 15], 7) ^ sha_rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = sha_rotr(w[i - 2], 17) ^ sha_rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = sha_rotr(e, 6) ^ sha_rotr(e, 11) ^ sha_rotr(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = hh + S1 + ch + GDP_SHA256_K[i] + w[i];
        uint32_t S0 = sha_rotr(a, 2) ^ sha_rotr(a, 13) ^ sha_rotr(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

void gdp_sha256(const uint8_t *data, size_t len, uint8_t out_digest[32]) {
    uint32_t h[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    size_t off = 0;
    while (len - off >= 64u) {
        sha256_block(h, data + off);
        off += 64u;
    }
    uint8_t tail[128];
    memset(tail, 0, sizeof(tail));
    size_t rem = len - off;
    if (rem > 0 && data) memcpy(tail, data + off, rem);
    tail[rem] = 0x80u;
    size_t pad_blocks = (rem + 9u <= 64u) ? 1u : 2u;
    uint64_t bit_len = (uint64_t)len * 8ULL;
    size_t len_off = pad_blocks * 64u - 8u;
    for (int i = 0; i < 8; i++) {
        tail[len_off + (size_t)i] = (uint8_t)(bit_len >> (56 - i * 8));
    }
    sha256_block(h, tail);
    if (pad_blocks == 2u) sha256_block(h, tail + 64u);
    for (int i = 0; i < 8; i++) {
        out_digest[i * 4]     = (uint8_t)(h[i] >> 24);
        out_digest[i * 4 + 1] = (uint8_t)(h[i] >> 16);
        out_digest[i * 4 + 2] = (uint8_t)(h[i] >> 8);
        out_digest[i * 4 + 3] = (uint8_t)(h[i]);
    }
}

void gdp_sha256_hex(const uint8_t *data, size_t len, char out_hex[65]) {
    static const char HEX[] = "0123456789abcdef";
    uint8_t d[32];
    gdp_sha256(data, len, d);
    for (int i = 0; i < 32; i++) {
        out_hex[i * 2]     = HEX[d[i] >> 4];
        out_hex[i * 2 + 1] = HEX[d[i] & 0x0Fu];
    }
    out_hex[64] = '\0';
}

/* =========================================================================
 * 4. Exact UTF-16 Code Unit Comparator (JS / Rust / Lean Parity)
 * ========================================================================= */

typedef struct utf16_iter {
    const unsigned char *p;
    uint16_t pending;
    bool has_pending;
} utf16_iter_t;

static bool utf16_next(utf16_iter_t *it, uint16_t *out) {
    if (it->has_pending) {
        *out = it->pending;
        it->has_pending = false;
        return true;
    }
    unsigned char b0 = *it->p;
    if (b0 == 0) return false;
    uint32_t cp;
    if (b0 < 0x80u) {
        cp = b0;
        it->p += 1;
    } else if ((b0 & 0xE0u) == 0xC0u && it->p[1]) {
        cp = ((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(it->p[1] & 0x3Fu);
        it->p += 2;
    } else if ((b0 & 0xF0u) == 0xE0u && it->p[1] && it->p[2]) {
        cp = ((uint32_t)(b0 & 0x0Fu) << 12) |
             ((uint32_t)(it->p[1] & 0x3Fu) << 6) |
             (uint32_t)(it->p[2] & 0x3Fu);
        it->p += 3;
    } else if ((b0 & 0xF8u) == 0xF0u && it->p[1] && it->p[2] && it->p[3]) {
        cp = ((uint32_t)(b0 & 0x07u) << 18) |
             ((uint32_t)(it->p[1] & 0x3Fu) << 12) |
             ((uint32_t)(it->p[2] & 0x3Fu) << 6) |
             (uint32_t)(it->p[3] & 0x3Fu);
        it->p += 4;
    } else {
        cp = b0;
        it->p += 1;
    }
    if (cp <= 0xFFFFu) {
        *out = (uint16_t)cp;
    } else {
        cp -= 0x10000u;
        *out = (uint16_t)(0xD800u | (cp >> 10));
        it->pending = (uint16_t)(0xDC00u | (cp & 0x3FFu));
        it->has_pending = true;
    }
    return true;
}

int gdp_cmp_utf16(const char *a, const char *b) {
    if (a == b) return 0;
    if (!a) return -1;
    if (!b) return 1;
    utf16_iter_t ia = {(const unsigned char *)a, 0, false};
    utf16_iter_t ib = {(const unsigned char *)b, 0, false};
    for (;;) {
        uint16_t ua = 0, ub = 0;
        bool ha = utf16_next(&ia, &ua);
        bool hb = utf16_next(&ib, &ub);
        if (!ha && !hb) return 0;
        if (!ha) return -1;
        if (!hb) return 1;
        if (ua != ub) return ua < ub ? -1 : 1;
    }
}

static uint64_t fnv1a_str(const char *s, size_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)(unsigned char)s[i];
        h *= 1099511628211ULL;
    }
    return h;
}

/* =========================================================================
 * 5. Strict RFC 8259 JSON Parser & gdp_same_json
 * ========================================================================= */

typedef struct json_parser {
    const char *src;
    size_t len;
    size_t pos;
    gdp_arena_t *arena;
    char *err_buf;
    size_t err_cap;
    bool failed;
} json_parser_t;

static void jp_err(json_parser_t *p, const char *msg) {
    if (p->failed) return;
    p->failed = true;
    if (p->err_buf && p->err_cap > 0) {
        snprintf(p->err_buf, p->err_cap, "JSON error at byte %zu: %s", p->pos, msg);
    }
}

static void jp_ws(json_parser_t *p) {
    while (p->pos < p->len) {
        char c = p->src[p->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') p->pos++;
        else break;
    }
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static bool jp_read_u4(json_parser_t *p, uint32_t *out) {
    if (p->pos + 4u > p->len) return false;
    uint32_t v = 0;
    for (int i = 0; i < 4; i++) {
        int h = hex_val(p->src[p->pos + (size_t)i]);
        if (h < 0) return false;
        v = (v << 4) | (uint32_t)h;
    }
    p->pos += 4u;
    *out = v;
    return true;
}

static void sb_put_utf8(gdp_sb_t *sb, uint32_t cp) {
    if (cp <= 0x7Fu) {
        sb_putc(sb, (char)cp);
    } else if (cp <= 0x7FFu) {
        sb_putc(sb, (char)(0xC0u | (cp >> 6)));
        sb_putc(sb, (char)(0x80u | (cp & 0x3Fu)));
    } else if (cp <= 0xFFFFu) {
        sb_putc(sb, (char)(0xE0u | (cp >> 12)));
        sb_putc(sb, (char)(0x80u | ((cp >> 6) & 0x3Fu)));
        sb_putc(sb, (char)(0x80u | (cp & 0x3Fu)));
    } else {
        sb_putc(sb, (char)(0xF0u | (cp >> 18)));
        sb_putc(sb, (char)(0x80u | ((cp >> 12) & 0x3Fu)));
        sb_putc(sb, (char)(0x80u | ((cp >> 6) & 0x3Fu)));
        sb_putc(sb, (char)(0x80u | (cp & 0x3Fu)));
    }
}

static char *jp_parse_str_raw(json_parser_t *p, size_t *out_len) {
    if (p->pos >= p->len || p->src[p->pos] != '"') {
        jp_err(p, "expected '\"'");
        return NULL;
    }
    p->pos++;
    /* Fast path: unescaped string */
    size_t start = p->pos;
    bool has_esc = false;
    while (p->pos < p->len) {
        unsigned char c = (unsigned char)p->src[p->pos];
        if (c == '"') {
            if (!has_esc) {
                size_t n = p->pos - start;
                p->pos++;
                if (out_len) *out_len = n;
                return gdp_arena_strndup(p->arena, p->src + start, n);
            }
            break;
        }
        if (c < 0x20u) {
            jp_err(p, "unescaped control character in string");
            return NULL;
        }
        if (c == '\\') {
            has_esc = true;
            break;
        }
        p->pos++;
    }
    if (!has_esc) {
        jp_err(p, "unterminated string");
        return NULL;
    }
    p->pos = start;
    gdp_sb_t sb;
    sb_init(&sb);
    while (p->pos < p->len) {
        unsigned char c = (unsigned char)p->src[p->pos++];
        if (c == '"') {
            return sb_finish_arena(&sb, p->arena, out_len);
        }
        if (c < 0x20u) {
            sb_free(&sb);
            jp_err(p, "unescaped control character in string");
            return NULL;
        }
        if (c != '\\') {
            sb_putc(&sb, (char)c);
            continue;
        }
        if (p->pos >= p->len) {
            sb_free(&sb);
            jp_err(p, "unterminated escape");
            return NULL;
        }
        char e = p->src[p->pos++];
        switch (e) {
            case '"':  sb_putc(&sb, '"'); break;
            case '\\': sb_putc(&sb, '\\'); break;
            case '/':  sb_putc(&sb, '/'); break;
            case 'b':  sb_putc(&sb, '\b'); break;
            case 'f':  sb_putc(&sb, '\f'); break;
            case 'n':  sb_putc(&sb, '\n'); break;
            case 'r':  sb_putc(&sb, '\r'); break;
            case 't':  sb_putc(&sb, '\t'); break;
            case 'u': {
                uint32_t cp = 0;
                if (!jp_read_u4(p, &cp)) {
                    sb_free(&sb);
                    jp_err(p, "invalid \\u escape");
                    return NULL;
                }
                if (cp >= 0xD800u && cp <= 0xDBFFu) {
                    if (p->pos + 2u <= p->len && p->src[p->pos] == '\\' && p->src[p->pos + 1] == 'u') {
                        p->pos += 2u;
                        uint32_t lo = 0;
                        if (!jp_read_u4(p, &lo) || lo < 0xDC00u || lo > 0xDFFFu) {
                            sb_free(&sb);
                            jp_err(p, "invalid surrogate pair");
                            return NULL;
                        }
                        cp = 0x10000u + (((cp - 0xD800u) << 10) | (lo - 0xDC00u));
                    } else {
                        sb_free(&sb);
                        jp_err(p, "unpaired high surrogate");
                        return NULL;
                    }
                } else if (cp >= 0xDC00u && cp <= 0xDFFFu) {
                    sb_free(&sb);
                    jp_err(p, "unpaired low surrogate");
                    return NULL;
                }
                sb_put_utf8(&sb, cp);
                break;
            }
            default:
                sb_free(&sb);
                jp_err(p, "invalid escape character");
                return NULL;
        }
    }
    sb_free(&sb);
    jp_err(p, "unterminated string");
    return NULL;
}

static gdp_json_t *jp_parse_value(json_parser_t *p, unsigned depth);

static gdp_json_t *jp_parse_number(json_parser_t *p) {
    size_t start = p->pos;
    bool neg = false;
    if (p->pos < p->len && p->src[p->pos] == '-') {
        neg = true;
        p->pos++;
    }
    if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) {
        jp_err(p, "invalid number");
        return NULL;
    }
    if (p->src[p->pos] == '0') {
        p->pos++;
        if (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) {
            jp_err(p, "leading zero in number");
            return NULL;
        }
    } else {
        while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) p->pos++;
    }
    bool is_float = false;
    if (p->pos < p->len && p->src[p->pos] == '.') {
        is_float = true;
        p->pos++;
        if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) {
            jp_err(p, "missing fraction digits");
            return NULL;
        }
        while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) p->pos++;
    }
    if (p->pos < p->len && (p->src[p->pos] == 'e' || p->src[p->pos] == 'E')) {
        is_float = true;
        p->pos++;
        if (p->pos < p->len && (p->src[p->pos] == '+' || p->src[p->pos] == '-')) p->pos++;
        if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) {
            jp_err(p, "missing exponent digits");
            return NULL;
        }
        while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) p->pos++;
    }
    gdp_json_t *v = (gdp_json_t *)gdp_arena_calloc(p->arena, 1, sizeof(gdp_json_t));
    if (!v) {
        jp_err(p, "out of memory");
        return NULL;
    }
    if (!is_float) {
        uint64_t mag = 0;
        bool overflow = false;
        for (size_t i = start + (neg ? 1u : 0u); i < p->pos; i++) {
            uint64_t d = (uint64_t)(p->src[i] - '0');
            if (mag > (UINT64_MAX - d) / 10ULL) {
                overflow = true;
                break;
            }
            mag = mag * 10ULL + d;
        }
        if (!overflow) {
            if (!neg && mag <= (uint64_t)INT64_MAX) {
                v->kind = GDP_JSON_INT;
                v->u.i = (int64_t)mag;
                return v;
            }
            if (neg && mag <= (uint64_t)INT64_MAX + 1ULL) {
                v->kind = GDP_JSON_INT;
                v->u.i = (mag == (uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)mag;
                return v;
            }
        }
    }
    size_t nlen = p->pos - start;
    char *tmp = gdp_arena_strndup(p->arena, p->src + start, nlen);
    if (!tmp) {
        jp_err(p, "out of memory");
        return NULL;
    }
    char *end = NULL;
    errno = 0;
    double dv = strtod(tmp, &end);
    if (!end || *end != '\0' || !isfinite(dv)) {
        jp_err(p, "number out of range");
        return NULL;
    }
    if (dv == 0.0) dv = 0.0; /* normalize -0.0 */
    v->kind = GDP_JSON_DOUBLE;
    v->u.d = dv;
    return v;
}

static gdp_json_t *jp_parse_array(json_parser_t *p, unsigned depth) {
    p->pos++; /* '[' */
    jp_ws(p);
    gdp_json_t *v = (gdp_json_t *)gdp_arena_calloc(p->arena, 1, sizeof(gdp_json_t));
    if (!v) {
        jp_err(p, "out of memory");
        return NULL;
    }
    v->kind = GDP_JSON_ARRAY;
    if (p->pos < p->len && p->src[p->pos] == ']') {
        p->pos++;
        return v;
    }
    size_t cap = 8u, len = 0;
    gdp_json_t **items = (gdp_json_t **)malloc(cap * sizeof(gdp_json_t *));
    if (!items) {
        jp_err(p, "out of memory");
        return NULL;
    }
    for (;;) {
        jp_ws(p);
        gdp_json_t *elem = jp_parse_value(p, depth + 1u);
        if (!elem) {
            free(items);
            return NULL;
        }
        if (len == cap) {
            cap *= 2u;
            gdp_json_t **ni = (gdp_json_t **)realloc(items, cap * sizeof(gdp_json_t *));
            if (!ni) {
                free(items);
                jp_err(p, "out of memory");
                return NULL;
            }
            items = ni;
        }
        items[len++] = elem;
        jp_ws(p);
        if (p->pos >= p->len) {
            free(items);
            jp_err(p, "unterminated array");
            return NULL;
        }
        if (p->src[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->src[p->pos] == ']') {
            p->pos++;
            break;
        }
        free(items);
        jp_err(p, "expected ',' or ']' in array");
        return NULL;
    }
    gdp_json_t **aitems = (gdp_json_t **)gdp_arena_alloc(p->arena, len * sizeof(gdp_json_t *), sizeof(void *));
    if (!aitems) {
        free(items);
        jp_err(p, "out of memory");
        return NULL;
    }
    memcpy(aitems, items, len * sizeof(gdp_json_t *));
    free(items);
    v->u.arr.items = aitems;
    v->u.arr.len = len;
    return v;
}

static gdp_json_t *jp_parse_object(json_parser_t *p, unsigned depth) {
    p->pos++; /* '{' */
    jp_ws(p);
    gdp_json_t *v = (gdp_json_t *)gdp_arena_calloc(p->arena, 1, sizeof(gdp_json_t));
    if (!v) {
        jp_err(p, "out of memory");
        return NULL;
    }
    v->kind = GDP_JSON_OBJECT;
    if (p->pos < p->len && p->src[p->pos] == '}') {
        p->pos++;
        return v;
    }
    size_t cap = 8u, len = 0;
    gdp_json_kv_t *entries = (gdp_json_kv_t *)malloc(cap * sizeof(gdp_json_kv_t));
    if (!entries) {
        jp_err(p, "out of memory");
        return NULL;
    }
    for (;;) {
        jp_ws(p);
        size_t klen = 0;
        char *key = jp_parse_str_raw(p, &klen);
        if (!key) {
            free(entries);
            return NULL;
        }
        jp_ws(p);
        if (p->pos >= p->len || p->src[p->pos] != ':') {
            free(entries);
            jp_err(p, "expected ':' after object key");
            return NULL;
        }
        p->pos++;
        jp_ws(p);
        gdp_json_t *val = jp_parse_value(p, depth + 1u);
        if (!val) {
            free(entries);
            return NULL;
        }
        /* Reject duplicate keys strictly for unambiguous interchange semantics */
        for (size_t k = 0; k < len; k++) {
            if (entries[k].key_len == klen &&
                (klen == 0 || memcmp(entries[k].key, key, klen) == 0)) {
                free(entries);
                jp_err(p, "duplicate object key");
                return NULL;
            }
        }
        if (len == cap) {
            cap *= 2u;
            gdp_json_kv_t *ne = (gdp_json_kv_t *)realloc(entries, cap * sizeof(gdp_json_kv_t));
            if (!ne) {
                free(entries);
                jp_err(p, "out of memory");
                return NULL;
            }
            entries = ne;
        }
        entries[len].key = key;
        entries[len].key_len = klen;
        entries[len].val = val;
        len++;
        jp_ws(p);
        if (p->pos >= p->len) {
            free(entries);
            jp_err(p, "unterminated object");
            return NULL;
        }
        if (p->src[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->src[p->pos] == '}') {
            p->pos++;
            break;
        }
        free(entries);
        jp_err(p, "expected ',' or '}' in object");
        return NULL;
    }
    gdp_json_kv_t *aentries = (gdp_json_kv_t *)gdp_arena_alloc(p->arena, len * sizeof(gdp_json_kv_t), sizeof(void *));
    if (!aentries) {
        free(entries);
        jp_err(p, "out of memory");
        return NULL;
    }
    memcpy(aentries, entries, len * sizeof(gdp_json_kv_t));
    free(entries);
    v->u.obj.entries = aentries;
    v->u.obj.len = len;
    return v;
}

static gdp_json_t *jp_parse_value(json_parser_t *p, unsigned depth) {
    if (depth > GDP_MAX_JSON_DEPTH) {
        jp_err(p, "JSON nesting depth exceeded");
        return NULL;
    }
    jp_ws(p);
    if (p->pos >= p->len) {
        jp_err(p, "unexpected end of input");
        return NULL;
    }
    char c = p->src[p->pos];
    if (c == '{') return jp_parse_object(p, depth);
    if (c == '[') return jp_parse_array(p, depth);
    if (c == '"') {
        size_t slen = 0;
        char *s = jp_parse_str_raw(p, &slen);
        if (!s) return NULL;
        gdp_json_t *v = (gdp_json_t *)gdp_arena_calloc(p->arena, 1, sizeof(gdp_json_t));
        if (!v) {
            jp_err(p, "out of memory");
            return NULL;
        }
        v->kind = GDP_JSON_STRING;
        v->u.s.ptr = s;
        v->u.s.len = slen;
        return v;
    }
    if (c == '-' || (c >= '0' && c <= '9')) return jp_parse_number(p);
    if (c == 't' && p->pos + 4u <= p->len && memcmp(p->src + p->pos, "true", 4) == 0) {
        p->pos += 4u;
        gdp_json_t *v = (gdp_json_t *)gdp_arena_calloc(p->arena, 1, sizeof(gdp_json_t));
        if (!v) { jp_err(p, "out of memory"); return NULL; }
        v->kind = GDP_JSON_BOOL;
        v->u.b = true;
        return v;
    }
    if (c == 'f' && p->pos + 5u <= p->len && memcmp(p->src + p->pos, "false", 5) == 0) {
        p->pos += 5u;
        gdp_json_t *v = (gdp_json_t *)gdp_arena_calloc(p->arena, 1, sizeof(gdp_json_t));
        if (!v) { jp_err(p, "out of memory"); return NULL; }
        v->kind = GDP_JSON_BOOL;
        v->u.b = false;
        return v;
    }
    if (c == 'n' && p->pos + 4u <= p->len && memcmp(p->src + p->pos, "null", 4) == 0) {
        p->pos += 4u;
        gdp_json_t *v = (gdp_json_t *)gdp_arena_calloc(p->arena, 1, sizeof(gdp_json_t));
        if (!v) { jp_err(p, "out of memory"); return NULL; }
        v->kind = GDP_JSON_NULL;
        return v;
    }
    jp_err(p, "unexpected token");
    return NULL;
}

bool gdp_json_parse(const char *src, size_t len, gdp_arena_t *arena, gdp_json_t **out,
                    char *err_buf, size_t err_cap) {
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    if (!src || !arena || !out) {
        if (err_buf && err_cap > 0) snprintf(err_buf, err_cap, "null argument");
        return false;
    }
    json_parser_t p = {src, len, 0, arena, err_buf, err_cap, false};
    gdp_json_t *v = jp_parse_value(&p, 0);
    if (!v || p.failed) return false;
    jp_ws(&p);
    if (p.pos != p.len) {
        jp_err(&p, "trailing garbage after JSON document");
        return false;
    }
    *out = v;
    return true;
}

const gdp_json_t *gdp_json_obj_get(const gdp_json_t *obj, const char *key) {
    if (!obj || obj->kind != GDP_JSON_OBJECT || !key) return NULL;
    size_t klen = strlen(key);
    for (size_t i = 0; i < obj->u.obj.len; i++) {
        if (obj->u.obj.entries[i].key_len == klen &&
            (klen == 0 || memcmp(obj->u.obj.entries[i].key, key, klen) == 0)) {
            return obj->u.obj.entries[i].val;
        }
    }
    return NULL;
}

bool gdp_same_json(const gdp_json_t *a, const gdp_json_t *b) {
    if (a == b) return true;
    if (!a || !b) return false;
    if (a->kind != b->kind) {
        if (a->kind == GDP_JSON_INT && b->kind == GDP_JSON_DOUBLE) {
            return (double)a->u.i == b->u.d;
        }
        if (a->kind == GDP_JSON_DOUBLE && b->kind == GDP_JSON_INT) {
            return a->u.d == (double)b->u.i;
        }
        return false;
    }
    switch (a->kind) {
        case GDP_JSON_NULL: return true;
        case GDP_JSON_BOOL: return a->u.b == b->u.b;
        case GDP_JSON_INT:  return a->u.i == b->u.i;
        case GDP_JSON_DOUBLE: return a->u.d == b->u.d;
        case GDP_JSON_STRING:
            return a->u.s.len == b->u.s.len &&
                   (a->u.s.len == 0 || memcmp(a->u.s.ptr, b->u.s.ptr, a->u.s.len) == 0);
        case GDP_JSON_ARRAY:
            if (a->u.arr.len != b->u.arr.len) return false;
            for (size_t i = 0; i < a->u.arr.len; i++) {
                if (!gdp_same_json(a->u.arr.items[i], b->u.arr.items[i])) return false;
            }
            return true;
        case GDP_JSON_OBJECT:
            if (a->u.obj.len != b->u.obj.len) return false;
            for (size_t i = 0; i < a->u.obj.len; i++) {
                const gdp_json_kv_t *ea = &a->u.obj.entries[i];
                const gdp_json_t *vb = NULL;
                for (size_t j = 0; j < b->u.obj.len; j++) {
                    const gdp_json_kv_t *eb = &b->u.obj.entries[j];
                    if (ea->key_len == eb->key_len &&
                        (ea->key_len == 0 || memcmp(ea->key, eb->key, ea->key_len) == 0)) {
                        vb = eb->val;
                        break;
                    }
                }
                if (!vb || !gdp_same_json(ea->val, vb)) return false;
            }
            return true;
    }
    return false;
}

/* =========================================================================
 * 6. Linear Forms, Cells, Monomials, Canonical Keys & Products
 * ========================================================================= */

#define GDP_COL_OPEN  "\xE2\x9F\xA6" /* U+27E6 ⟦ */
#define GDP_COL_CLOSE "\xE2\x9F\xA7" /* U+27E7 ⟧ */

static bool lin_is_exact(const gdp_lin_t *l) {
    for (size_t i = 0; i < l->len; i++) {
        if (!gdp_is_safe_int(l->terms[i].coef)) return false;
    }
    return true;
}

static int64_t lin_get(const gdp_lin_t *l, const char *key) {
    for (size_t i = 0; i < l->len; i++) {
        if (strcmp(l->terms[i].key, key) == 0) return l->terms[i].coef;
    }
    return 0;
}

static bool lin_has_key(const gdp_lin_t *l, const char *key) {
    for (size_t i = 0; i < l->len; i++) {
        if (strcmp(l->terms[i].key, key) == 0) return true;
    }
    return false;
}

static int64_t lin_const(const gdp_lin_t *l) {
    return lin_get(l, "1");
}

static gdp_lin_t lin_zero(void) {
    gdp_lin_t z = {NULL, 0};
    return z;
}

static gdp_lin_t lin_k(gdp_arena_t *a, int64_t val) {
    if (val == 0) return lin_zero();
    gdp_lin_term_t *t = (gdp_lin_term_t *)gdp_arena_alloc(a, sizeof(gdp_lin_term_t), sizeof(void *));
    if (!t) return lin_zero();
    t[0].key = "1";
    t[0].coef = val;
    gdp_lin_t l = {t, 1};
    return l;
}

static gdp_lin_t lin_v(gdp_arena_t *a, const char *name) {
    gdp_lin_term_t *t = (gdp_lin_term_t *)gdp_arena_alloc(a, sizeof(gdp_lin_term_t), sizeof(void *));
    if (!t) return lin_zero();
    t[0].key = gdp_arena_strdup(a, name);
    t[0].coef = 1;
    gdp_lin_t l = {t, 1};
    return l;
}

static gdp_lin_t lin_clone_js_order(gdp_arena_t *a, const gdp_lin_t *src, bool drop_zeros) {
    if (src->len == 0) return lin_zero();
    gdp_lin_term_t *ts = (gdp_lin_term_t *)gdp_arena_alloc(a, src->len * sizeof(gdp_lin_term_t), sizeof(void *));
    if (!ts) return lin_zero();
    size_t n = 0;
    /* JS order: "1" first if present */
    for (size_t i = 0; i < src->len; i++) {
        if (strcmp(src->terms[i].key, "1") == 0) {
            if (!drop_zeros || src->terms[i].coef != 0) {
                ts[n].key = "1";
                ts[n].coef = src->terms[i].coef;
                n++;
            }
            break;
        }
    }
    for (size_t i = 0; i < src->len; i++) {
        if (strcmp(src->terms[i].key, "1") == 0) continue;
        if (!drop_zeros || src->terms[i].coef != 0) {
            ts[n].key = src->terms[i].key;
            ts[n].coef = src->terms[i].coef;
            n++;
        }
    }
    gdp_lin_t out = {n ? ts : NULL, n};
    return out;
}

static bool lin_add_checked(gdp_arena_t *a, const gdp_lin_t *x, const gdp_lin_t *y, gdp_lin_t *out) {
    size_t cap = x->len + y->len;
    if (cap == 0) {
        *out = lin_zero();
        return true;
    }
    gdp_lin_term_t *ts = (gdp_lin_term_t *)gdp_arena_alloc(a, cap * sizeof(gdp_lin_term_t), sizeof(void *));
    if (!ts) return false;
    size_t n = 0;
    /* Iterate x in JS order */
    for (int pass = 0; pass < 2; pass++) {
        for (size_t i = 0; i < x->len; i++) {
            bool is_one = (strcmp(x->terms[i].key, "1") == 0);
            if ((pass == 0) != is_one) continue;
            if (!gdp_is_safe_int(x->terms[i].coef)) return false;
            ts[n++] = x->terms[i];
        }
    }
    /* Merge y in JS order */
    for (int pass = 0; pass < 2; pass++) {
        for (size_t i = 0; i < y->len; i++) {
            bool is_one = (strcmp(y->terms[i].key, "1") == 0);
            if ((pass == 0) != is_one) continue;
            if (!gdp_is_safe_int(y->terms[i].coef)) return false;
            bool found = false;
            for (size_t j = 0; j < n; j++) {
                if (strcmp(ts[j].key, y->terms[i].key) == 0) {
                    int64_t sum = 0;
                    if (!gdp_safe_add(ts[j].coef, y->terms[i].coef, &sum)) return false;
                    ts[j].coef = sum;
                    found = true;
                    break;
                }
            }
            if (!found) ts[n++] = y->terms[i];
        }
    }
    /* Compact zeros and maintain "1" first */
    gdp_lin_t raw = {ts, n};
    *out = lin_clone_js_order(a, &raw, true);
    return !a->oom;
}

static bool lin_scale_checked(gdp_arena_t *a, const gdp_lin_t *x, int64_t f, gdp_lin_t *out) {
    if (!gdp_is_safe_int(f)) return false;
    if (f == 0 || x->len == 0) {
        *out = lin_zero();
        return true;
    }
    gdp_lin_term_t *ts = (gdp_lin_term_t *)gdp_arena_alloc(a, x->len * sizeof(gdp_lin_term_t), sizeof(void *));
    if (!ts) return false;
    size_t n = 0;
    for (int pass = 0; pass < 2; pass++) {
        for (size_t i = 0; i < x->len; i++) {
            bool is_one = (strcmp(x->terms[i].key, "1") == 0);
            if ((pass == 0) != is_one) continue;
            int64_t p = 0;
            if (!gdp_safe_mul(x->terms[i].coef, f, &p)) return false;
            if (p != 0) {
                ts[n].key = x->terms[i].key;
                ts[n].coef = p;
                n++;
            }
        }
    }
    out->terms = n ? ts : NULL;
    out->len = n;
    return true;
}

static bool lin_sub_checked(gdp_arena_t *a, const gdp_lin_t *x, const gdp_lin_t *y, gdp_lin_t *out) {
    gdp_lin_t ny;
    if (!lin_scale_checked(a, y, -1, &ny)) return false;
    return lin_add_checked(a, x, &ny, out);
}

static int cmp_str_ptr_utf16(const void *pa, const void *pb) {
    const char *sa = *(const char *const *)pa;
    const char *sb = *(const char *const *)pb;
    return gdp_cmp_utf16(sa, sb);
}

static char *lin_canon(gdp_arena_t *a, const gdp_lin_t *l) {
    if (l->len == 0) return gdp_arena_strdup(a, "");
    const char **keys = (const char **)gdp_arena_alloc(a, l->len * sizeof(const char *), sizeof(void *));
    if (!keys) return NULL;
    for (size_t i = 0; i < l->len; i++) keys[i] = l->terms[i].key;
    if (l->len > 1) qsort(keys, l->len, sizeof(const char *), cmp_str_ptr_utf16);
    gdp_sb_t sb;
    sb_init(&sb);
    for (size_t i = 0; i < l->len; i++) {
        if (i > 0) sb_putc(&sb, ',');
        sb_puts(&sb, keys[i]);
        sb_putc(&sb, ':');
        sb_put_i64(&sb, lin_get(l, keys[i]));
    }
    return sb_finish_arena(&sb, a, NULL);
}

static char *lin_canon_flip(gdp_arena_t *a, const gdp_lin_t *l) {
    bool has_one = lin_has_key(l, "1");
    size_t n = l->len + (has_one ? 0u : 1u);
    const char **keys = (const char **)gdp_arena_alloc(a, n * sizeof(const char *), sizeof(void *));
    if (!keys) return NULL;
    for (size_t i = 0; i < l->len; i++) keys[i] = l->terms[i].key;
    if (!has_one) keys[l->len] = "1";
    if (n > 1) qsort(keys, n, sizeof(const char *), cmp_str_ptr_utf16);
    gdp_sb_t sb;
    sb_init(&sb);
    bool first = true;
    int64_t c1 = lin_const(l);
    for (size_t i = 0; i < n; i++) {
        int64_t c = 0;
        if (strcmp(keys[i], "1") == 0) {
            c = 1LL - c1;
        } else {
            int64_t v = lin_get(l, keys[i]);
            c = (v == INT64_MIN) ? INT64_MAX : -v;
        }
        if (c != 0) {
            if (!first) sb_putc(&sb, ',');
            first = false;
            sb_puts(&sb, keys[i]);
            sb_putc(&sb, ':');
            sb_put_i64(&sb, c);
        }
    }
    return sb_finish_arena(&sb, a, NULL);
}

static bool is_valid_lit_lin(const gdp_lin_t *l) {
    bool has_var = false;
    int64_t c1 = 0;
    for (size_t i = 0; i < l->len; i++) {
        int64_t c = l->terms[i].coef;
        if (!gdp_is_safe_int(c)) return false;
        if (c == INT64_MIN || !gdp_is_safe_int(-c)) return false;
        if (strcmp(l->terms[i].key, "1") == 0) {
            c1 = c;
        } else if (c != 0) {
            has_var = true;
        }
    }
    int64_t flipped = 0;
    return has_var && gdp_safe_sub(1, c1, &flipped);
}

typedef struct dag_lit_key {
    char *atom;
    bool holds;
} dag_lit_key_t;

static bool make_dag_lit_key(gdp_arena_t *a, const gdp_lin_t *lin, bool holds, dag_lit_key_t *out) {
    /* Non-zero keys sorted by UTF-16 */
    gdp_lin_t nz = lin_clone_js_order(a, lin, true);
    char *sa = lin_canon(a, &nz);
    char *sb_str = lin_canon_flip(a, &nz);
    if (!sa || !sb_str) return false;
    if (gdp_cmp_utf16(sb_str, sa) < 0) {
        out->atom = sb_str;
        out->holds = !holds;
    } else {
        out->atom = sa;
        out->holds = holds;
    }
    return true;
}

static bool is_bad_var_name(const char *name) {
    if (!name || name[0] == '\0' || strcmp(name, "1") == 0) return true;
    for (const unsigned char *p = (const unsigned char *)name; *p; p++) {
        unsigned char c = *p;
        if (c == '*' || c == '[' || c == ']' || c == ',' || c == ':' || c == '|') return true;
        /* Check UTF-8 for ⟦ (E2 9F A6), ⟧ (E2 9F A7), ⟨ (E2 9F A8), ⟩ (E2 9F A9) */
        if (c == 0xE2u && p[1] == 0x9Fu &&
            (p[2] == 0xA6u || p[2] == 0xA7u || p[2] == 0xA8u || p[2] == 0xA9u)) {
            return true;
        }
    }
    return false;
}

static bool is_plain_map(const char *name) {
    return !is_bad_var_name(name);
}

static bool has_col_marker(const char *name) {
    return strstr(name, GDP_COL_OPEN) != NULL;
}

static char **factors_of(gdp_arena_t *a, const char *name, size_t *out_n) {
    size_t count = 1;
    size_t depth = 0;
    for (const char *p = name; *p; p++) {
        if (*p == '[') depth++;
        else if (*p == ']' && depth > 0) depth--;
        else if (*p == '*' && depth == 0) count++;
    }
    char **fs = (char **)gdp_arena_alloc(a, count * sizeof(char *), sizeof(void *));
    if (!fs) return NULL;
    size_t idx = 0, start = 0;
    depth = 0;
    size_t len = strlen(name);
    for (size_t i = 0; i <= len; i++) {
        char ch = name[i];
        if (ch == '[') depth++;
        else if (ch == ']' && depth > 0) depth--;
        else if ((ch == '*' && depth == 0) || ch == '\0') {
            fs[idx++] = gdp_arena_strndup(a, name + start, i - start);
            start = i + 1u;
        }
    }
    *out_n = idx;
    return fs;
}

static bool is_monomial_name(const char *name) {
    size_t depth = 0;
    for (const char *p = name; *p; p++) {
        if (*p == '[') depth++;
        else if (*p == ']' && depth > 0) depth--;
        else if (*p == '*' && depth == 0) return true;
    }
    return false;
}

static bool is_cell_name(const char *name) {
    return strchr(name, '[') != NULL && !is_monomial_name(name);
}

static bool lin_times(gdp_arena_t *a, const gdp_lin_t *x, const gdp_lin_t *y, gdp_lin_t *out) {
    gdp_lin_t acc = lin_zero();
    for (int px = 0; px < 2; px++) {
        for (size_t ix = 0; ix < x->len; ix++) {
            bool x_one = (strcmp(x->terms[ix].key, "1") == 0);
            if ((px == 0) != x_one) continue;
            const char *p = x->terms[ix].key;
            int64_t cp = x->terms[ix].coef;
            for (int py = 0; py < 2; py++) {
                for (size_t iy = 0; iy < y->len; iy++) {
                    bool y_one = (strcmp(y->terms[iy].key, "1") == 0);
                    if ((py == 0) != y_one) continue;
                    const char *q = y->terms[iy].key;
                    int64_t cq = y->terms[iy].coef;
                    if (has_col_marker(p) || has_col_marker(q)) return false;
                    int64_t prod = 0;
                    if (!gdp_safe_mul(cp, cq, &prod)) return false;
                    if (prod == 0) continue;

                    size_t nf1 = 0, nf2 = 0;
                    char **f1 = x_one ? NULL : factors_of(a, p, &nf1);
                    char **f2 = y_one ? NULL : factors_of(a, q, &nf2);
                    size_t nf = nf1 + nf2;
                    const char *mkey = "1";
                    if (nf > 0) {
                        const char **allf = (const char **)gdp_arena_alloc(a, nf * sizeof(const char *), sizeof(void *));
                        if (!allf) return false;
                        for (size_t k = 0; k < nf1; k++) allf[k] = f1[k];
                        for (size_t k = 0; k < nf2; k++) allf[nf1 + k] = f2[k];
                        if (nf > 1) qsort(allf, nf, sizeof(const char *), cmp_str_ptr_utf16);
                        gdp_sb_t sb;
                        sb_init(&sb);
                        for (size_t k = 0; k < nf; k++) {
                            if (k > 0) sb_putc(&sb, '*');
                            sb_puts(&sb, allf[k]);
                        }
                        mkey = sb_finish_arena(&sb, a, NULL);
                        if (!mkey) return false;
                    }
                    gdp_lin_term_t term = {mkey, prod};
                    gdp_lin_t single = {&term, 1};
                    gdp_lin_t next_acc;
                    if (!lin_add_checked(a, &acc, &single, &next_acc)) return false;
                    acc = next_acc;
                }
            }
        }
    }
    *out = acc;
    return true;
}

/* =========================================================================
 * 7. Linear & Cutting-Plane Derivation and Witness Checkers
 * ========================================================================= */

bool gdp_check_refutation(const gdp_constraint_t *constraints, size_t n_constraints,
                          const gdp_step_t *steps, size_t n_steps, bool integral) {
    if (!steps || n_steps == 0) return false;
    if (n_constraints > 0 && !constraints) return false;

    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);

    gdp_lin_t *rows = (gdp_lin_t *)gdp_arena_calloc(&arena, n_steps, sizeof(gdp_lin_t));
    bool *strict = (bool *)gdp_arena_calloc(&arena, n_steps, sizeof(bool));
    if (!rows || !strict) {
        gdp_arena_destroy(&arena);
        return false;
    }

    bool ok = true;
    for (size_t i = 0; i < n_steps; i++) {
        const gdp_step_t *s = &steps[i];
        switch (s->kind) {
            case GDP_STEP_INPUT: {
                if (s->index >= n_constraints) { ok = false; break; }
                const gdp_constraint_t *c = &constraints[s->index];
                if (!lin_is_exact(&c->lin)) { ok = false; break; }
                rows[i] = lin_clone_js_order(&arena, &c->lin, false);
                strict[i] = !integral && c->strict;
                break;
            }
            case GDP_STEP_COMBINE: {
                if (s->index >= i || s->b >= i ||
                    !gdp_is_safe_int(s->ma) || !gdp_is_safe_int(s->mb) ||
                    s->ma <= 0 || s->mb <= 0) {
                    ok = false;
                    break;
                }
                const gdp_lin_t *ra = &rows[s->index];
                const gdp_lin_t *rb = &rows[s->b];
                size_t cap = ra->len + rb->len;
                gdp_lin_term_t *ts = cap ? (gdp_lin_term_t *)gdp_arena_alloc(&arena, cap * sizeof(gdp_lin_term_t), sizeof(void *)) : NULL;
                if (cap && !ts) { ok = false; break; }
                size_t n = 0;
                const gdp_lin_t *srcs[2] = {ra, rb};
                int64_t mults[2] = {s->ma, s->mb};
                for (int si = 0; si < 2 && ok; si++) {
                    const gdp_lin_t *src = srcs[si];
                    int64_t m = mults[si];
                    for (int pass = 0; pass < 2 && ok; pass++) {
                        for (size_t k = 0; k < src->len; k++) {
                            bool is_one = (strcmp(src->terms[k].key, "1") == 0);
                            if ((pass == 0) != is_one) continue;
                            int64_t prod = 0;
                            if (!gdp_safe_mul(m, src->terms[k].coef, &prod)) { ok = false; break; }
                            bool found = false;
                            for (size_t j = 0; j < n; j++) {
                                if (strcmp(ts[j].key, src->terms[k].key) == 0) {
                                    int64_t sum = 0;
                                    if (!gdp_safe_add(ts[j].coef, prod, &sum)) { ok = false; break; }
                                    ts[j].coef = sum;
                                    found = true;
                                    break;
                                }
                            }
                            if (!ok) break;
                            if (!found) {
                                ts[n].key = src->terms[k].key;
                                ts[n].coef = prod;
                                n++;
                            }
                        }
                    }
                }
                if (!ok) break;
                rows[i].terms = ts;
                rows[i].len = n;
                if (!lin_is_exact(&rows[i])) { ok = false; break; }
                strict[i] = strict[s->index] || strict[s->b];
                break;
            }
            case GDP_STEP_CUT: {
                if (!integral || s->index >= i || !gdp_is_safe_int(s->ma) || s->ma <= 0) {
                    ok = false;
                    break;
                }
                const gdp_lin_t *row = &rows[s->index];
                int64_t g = s->ma;
                for (size_t k = 0; k < row->len; k++) {
                    if (strcmp(row->terms[k].key, "1") == 0) continue;
                    if (row->terms[k].coef % g != 0) { ok = false; break; }
                }
                if (!ok) break;
                size_t cap = row->len + 1u;
                gdp_lin_term_t *ts = (gdp_lin_term_t *)gdp_arena_alloc(&arena, cap * sizeof(gdp_lin_term_t), sizeof(void *));
                if (!ts) { ok = false; break; }
                int64_t cc = 0;
                if (!gdp_ceil_div_i64(lin_const(row), g, &cc)) { ok = false; break; }
                size_t n = 0;
                ts[n].key = "1";
                ts[n].coef = cc;
                n++;
                for (size_t k = 0; k < row->len; k++) {
                    if (strcmp(row->terms[k].key, "1") == 0) continue;
                    ts[n].key = row->terms[k].key;
                    ts[n].coef = row->terms[k].coef / g;
                    n++;
                }
                rows[i].terms = ts;
                rows[i].len = n;
                strict[i] = false;
                break;
            }
            default:
                ok = false;
                break;
        }
        if (!ok || arena.oom) {
            ok = false;
            break;
        }
    }

    if (ok) {
        const gdp_lin_t *last = &rows[n_steps - 1u];
        int64_t c = lin_const(last);
        bool last_strict = strict[n_steps - 1u];
        for (size_t k = 0; k < last->len; k++) {
            if (strcmp(last->terms[k].key, "1") == 0) continue;
            if (last->terms[k].coef != 0) { ok = false; break; }
        }
        if (ok) {
            ok = (c > 0) || (last_strict && c >= 0);
        }
    }

    gdp_arena_destroy(&arena);
    return ok;
}

bool gdp_check_witness(const gdp_constraint_t *constraints, size_t n_constraints,
                       const char *const *var_names, const int64_t *var_vals, size_t n_vars) {
    if (n_constraints > 0 && !constraints) return false;
    if (n_vars > 0 && (!var_names || !var_vals)) return false;
    for (size_t ci = 0; ci < n_constraints; ci++) {
        const gdp_lin_t *l = &constraints[ci].lin;
        int64_t sum = 0;
        for (int pass = 0; pass < 2; pass++) {
            for (size_t k = 0; k < l->len; k++) {
                bool is_one = (strcmp(l->terms[k].key, "1") == 0);
                if ((pass == 0) != is_one) continue;
                int64_t a = l->terms[k].coef;
                int64_t val = 1;
                if (!is_one) {
                    bool found = false;
                    for (size_t vi = 0; vi < n_vars; vi++) {
                        if (var_names[vi] && strcmp(var_names[vi], l->terms[k].key) == 0) {
                            val = var_vals[vi];
                            found = true;
                            break;
                        }
                    }
                    if (!found) return false;
                }
                int64_t term = 0;
                if (!gdp_safe_mul(a, val, &term)) return false;
                if (!gdp_safe_add(sum, term, &sum)) return false;
            }
        }
        if (sum > 0) return false;
    }
    return true;
}

/* =========================================================================
 * 8. Per-Context Term Columns, Path Decisions, Leaf Rows, Tree & DagCert
 * ========================================================================= */

typedef struct kern_ctx {
    gdp_arena_t *arena;
    /* Structural term interning table (thread-safe: owned per check call) */
    const gdp_e_t **terms;
    char **term_keys;
    size_t n_terms;
    size_t cap_terms;
    bool error;
} kern_ctx_t;

static void ctx_init(kern_ctx_t *ctx, gdp_arena_t *arena) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->arena = arena;
}

static void sb_append_e_key(gdp_sb_t *sb, const gdp_e_t *e);
static void sb_append_c_key(gdp_sb_t *sb, const gdp_c_t *c);

static void sb_append_e_key(gdp_sb_t *sb, const gdp_e_t *e) {
    if (!e) { sb_puts(sb, "null"); return; }
    sb_putc(sb, '{');
    switch (e->op) {
        case GDP_E_VAR:
            sb_puts(sb, "\"name\":");
            sb_put_json_str(sb, e->name ? e->name : "", e->name ? strlen(e->name) : 0);
            sb_puts(sb, ",\"op\":\"var\"");
            break;
        case GDP_E_CONST:
            sb_puts(sb, "\"op\":\"const\",\"value\":");
            sb_put_u64(sb, e->val);
            break;
        case GDP_E_ADD: case GDP_E_SUB: case GDP_E_MIN: case GDP_E_MAX: case GDP_E_PROD: {
            const char *op = (e->op == GDP_E_ADD) ? "add" : (e->op == GDP_E_SUB) ? "sub"
                           : (e->op == GDP_E_MIN) ? "min" : (e->op == GDP_E_MAX) ? "max" : "prod";
            sb_puts(sb, "\"a\":"); sb_append_e_key(sb, e->a);
            sb_puts(sb, ",\"b\":"); sb_append_e_key(sb, e->b);
            sb_puts(sb, ",\"op\":\""); sb_puts(sb, op); sb_putc(sb, '"');
            break;
        }
        case GDP_E_MUL:
            sb_puts(sb, "\"a\":"); sb_append_e_key(sb, e->a);
            sb_puts(sb, ",\"k\":"); sb_put_u64(sb, e->val);
            sb_puts(sb, ",\"op\":\"mul\"");
            break;
        case GDP_E_IF:
            sb_puts(sb, "\"c\":"); sb_append_c_key(sb, e->cond);
            sb_puts(sb, ",\"else\":"); sb_append_e_key(sb, e->b);
            sb_puts(sb, ",\"op\":\"if\",\"then\":"); sb_append_e_key(sb, e->a);
            break;
        case GDP_E_GET:
            sb_puts(sb, "\"key\":"); sb_append_e_key(sb, e->a);
            sb_puts(sb, ",\"map\":");
            sb_put_json_str(sb, e->name ? e->name : "", e->name ? strlen(e->name) : 0);
            sb_puts(sb, ",\"op\":\"get\"");
            break;
        case GDP_E_TUP:
            sb_puts(sb, "\"a\":"); sb_append_e_key(sb, e->a);
            sb_puts(sb, ",\"b\":"); sb_append_e_key(sb, e->b);
            sb_puts(sb, ",\"op\":\"tup\"");
            break;
        case GDP_E_PROJ:
            sb_puts(sb, "\"a\":"); sb_append_e_key(sb, e->a);
            sb_puts(sb, ",\"k\":"); sb_put_u64(sb, e->val);
            sb_puts(sb, ",\"op\":\"proj\"");
            break;
    }
    sb_putc(sb, '}');
}

static void sb_append_c_key(gdp_sb_t *sb, const gdp_c_t *c) {
    if (!c) { sb_puts(sb, "null"); return; }
    sb_putc(sb, '{');
    switch (c->op) {
        case GDP_C_LT: case GDP_C_LE: case GDP_C_EQ: {
            const char *op = (c->op == GDP_C_LT) ? "<" : (c->op == GDP_C_LE) ? "<=" : "=";
            sb_puts(sb, "\"a\":"); sb_append_e_key(sb, c->a);
            sb_puts(sb, ",\"b\":"); sb_append_e_key(sb, c->b);
            sb_puts(sb, ",\"op\":\""); sb_puts(sb, op); sb_putc(sb, '"');
            break;
        }
        case GDP_C_AND: case GDP_C_OR:
            sb_puts(sb, "\"op\":\""); sb_puts(sb, c->op == GDP_C_AND ? "and" : "or");
            sb_puts(sb, "\",\"xs\":[");
            for (size_t i = 0; i < c->n_xs; i++) {
                if (i > 0) sb_putc(sb, ',');
                sb_append_c_key(sb, c->xs[i]);
            }
            sb_putc(sb, ']');
            break;
        case GDP_C_NOT:
            sb_puts(sb, "\"op\":\"not\",\"x\":");
            sb_append_c_key(sb, c->x);
            break;
        case GDP_C_FLAG:
            sb_puts(sb, "\"name\":");
            sb_put_json_str(sb, c->name ? c->name : "", c->name ? strlen(c->name) : 0);
            sb_puts(sb, ",\"op\":\"flag\"");
            break;
        case GDP_C_ALL:
            sb_puts(sb, "\"c\":"); sb_append_c_key(sb, c->x);
            sb_puts(sb, ",\"key\":");
            sb_put_json_str(sb, c->name ? c->name : "", c->name ? strlen(c->name) : 0);
            if (c->n_keys > 0) {
                sb_puts(sb, ",\"keys\":[");
                for (size_t i = 0; i < c->n_keys; i++) {
                    if (i > 0) sb_putc(sb, ',');
                    sb_put_json_str(sb, c->keys[i], strlen(c->keys[i]));
                }
                sb_putc(sb, ']');
            }
            sb_puts(sb, ",\"op\":\"all\"");
            if (c->witness) {
                sb_puts(sb, ",\"witness\":");
                sb_append_e_key(sb, c->witness);
            }
            break;
    }
    sb_putc(sb, '}');
}

static const char *ctx_term_column(kern_ctx_t *ctx, const gdp_e_t *e) {
    gdp_sb_t sb;
    sb_init(&sb);
    sb_append_e_key(&sb, e);
    size_t klen = 0;
    char *key = sb_finish_arena(&sb, ctx->arena, &klen);
    if (!key) { ctx->error = true; return NULL; }
    for (size_t i = 0; i < ctx->n_terms; i++) {
        if (strcmp(ctx->term_keys[i], key) == 0) {
            char buf[48];
            snprintf(buf, sizeof(buf), GDP_COL_OPEN "%zu" GDP_COL_CLOSE, i);
            return gdp_arena_strdup(ctx->arena, buf);
        }
    }
    if (ctx->n_terms == ctx->cap_terms) {
        size_t ncap = ctx->cap_terms ? ctx->cap_terms * 2u : 16u;
        const gdp_e_t **nt = (const gdp_e_t **)gdp_arena_alloc(ctx->arena, ncap * sizeof(const gdp_e_t *), sizeof(void *));
        char **nk = (char **)gdp_arena_alloc(ctx->arena, ncap * sizeof(char *), sizeof(void *));
        if (!nt || !nk) { ctx->error = true; return NULL; }
        if (ctx->n_terms > 0) {
            memcpy(nt, ctx->terms, ctx->n_terms * sizeof(const gdp_e_t *));
            memcpy(nk, ctx->term_keys, ctx->n_terms * sizeof(char *));
        }
        ctx->terms = nt;
        ctx->term_keys = nk;
        ctx->cap_terms = ncap;
    }
    size_t id = ctx->n_terms++;
    ctx->terms[id] = e;
    ctx->term_keys[id] = key;
    char buf[48];
    snprintf(buf, sizeof(buf), GDP_COL_OPEN "%zu" GDP_COL_CLOSE, id);
    return gdp_arena_strdup(ctx->arena, buf);
}

static const gdp_e_t *ctx_column_term(const kern_ctx_t *ctx, const char *name) {
    size_t open_len = strlen(GDP_COL_OPEN);
    size_t close_len = strlen(GDP_COL_CLOSE);
    size_t nlen = strlen(name);
    if (nlen <= open_len + close_len) return NULL;
    if (memcmp(name, GDP_COL_OPEN, open_len) != 0) return NULL;
    if (memcmp(name + nlen - close_len, GDP_COL_CLOSE, close_len) != 0) return NULL;
    size_t idx = 0;
    for (size_t i = open_len; i < nlen - close_len; i++) {
        if (name[i] < '0' || name[i] > '9') return NULL;
        idx = idx * 10u + (size_t)(name[i] - '0');
    }
    if (idx >= ctx->n_terms) return NULL;
    return ctx->terms[idx];
}

typedef struct path_entry {
    const char *key;
    gdp_lin_t lin;
    bool holds;
} path_entry_t;

typedef struct kern_path {
    path_entry_t *entries;
    size_t len;
    size_t cap;
} kern_path_t;

static bool path_push(gdp_arena_t *a, kern_path_t *p, const char *key, gdp_lin_t lin, bool holds) {
    if (p->len == p->cap) {
        size_t ncap = p->cap ? p->cap * 2u : 16u;
        path_entry_t *ne = (path_entry_t *)gdp_arena_alloc(a, ncap * sizeof(path_entry_t), sizeof(void *));
        if (!ne) return false;
        if (p->len > 0) memcpy(ne, p->entries, p->len * sizeof(path_entry_t));
        p->entries = ne;
        p->cap = ncap;
    }
    p->entries[p->len].key = key;
    p->entries[p->len].lin = lin;
    p->entries[p->len].holds = holds;
    p->len++;
    return true;
}

static const path_entry_t *path_find(const kern_path_t *p, const char *key) {
    for (size_t i = 0; i < p->len; i++) {
        if (strcmp(p->entries[i].key, key) == 0) return &p->entries[i];
    }
    return NULL;
}

/* Tri-state boolean: -1 = unknown, 0 = false, 1 = true */
static int kern_decide(gdp_arena_t *a, const gdp_lin_t *lin, const kern_path_t *path) {
    bool is_const = true;
    for (size_t i = 0; i < lin->len; i++) {
        if (!gdp_is_safe_int(lin->terms[i].coef)) return -1;
        if (strcmp(lin->terms[i].key, "1") != 0 && lin->terms[i].coef != 0) is_const = false;
    }
    if (is_const) return lin_const(lin) <= 0 ? 1 : 0;
    char *c = lin_canon(a, lin);
    if (!c) return -1;
    const path_entry_t *e = path_find(path, c);
    if (e) return e->holds ? 1 : 0;
    char *cf = lin_canon_flip(a, lin);
    if (!cf) return -1;
    e = path_find(path, cf);
    if (e) return e->holds ? 0 : 1;
    return -1;
}

static bool kern_try_linear(kern_ctx_t *ctx, const gdp_e_t *e, const kern_path_t *path, gdp_lin_t *out);
static int kern_try_truth(kern_ctx_t *ctx, const gdp_c_t *c, const kern_path_t *path);

static bool kern_try_linear(kern_ctx_t *ctx, const gdp_e_t *e, const kern_path_t *path, gdp_lin_t *out) {
    if (!e || ctx->error) return false;
    gdp_arena_t *a = ctx->arena;
    switch (e->op) {
        case GDP_E_VAR:
            if (is_bad_var_name(e->name)) return false;
            *out = lin_v(a, e->name);
            return !a->oom;
        case GDP_E_CONST:
            if (e->val > (uint64_t)GDP_SAFE_MAX) return false;
            *out = lin_k(a, (int64_t)e->val);
            return !a->oom;
        case GDP_E_MUL: {
            gdp_lin_t la;
            if (!kern_try_linear(ctx, e->a, path, &la)) return false;
            if (e->val > (uint64_t)GDP_SAFE_MAX) return false;
            return lin_scale_checked(a, &la, (int64_t)e->val, out);
        }
        case GDP_E_PROD: {
            gdp_lin_t la, lb;
            if (!kern_try_linear(ctx, e->a, path, &la)) return false;
            if (!kern_try_linear(ctx, e->b, path, &lb)) return false;
            return lin_times(a, &la, &lb, out);
        }
        case GDP_E_ADD: {
            gdp_lin_t la, lb;
            if (!kern_try_linear(ctx, e->a, path, &la)) return false;
            if (!kern_try_linear(ctx, e->b, path, &lb)) return false;
            return lin_add_checked(a, &la, &lb, out);
        }
        case GDP_E_SUB:
        case GDP_E_MIN:
        case GDP_E_MAX: {
            gdp_lin_t la, lb, ab, ba;
            if (!kern_try_linear(ctx, e->a, path, &la)) return false;
            if (!kern_try_linear(ctx, e->b, path, &lb)) return false;
            if (!lin_sub_checked(a, &la, &lb, &ab)) return false;
            if (!lin_sub_checked(a, &lb, &la, &ba)) return false;
            int a_le_b = kern_decide(a, &ab, path);
            int b_le_a = kern_decide(a, &ba, path);
            if (e->op == GDP_E_SUB) {
                if (b_le_a == 1) { *out = ab; return true; }
                if (b_le_a == 0) { *out = lin_zero(); return true; }
                const char *col = ctx_term_column(ctx, e);
                if (!col) return false;
                *out = lin_v(a, col);
                return !a->oom;
            } else if (e->op == GDP_E_MIN) {
                if (a_le_b == 1) { *out = la; return true; }
                if (a_le_b == 0) { *out = lb; return true; }
                const char *col = ctx_term_column(ctx, e);
                if (!col) return false;
                *out = lin_v(a, col);
                return !a->oom;
            } else {
                if (a_le_b == 1) { *out = lb; return true; }
                if (a_le_b == 0) { *out = la; return true; }
                const char *col = ctx_term_column(ctx, e);
                if (!col) return false;
                *out = lin_v(a, col);
                return !a->oom;
            }
        }
        case GDP_E_IF: {
            int t = kern_try_truth(ctx, e->cond, path);
            if (ctx->error) return false;
            if (t == -1) {
                const char *col = ctx_term_column(ctx, e);
                if (!col) return false;
                *out = lin_v(a, col);
                return !a->oom;
            }
            return kern_try_linear(ctx, t == 1 ? e->a : e->b, path, out);
        }
        case GDP_E_GET: {
            if (!is_plain_map(e->name)) return false;
            gdp_lin_t kl;
            if (!kern_try_linear(ctx, e->a, path, &kl)) return false;
            char *kc = lin_canon(a, &kl);
            if (!kc) return false;
            gdp_sb_t sb;
            sb_init(&sb);
            sb_puts(&sb, e->name);
            sb_putc(&sb, '[');
            sb_puts(&sb, kc);
            sb_putc(&sb, ']');
            char *cell = sb_finish_arena(&sb, a, NULL);
            if (!cell) return false;
            *out = lin_v(a, cell);
            return !a->oom;
        }
        case GDP_E_TUP:
        case GDP_E_PROJ:
            return false;
    }
    return false;
}

typedef struct kern_cmp {
    gdp_lin_t when[2];
    size_t n_when;
    gdp_lin_t unless[2];
    size_t n_unless;
} kern_cmp_t;

static bool kern_try_comparison(kern_ctx_t *ctx, const gdp_c_t *c, const kern_path_t *path, kern_cmp_t *out) {
    if (c->op != GDP_C_LT && c->op != GDP_C_LE && c->op != GDP_C_EQ) return false;
    gdp_lin_t la, lb, ab, ba;
    if (!kern_try_linear(ctx, c->a, path, &la)) return false;
    if (!kern_try_linear(ctx, c->b, path, &lb)) return false;
    if (!lin_sub_checked(ctx->arena, &la, &lb, &ab)) return false;
    if (!lin_sub_checked(ctx->arena, &lb, &la, &ba)) return false;
    gdp_lin_t one = lin_k(ctx->arena, 1);
    if (c->op == GDP_C_LE) {
        out->when[0] = ab;
        out->n_when = 1;
        if (!lin_add_checked(ctx->arena, &ba, &one, &out->unless[0])) return false;
        out->n_unless = 1;
        return true;
    }
    if (c->op == GDP_C_LT) {
        if (!lin_add_checked(ctx->arena, &ab, &one, &out->when[0])) return false;
        out->n_when = 1;
        out->unless[0] = ba;
        out->n_unless = 1;
        return true;
    }
    /* EQ */
    out->when[0] = ab;
    out->when[1] = ba;
    out->n_when = 2;
    if (!lin_add_checked(ctx->arena, &ab, &one, &out->unless[0])) return false;
    if (!lin_add_checked(ctx->arena, &ba, &one, &out->unless[1])) return false;
    out->n_unless = 2;
    return true;
}

static int kern_try_truth(kern_ctx_t *ctx, const gdp_c_t *c, const kern_path_t *path) {
    if (!c || ctx->error) return -1;
    switch (c->op) {
        case GDP_C_FLAG:
            ctx->error = true;
            return -1;
        case GDP_C_ALL:
            return -1;
        case GDP_C_NOT: {
            int t = kern_try_truth(ctx, c->x, path);
            if (ctx->error || t == -1) return -1;
            return t ? 0 : 1;
        }
        case GDP_C_AND:
        case GDP_C_OR: {
            int dom = (c->op == GDP_C_OR) ? 1 : 0;
            bool all_other = true;
            for (size_t i = 0; i < c->n_xs; i++) {
                int t = kern_try_truth(ctx, c->xs[i], path);
                if (ctx->error) return -1;
                if (t == dom) return dom;
                if (t != (1 - dom)) all_other = false;
            }
            return all_other ? (1 - dom) : -1;
        }
        case GDP_C_LT:
        case GDP_C_LE:
        case GDP_C_EQ: {
            kern_cmp_t cmp;
            if (!kern_try_comparison(ctx, c, path, &cmp)) return -1;
            bool all_true = true;
            for (size_t i = 0; i < cmp.n_when; i++) {
                int d = kern_decide(ctx->arena, &cmp.when[i], path);
                if (d == 0) return 0;
                if (d != 1) all_true = false;
            }
            return all_true ? 1 : -1;
        }
    }
    return -1;
}

typedef struct lin_vec {
    gdp_lin_t *items;
    size_t len;
    size_t cap;
} lin_vec_t;

static bool lin_vec_push(gdp_arena_t *a, lin_vec_t *v, gdp_lin_t l) {
    if (v->len == v->cap) {
        size_t ncap = v->cap ? v->cap * 2u : 16u;
        gdp_lin_t *ni = (gdp_lin_t *)gdp_arena_alloc(a, ncap * sizeof(gdp_lin_t), sizeof(void *));
        if (!ni) return false;
        if (v->len > 0) memcpy(ni, v->items, v->len * sizeof(gdp_lin_t));
        v->items = ni;
        v->cap = ncap;
    }
    v->items[v->len++] = l;
    return true;
}

static bool kern_try_facts(kern_ctx_t *ctx, const gdp_c_t *c, const kern_path_t *path,
                           bool positive, lin_vec_t *out) {
    if (!c || ctx->error) return false;
    switch (c->op) {
        case GDP_C_FLAG:
            ctx->error = true;
            return false;
        case GDP_C_ALL:
            return true;
        case GDP_C_NOT:
            return kern_try_facts(ctx, c->x, path, !positive, out);
        case GDP_C_AND:
        case GDP_C_OR: {
            if ((c->op == GDP_C_AND) == positive) {
                for (size_t i = 0; i < c->n_xs; i++) {
                    if (!kern_try_facts(ctx, c->xs[i], path, positive, out)) return false;
                }
                return true;
            }
            const gdp_c_t *sole = NULL;
            size_t open_count = 0;
            int falsified_val = positive ? 0 : 1;
            for (size_t i = 0; i < c->n_xs; i++) {
                int t = kern_try_truth(ctx, c->xs[i], path);
                if (ctx->error) return false;
                if (t != falsified_val) {
                    sole = c->xs[i];
                    open_count++;
                }
            }
            if (open_count == 0) return lin_vec_push(ctx->arena, out, lin_k(ctx->arena, 1));
            if (open_count == 1) return kern_try_facts(ctx, sole, path, positive, out);
            return true;
        }
        case GDP_C_LT:
        case GDP_C_LE:
        case GDP_C_EQ: {
            kern_cmp_t cmp;
            if (!kern_try_comparison(ctx, c, path, &cmp)) return !ctx->error;
            if (positive) {
                for (size_t i = 0; i < cmp.n_when; i++) {
                    if (!lin_vec_push(ctx->arena, out, cmp.when[i])) return false;
                }
                return true;
            }
            size_t open_idx = 0;
            size_t open_count = 0;
            for (size_t i = 0; i < cmp.n_unless; i++) {
                if (kern_decide(ctx->arena, &cmp.unless[i], path) != 0) {
                    open_idx = i;
                    open_count++;
                }
            }
            if (open_count == 0) return lin_vec_push(ctx->arena, out, lin_k(ctx->arena, 1));
            if (open_count == 1) return lin_vec_push(ctx->arena, out, cmp.unless[open_idx]);
            return true;
        }
    }
    return false;
}

static bool kern_try_decided(kern_ctx_t *ctx, const gdp_e_t *e, const kern_path_t *path) {
    if (!e || ctx->error) return false;
    if (e->op == GDP_E_IF) {
        int t = kern_try_truth(ctx, e->cond, path);
        return !ctx->error && t != -1;
    }
    if (e->op == GDP_E_SUB || e->op == GDP_E_MIN || e->op == GDP_E_MAX) {
        gdp_lin_t la, lb, diff;
        if (!kern_try_linear(ctx, e->a, path, &la)) return false;
        if (!kern_try_linear(ctx, e->b, path, &lb)) return false;
        if (e->op == GDP_E_SUB) {
            if (!lin_sub_checked(ctx->arena, &lb, &la, &diff)) return false;
        } else {
            if (!lin_sub_checked(ctx->arena, &la, &lb, &diff)) return false;
        }
        return kern_decide(ctx->arena, &diff, path) != -1;
    }
    return true;
}

static bool kern_try_term_rows(kern_ctx_t *ctx, const char *name, const kern_path_t *path, lin_vec_t *out) {
    const gdp_e_t *e = ctx_column_term(ctx, name);
    if (!e) { ctx->error = true; return false; }
    gdp_arena_t *a = ctx->arena;
    gdp_lin_t col = lin_v(a, name);
    if (e->op == GDP_E_MIN || e->op == GDP_E_MAX || e->op == GDP_E_SUB) {
        gdp_lin_t la, lb;
        if (kern_try_linear(ctx, e->a, path, &la) && kern_try_linear(ctx, e->b, path, &lb)) {
            gdp_lin_t r1, r2;
            if (e->op == GDP_E_MIN) {
                if (lin_sub_checked(a, &col, &la, &r1)) lin_vec_push(a, out, r1);
                if (lin_sub_checked(a, &col, &lb, &r2)) lin_vec_push(a, out, r2);
            } else if (e->op == GDP_E_MAX) {
                if (lin_sub_checked(a, &la, &col, &r1)) lin_vec_push(a, out, r1);
                if (lin_sub_checked(a, &lb, &col, &r2)) lin_vec_push(a, out, r2);
            } else {
                gdp_lin_t ab;
                if (lin_sub_checked(a, &la, &lb, &ab) && lin_sub_checked(a, &ab, &col, &r1)) {
                    lin_vec_push(a, out, r1);
                }
                if (lin_sub_checked(a, &col, &la, &r2)) lin_vec_push(a, out, r2);
            }
        }
    } else if (e->op == GDP_E_IF) {
        gdp_lin_t la, lb;
        if (kern_try_linear(ctx, e->a, path, &la) && kern_try_linear(ctx, e->b, path, &lb)) {
            bool ca = true, cb = true;
            for (size_t i = 0; i < la.len; i++) if (strcmp(la.terms[i].key, "1") != 0 && la.terms[i].coef != 0) ca = false;
            for (size_t i = 0; i < lb.len; i++) if (strcmp(lb.terms[i].key, "1") != 0 && lb.terms[i].coef != 0) cb = false;
            if (ca && cb) {
                gdp_lin_t ab, r1;
                if (lin_add_checked(a, &la, &lb, &ab) && lin_sub_checked(a, &col, &ab, &r1)) {
                    lin_vec_push(a, out, r1);
                }
            }
        }
    }
    if (ctx->error) return false;
    if (kern_try_decided(ctx, e, path)) {
        gdp_lin_t r;
        if (kern_try_linear(ctx, e, path, &r)) {
            gdp_lin_t d1, d2;
            if (lin_sub_checked(a, &col, &r, &d1)) lin_vec_push(a, out, d1);
            if (lin_sub_checked(a, &r, &col, &d2)) lin_vec_push(a, out, d2);
        }
    }
    return !ctx->error && !a->oom;
}

static gdp_lin_t parse_cell_key_lin(gdp_arena_t *a, const char *text) {
    size_t len = strlen(text);
    if (len == 0) return lin_zero();
    size_t count = 1, depth = 0;
    for (size_t i = 0; i < len; i++) {
        if (text[i] == '[') depth++;
        else if (text[i] == ']' && depth > 0) depth--;
        else if (text[i] == ',' && depth == 0) count++;
    }
    gdp_lin_term_t *ts = (gdp_lin_term_t *)gdp_arena_alloc(a, count * sizeof(gdp_lin_term_t), sizeof(void *));
    if (!ts) return lin_zero();
    size_t n = 0, start = 0;
    depth = 0;
    for (size_t i = 0; i <= len; i++) {
        char ch = text[i];
        if (ch == '[') depth++;
        else if (ch == ']' && depth > 0) depth--;
        else if ((ch == ',' && depth == 0) || ch == '\0') {
            if (i > start) {
                const char *part = text + start;
                size_t plen = i - start;
                size_t colon = plen;
                for (size_t k = plen; k > 0; k--) {
                    if (part[k - 1] == ':') { colon = k - 1; break; }
                }
                if (colon < plen) {
                    char *kstr = gdp_arena_strndup(a, part, colon);
                    char *vstr = gdp_arena_strndup(a, part + colon + 1u, plen - colon - 1u);
                    char *end = NULL;
                    errno = 0;
                    long long v = (vstr && vstr[0]) ? strtoll(vstr, &end, 10) : 0;
                    int64_t val = (vstr && end && *end == '\0' && errno == 0) ? (int64_t)v : INT64_MAX;
                    ts[n].key = kstr;
                    ts[n].coef = val;
                    n++;
                } else {
                    ts[n].key = gdp_arena_strndup(a, part, plen);
                    ts[n].coef = INT64_MAX;
                    n++;
                }
            }
            start = i + 1u;
        }
    }
    gdp_lin_t raw = {ts, n};
    return lin_clone_js_order(a, &raw, false);
}

typedef struct str_list {
    const char **items;
    size_t len;
    size_t cap;
} str_list_t;

static bool str_list_contains(const str_list_t *l, const char *s) {
    for (size_t i = 0; i < l->len; i++) {
        if (strcmp(l->items[i], s) == 0) return true;
    }
    return false;
}

static bool str_list_add_unique(gdp_arena_t *a, str_list_t *l, const char *s) {
    if (str_list_contains(l, s)) return true;
    if (l->len == l->cap) {
        size_t ncap = l->cap ? l->cap * 2u : 32u;
        const char **ni = (const char **)gdp_arena_alloc(a, ncap * sizeof(const char *), sizeof(void *));
        if (!ni) return false;
        if (l->len > 0) memcpy(ni, l->items, l->len * sizeof(const char *));
        l->items = ni;
        l->cap = ncap;
    }
    l->items[l->len++] = s;
    return true;
}

static bool kern_try_leaf_constraints(kern_ctx_t *ctx, const gdp_goal_t *goal, const kern_path_t *path,
                                      gdp_constraint_t **out_rows, size_t *out_n) {
    gdp_arena_t *a = ctx->arena;
    lin_vec_t rows = {NULL, 0, 0};

    /* 1. Path atoms in decision order */
    gdp_lin_t one = lin_k(a, 1);
    for (size_t i = 0; i < path->len; i++) {
        const path_entry_t *pe = &path->entries[i];
        if (pe->holds) {
            if (!lin_vec_push(a, &rows, pe->lin)) return false;
        } else {
            gdp_lin_t neg, flipped;
            if (!lin_scale_checked(a, &pe->lin, -1, &neg)) return false;
            if (!lin_add_checked(a, &one, &neg, &flipped)) return false;
            if (!lin_vec_push(a, &rows, flipped)) return false;
        }
    }

    /* 2. Hypotheses' facts in order */
    for (size_t i = 0; i < goal->n_hyps; i++) {
        if (!kern_try_facts(ctx, goal->hyps[i], path, true, &rows)) return false;
    }

    /* Collect unique names in first-read order (JS key order per row) */
    str_list_t names = {NULL, 0, 0};
    for (size_t ri = 0; ri < rows.len; ri++) {
        const gdp_lin_t *l = &rows.items[ri];
        for (size_t k = 0; k < l->len; k++) {
            if (strcmp(l->terms[k].key, "1") != 0) {
                if (!str_list_add_unique(a, &names, l->terms[k].key)) return false;
            }
        }
    }

    /* 3. Equal map cells among names read so far */
    typedef struct cell_info {
        const char *full;
        char *map;
        gdp_lin_t key;
    } cell_info_t;
    cell_info_t *cells = NULL;
    size_t n_cells = 0;
    if (names.len > 0) {
        cells = (cell_info_t *)gdp_arena_alloc(a, names.len * sizeof(cell_info_t), sizeof(void *));
        if (!cells) return false;
        for (size_t i = 0; i < names.len; i++) {
            if (!is_cell_name(names.items[i])) continue;
            const char *open = strchr(names.items[i], '[');
            size_t slen = strlen(names.items[i]);
            if (!open || slen < 2 || names.items[i][slen - 1] != ']') continue;
            size_t mlen = (size_t)(open - names.items[i]);
            cells[n_cells].full = names.items[i];
            cells[n_cells].map = gdp_arena_strndup(a, names.items[i], mlen);
            char *inner = gdp_arena_strndup(a, open + 1, slen - mlen - 2u);
            cells[n_cells].key = parse_cell_key_lin(a, inner ? inner : "");
            n_cells++;
        }
        for (size_t i = 0; i < n_cells; i++) {
            for (size_t j = i + 1u; j < n_cells; j++) {
                if (strcmp(cells[i].map, cells[j].map) != 0) continue;
                gdp_lin_t d, nd;
                if (!lin_sub_checked(a, &cells[i].key, &cells[j].key, &d)) continue;
                if (!lin_scale_checked(a, &d, -1, &nd)) continue;
                if (kern_decide(a, &d, path) == 1 && kern_decide(a, &nd, path) == 1) {
                    gdp_lin_t vp = lin_v(a, cells[i].full);
                    gdp_lin_t vq = lin_v(a, cells[j].full);
                    gdp_lin_t pq, qp;
                    if (lin_sub_checked(a, &vp, &vq, &pq)) lin_vec_push(a, &rows, pq);
                    if (lin_sub_checked(a, &vq, &vp, &qp)) lin_vec_push(a, &rows, qp);
                }
            }
        }
    }

    /* 4. LIFO term columns */
    str_list_t seen = {NULL, 0, 0};
    const char **todo = NULL;
    size_t n_todo = 0, cap_todo = 0;
    size_t col_open_len = strlen(GDP_COL_OPEN);
    for (size_t i = 0; i < names.len; i++) {
        if (strncmp(names.items[i], GDP_COL_OPEN, col_open_len) == 0) {
            if (n_todo == cap_todo) {
                size_t ncap = cap_todo ? cap_todo * 2u : 16u;
                const char **nt = (const char **)gdp_arena_alloc(a, ncap * sizeof(const char *), sizeof(void *));
                if (!nt) return false;
                if (n_todo > 0) memcpy(nt, todo, n_todo * sizeof(const char *));
                todo = nt;
                cap_todo = ncap;
            }
            todo[n_todo++] = names.items[i];
        }
    }
    while (n_todo > 0) {
        const char *cname = todo[--n_todo];
        if (str_list_contains(&seen, cname)) continue;
        if (!str_list_add_unique(a, &seen, cname)) return false;
        lin_vec_t trows = {NULL, 0, 0};
        if (!kern_try_term_rows(ctx, cname, path, &trows)) return false;
        for (size_t ti = 0; ti < trows.len; ti++) {
            const gdp_lin_t *tl = &trows.items[ti];
            for (size_t k = 0; k < tl->len; k++) {
                if (strcmp(tl->terms[k].key, "1") != 0) {
                    if (!str_list_add_unique(a, &names, tl->terms[k].key)) return false;
                    if (strncmp(tl->terms[k].key, GDP_COL_OPEN, col_open_len) == 0 &&
                        !str_list_contains(&seen, tl->terms[k].key)) {
                        if (n_todo == cap_todo) {
                            size_t ncap = cap_todo ? cap_todo * 2u : 16u;
                            const char **nt = (const char **)gdp_arena_alloc(a, ncap * sizeof(const char *), sizeof(void *));
                            if (!nt) return false;
                            if (n_todo > 0) memcpy(nt, todo, n_todo * sizeof(const char *));
                            todo = nt;
                            cap_todo = ncap;
                        }
                        todo[n_todo++] = tl->terms[k].key;
                    }
                }
            }
            if (!lin_vec_push(a, &rows, *tl)) return false;
        }
    }

    /* 5. Naturality -name for every name in first-read order */
    for (size_t i = 0; i < names.len; i++) {
        gdp_lin_term_t *t = (gdp_lin_term_t *)gdp_arena_alloc(a, sizeof(gdp_lin_term_t), sizeof(void *));
        if (!t) return false;
        t[0].key = names.items[i];
        t[0].coef = -1;
        gdp_lin_t nat = {t, 1};
        if (!lin_vec_push(a, &rows, nat)) return false;
    }

    gdp_constraint_t *cs = (gdp_constraint_t *)gdp_arena_calloc(a, rows.len, sizeof(gdp_constraint_t));
    if (!cs) return false;
    for (size_t i = 0; i < rows.len; i++) {
        cs[i].lin = rows.items[i];
        cs[i].strict = false;
    }
    *out_rows = cs;
    *out_n = rows.len;
    return !a->oom;
}

static bool kern_with_products(gdp_arena_t *a,
                               const gdp_constraint_t *base, size_t n_base,
                               const gdp_prod_pair_t *pairs, size_t n_pairs,
                               const gdp_lin_t *squares, size_t n_squares,
                               gdp_constraint_t **out_rows, size_t *out_n) {
    size_t total = n_base + n_squares + n_pairs;
    gdp_constraint_t *out = (gdp_constraint_t *)gdp_arena_calloc(a, total ? total : 1u, sizeof(gdp_constraint_t));
    if (!out) return false;
    if (n_base > 0) memcpy(out, base, n_base * sizeof(gdp_constraint_t));
    size_t cur = n_base;
    for (size_t i = 0; i < n_squares; i++) {
        gdp_lin_t tt, neg;
        if (lin_times(a, &squares[i], &squares[i], &tt) && lin_scale_checked(a, &tt, -1, &neg)) {
            out[cur].lin = neg;
        } else {
            out[cur].lin = lin_zero();
        }
        out[cur].strict = false;
        cur++;
    }
    for (size_t i = 0; i < n_pairs; i++) {
        size_t pa = pairs[i].a;
        size_t pb = pairs[i].b;
        gdp_lin_t pq, neg;
        if (pa < cur && pb < cur &&
            lin_times(a, &out[pa].lin, &out[pb].lin, &pq) &&
            lin_scale_checked(a, &pq, -1, &neg)) {
            out[cur].lin = neg;
        } else {
            out[cur].lin = lin_zero();
        }
        out[cur].strict = false;
        cur++;
    }
    *out_rows = out;
    *out_n = total;
    return !a->oom;
}

static bool check_tree_at_ctx(kern_ctx_t *ctx, const gdp_goal_t *goal, const gdp_tree_t *tree,
                              kern_path_t *path) {
    if (!tree || ctx->error) return false;
    if (!tree->is_split) {
        gdp_constraint_t *base = NULL;
        size_t n_base = 0;
        if (!kern_try_leaf_constraints(ctx, goal, path, &base, &n_base)) return false;
        gdp_constraint_t *all = NULL;
        size_t n_all = 0;
        if (!kern_with_products(ctx->arena, base, n_base,
                                tree->products, tree->n_products,
                                tree->squares, tree->n_squares,
                                &all, &n_all)) {
            return false;
        }
        return gdp_check_refutation(all, n_all, tree->leaf, tree->n_leaf, true);
    }
    bool all_const = true;
    for (size_t i = 0; i < tree->split.len; i++) {
        if (strcmp(tree->split.terms[i].key, "1") != 0) all_const = false;
    }
    if (all_const) return false;
    char *id = lin_canon(ctx->arena, &tree->split);
    if (!id || path_find(path, id) != NULL) return false;

    size_t saved = path->len;
    if (!path_push(ctx->arena, path, id, tree->split, true)) return false;
    bool ok_yes = check_tree_at_ctx(ctx, goal, tree->yes, path);
    path->len = saved;
    if (!ok_yes) return false;

    if (!path_push(ctx->arena, path, id, tree->split, false)) return false;
    bool ok_no = check_tree_at_ctx(ctx, goal, tree->no, path);
    path->len = saved;
    return ok_no;
}

static bool check_goal_with_ctx(kern_ctx_t *ctx, const gdp_goal_t *goal, const gdp_tree_t *tree) {
    if (!goal || !tree) return false;
    kern_path_t path = {NULL, 0, 0};
    return check_tree_at_ctx(ctx, goal, tree, &path);
}

bool gdp_check_goal(const gdp_goal_t *goal, const gdp_tree_t *tree) {
    if (!goal || !tree) return false;
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    kern_ctx_t ctx;
    ctx_init(&ctx, &arena);
    bool ok = check_goal_with_ctx(&ctx, goal, tree);
    gdp_arena_destroy(&arena);
    return ok;
}

/* --- DagCert v1.2 (hash-set clauses for fast pebbling-18 verification) --- */

typedef struct clause_set {
    dag_lit_key_t *slots;
    uint8_t *used;
    size_t cap;
    size_t count;
} clause_set_t;

static uint64_t dag_key_hash(const dag_lit_key_t *k) {
    uint64_t h = fnv1a_str(k->atom, strlen(k->atom));
    return h ^ (k->holds ? 0x9E3779B97F4A7C15ULL : 0ULL);
}

static bool dag_key_eq(const dag_lit_key_t *a, const dag_lit_key_t *b) {
    return a->holds == b->holds && strcmp(a->atom, b->atom) == 0;
}

static bool cset_init(gdp_arena_t *a, clause_set_t *s, size_t expected) {
    size_t cap = 8u;
    while (cap < expected * 2u + 4u) cap *= 2u;
    s->slots = (dag_lit_key_t *)gdp_arena_alloc(a, cap * sizeof(dag_lit_key_t), sizeof(void *));
    s->used = (uint8_t *)gdp_arena_calloc(a, cap, 1u);
    s->cap = cap;
    s->count = 0;
    return s->slots != NULL && s->used != NULL;
}

static bool cset_insert(gdp_arena_t *a, clause_set_t *s, dag_lit_key_t k) {
    if ((s->count + 1u) * 2u > s->cap) {
        size_t ncap = s->cap ? s->cap * 2u : 8u;
        dag_lit_key_t *ns = (dag_lit_key_t *)gdp_arena_alloc(a, ncap * sizeof(dag_lit_key_t), sizeof(void *));
        uint8_t *nu = (uint8_t *)gdp_arena_calloc(a, ncap, 1u);
        if (!ns || !nu) return false;
        for (size_t i = 0; i < s->cap; i++) {
            if (!s->used[i]) continue;
            size_t idx = (size_t)(dag_key_hash(&s->slots[i]) & (ncap - 1u));
            while (nu[idx]) idx = (idx + 1u) & (ncap - 1u);
            ns[idx] = s->slots[i];
            nu[idx] = 1;
        }
        s->slots = ns;
        s->used = nu;
        s->cap = ncap;
    }
    size_t idx = (size_t)(dag_key_hash(&k) & (s->cap - 1u));
    while (s->used[idx]) {
        if (dag_key_eq(&s->slots[idx], &k)) return true;
        idx = (idx + 1u) & (s->cap - 1u);
    }
    s->slots[idx] = k;
    s->used[idx] = 1;
    s->count++;
    return true;
}

static bool cset_contains(const clause_set_t *s, const dag_lit_key_t *k) {
    if (s->count == 0 || s->cap == 0) return false;
    size_t idx = (size_t)(dag_key_hash(k) & (s->cap - 1u));
    while (s->used[idx]) {
        if (dag_key_eq(&s->slots[idx], k)) return true;
        idx = (idx + 1u) & (s->cap - 1u);
    }
    return false;
}

static bool check_dag_goal_with_ctx(kern_ctx_t *ctx, const gdp_goal_t *goal, const gdp_dag_cert_t *cert) {
    if (!goal || !cert || cert->n_nodes == 0 || !cert->nodes) return false;
    gdp_arena_t *a = ctx->arena;
    clause_set_t *derived = (clause_set_t *)gdp_arena_calloc(a, cert->n_nodes, sizeof(clause_set_t));
    if (!derived) return false;

    for (size_t i = 0; i < cert->n_nodes; i++) {
        const gdp_dag_node_t *nd = &cert->nodes[i];
        if (nd->kind == GDP_DAG_LEAF) {
            if (!cset_init(a, &derived[i], nd->n_lits)) return false;
            kern_path_t leaf_path = {NULL, 0, 0};
            size_t dup = 0;
            for (size_t li = 0; li < nd->n_lits; li++) {
                const gdp_dag_lit_t *lit = &nd->lits[li];
                if (!is_valid_lit_lin(&lit->lin)) return false;
                dag_lit_key_t key;
                if (!make_dag_lit_key(a, &lit->lin, lit->holds, &key)) return false;
                if (!cset_insert(a, &derived[i], key)) return false;

                gdp_lin_t norm = lin_clone_js_order(a, &lit->lin, true);
                char *cid = lin_canon(a, &norm);
                if (!cid) return false;
                const char *pkey = cid;
                if (path_find(&leaf_path, cid) != NULL) {
                    char dbuf[32];
                    snprintf(dbuf, sizeof(dbuf), "@%zu", dup++);
                    pkey = gdp_arena_strdup(a, dbuf);
                    if (!pkey) return false;
                }
                if (!path_push(a, &leaf_path, pkey, norm, lit->holds)) return false;
            }
            gdp_lin_t *norm_sqs = NULL;
            if (nd->n_squares > 0) {
                norm_sqs = (gdp_lin_t *)gdp_arena_alloc(a, nd->n_squares * sizeof(gdp_lin_t), sizeof(void *));
                if (!norm_sqs) return false;
                for (size_t si = 0; si < nd->n_squares; si++) {
                    if (!lin_is_exact(&nd->squares[si])) return false;
                    norm_sqs[si] = lin_clone_js_order(a, &nd->squares[si], true);
                }
            }
            gdp_constraint_t *base_rows = NULL;
            size_t n_base = 0;
            if (!kern_try_leaf_constraints(ctx, goal, &leaf_path, &base_rows, &n_base)) return false;

            size_t prefix_len = n_base + nd->n_squares;
            for (size_t pi = 0; pi < nd->n_products; pi++) {
                size_t limit = prefix_len + pi;
                if (nd->products[pi].a >= limit || nd->products[pi].b >= limit) return false;
            }
            gdp_constraint_t *all_rows = NULL;
            size_t n_all = 0;
            if (!kern_with_products(a, base_rows, n_base,
                                    nd->products, nd->n_products,
                                    norm_sqs, nd->n_squares,
                                    &all_rows, &n_all)) {
                return false;
            }
            if (!gdp_check_refutation(all_rows, n_all, nd->leaf, nd->n_leaf, true)) return false;
        } else if (nd->kind == GDP_DAG_RES) {
            if (nd->yes >= i || nd->no >= i || !is_valid_lit_lin(&nd->pivot)) return false;
            dag_lit_key_t yk, nk;
            if (!make_dag_lit_key(a, &nd->pivot, true, &yk)) return false;
            if (!make_dag_lit_key(a, &nd->pivot, false, &nk)) return false;
            const clause_set_t *cy = &derived[nd->yes];
            const clause_set_t *cn = &derived[nd->no];
            if (!cset_contains(cy, &yk) || !cset_contains(cn, &nk)) return false;
            if (!cset_init(a, &derived[i], cy->count + cn->count)) return false;
            for (size_t s = 0; s < cy->cap; s++) {
                if (cy->used[s] && !dag_key_eq(&cy->slots[s], &yk)) {
                    if (!cset_insert(a, &derived[i], cy->slots[s])) return false;
                }
            }
            for (size_t s = 0; s < cn->cap; s++) {
                if (cn->used[s] && !dag_key_eq(&cn->slots[s], &nk)) {
                    if (!cset_insert(a, &derived[i], cn->slots[s])) return false;
                }
            }
        } else {
            return false;
        }
        if (a->oom || ctx->error) return false;
    }

    return derived[cert->n_nodes - 1u].count == 0;
}

bool gdp_check_dag_goal(const gdp_goal_t *goal, const gdp_dag_cert_t *cert) {
    if (!goal || !cert) return false;
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    kern_ctx_t ctx;
    ctx_init(&ctx, &arena);
    bool ok = check_dag_goal_with_ctx(&ctx, goal, cert);
    gdp_arena_destroy(&arena);
    return ok;
}

/* =========================================================================
 * 9. Rational QGoal Kernel Checker (1:1 mirror of qkernel.rs)
 * ========================================================================= */

typedef struct qrow_term {
    const char *key;
    gdp_bigint_t coef;
} qrow_term_t;

typedef struct qrow {
    qrow_term_t *cs;
    size_t len;
    gdp_bigint_t c;
} qrow_t;

typedef struct qlf {
    qrow_t row;
    gdp_bigint_t den;
} qlf_t;

static bool rat_norm(gdp_arena_t *a, const gdp_rat_t *in, gdp_rat_t *out) {
    if (!gdp_bi_is_pos(&in->den)) return false;
    gdp_bigint_t g = bi_gcd(a, &in->num, &in->den);
    if (gdp_bi_is_zero(&g)) g = gdp_bi_from_i64(a, 1);
    out->num = bi_div_exact(a, &in->num, &g);
    out->den = bi_div_exact(a, &in->den, &g);
    return !a->oom;
}

static qrow_t qrow_scale(gdp_arena_t *a, const gdp_bigint_t *m, const qrow_t *r) {
    qrow_t out = {NULL, 0, gdp_bi_mul(a, m, &r->c)};
    if (gdp_bi_is_zero(m) || r->len == 0) return out;
    qrow_term_t *cs = (qrow_term_t *)gdp_arena_alloc(a, r->len * sizeof(qrow_term_t), sizeof(void *));
    if (!cs) return out;
    size_t n = 0;
    for (size_t i = 0; i < r->len; i++) {
        gdp_bigint_t v = gdp_bi_mul(a, m, &r->cs[i].coef);
        if (!gdp_bi_is_zero(&v)) {
            cs[n].key = r->cs[i].key;
            cs[n].coef = v;
            n++;
        }
    }
    out.cs = n ? cs : NULL;
    out.len = n;
    return out;
}

static qrow_t qrow_add(gdp_arena_t *a, const qrow_t *x, const qrow_t *y) {
    size_t cap = x->len + y->len;
    qrow_term_t *cs = cap ? (qrow_term_t *)gdp_arena_alloc(a, cap * sizeof(qrow_term_t), sizeof(void *)) : NULL;
    size_t n = 0;
    for (size_t i = 0; i < x->len; i++) cs[n++] = x->cs[i];
    for (size_t i = 0; i < y->len; i++) {
        bool found = false;
        for (size_t j = 0; j < n; j++) {
            if (strcmp(cs[j].key, y->cs[i].key) == 0) {
                cs[j].coef = gdp_bi_add(a, &cs[j].coef, &y->cs[i].coef);
                found = true;
                break;
            }
        }
        if (!found) cs[n++] = y->cs[i];
    }
    /* Remove zeros */
    size_t w = 0;
    for (size_t i = 0; i < n; i++) {
        if (!gdp_bi_is_zero(&cs[i].coef)) cs[w++] = cs[i];
    }
    qrow_t out = {w ? cs : NULL, w, gdp_bi_add(a, &x->c, &y->c)};
    return out;
}

static qrow_t q_dif(gdp_arena_t *a, const qlf_t *x, const qlf_t *y) {
    qrow_t lhs = qrow_scale(a, &y->den, &x->row);
    gdp_bigint_t neg_xd = gdp_bi_neg(a, &x->den);
    qrow_t rhs = qrow_scale(a, &neg_xd, &y->row);
    return qrow_add(a, &lhs, &rhs);
}

static bool q_lin(gdp_arena_t *a, const qrow_t *r, gdp_lin_t *out) {
    size_t cap = r->len + 1u;
    gdp_lin_term_t *ts = (gdp_lin_term_t *)gdp_arena_alloc(a, cap * sizeof(gdp_lin_term_t), sizeof(void *));
    if (!ts) return false;
    size_t n = 0;
    if (!gdp_bi_is_zero(&r->c)) {
        int64_t cv = 0;
        if (!gdp_bi_to_i64(&r->c, &cv) || !gdp_is_safe_int(cv)) return false;
        ts[n].key = "1";
        ts[n].coef = cv;
        n++;
    }
    for (size_t i = 0; i < r->len; i++) {
        int64_t v = 0;
        if (!gdp_bi_to_i64(&r->cs[i].coef, &v) || !gdp_is_safe_int(v)) return false;
        ts[n].key = r->cs[i].key;
        ts[n].coef = v;
        n++;
    }
    out->terms = n ? ts : NULL;
    out->len = n;
    return true;
}

static bool q_lin_to_row(gdp_arena_t *a, const gdp_lin_t *l, qrow_t *out) {
    if (!lin_is_exact(l)) return false;
    qrow_term_t *cs = l->len ? (qrow_term_t *)gdp_arena_alloc(a, l->len * sizeof(qrow_term_t), sizeof(void *)) : NULL;
    size_t n = 0;
    gdp_bigint_t c = gdp_bi_zero();
    for (size_t i = 0; i < l->len; i++) {
        if (strcmp(l->terms[i].key, "1") == 0) {
            c = gdp_bi_from_i64(a, l->terms[i].coef);
        } else if (l->terms[i].coef != 0) {
            cs[n].key = l->terms[i].key;
            cs[n].coef = gdp_bi_from_i64(a, l->terms[i].coef);
            n++;
        }
    }
    out->cs = n ? cs : NULL;
    out->len = n;
    out->c = c;
    return !a->oom;
}

static int q_dec(gdp_arena_t *a, const kern_path_t *path, const qrow_t *r) {
    if (r->len == 0) return !gdp_bi_is_pos(&r->c) ? 1 : 0;
    gdp_lin_t l;
    if (!q_lin(a, r, &l)) return -1;
    char *key = lin_canon(a, &l);
    if (!key) return -1;
    const path_entry_t *e = path_find(path, key);
    return e ? (e->holds ? 1 : 0) : -1;
}

static int q_try_truth(gdp_arena_t *a, const gdp_qc_t *c, const kern_path_t *path, bool *err);

static bool q_try_linear(gdp_arena_t *a, const gdp_qe_t *e, const kern_path_t *path, qlf_t *out, bool *err) {
    if (!e || *err) return false;
    switch (e->op) {
        case GDP_QE_VAR: {
            if (is_bad_var_name(e->name)) return false;
            qrow_term_t *t = (qrow_term_t *)gdp_arena_alloc(a, sizeof(qrow_term_t), sizeof(void *));
            if (!t) { *err = true; return false; }
            t[0].key = e->name;
            t[0].coef = gdp_bi_from_i64(a, 1);
            out->row.cs = t;
            out->row.len = 1;
            out->row.c = gdp_bi_zero();
            out->den = gdp_bi_from_i64(a, 1);
            return !a->oom;
        }
        case GDP_QE_CONST: {
            gdp_rat_t q;
            if (!rat_norm(a, &e->q, &q)) { *err = true; return false; }
            out->row.cs = NULL;
            out->row.len = 0;
            out->row.c = q.num;
            out->den = q.den;
            return !a->oom;
        }
        case GDP_QE_ADD:
        case GDP_QE_SUB: {
            qlf_t la, lb;
            if (!q_try_linear(a, e->a, path, &la, err)) return false;
            if (!q_try_linear(a, e->b, path, &lb, err)) return false;
            if (e->op == GDP_QE_ADD) {
                qrow_t lhs = qrow_scale(a, &lb.den, &la.row);
                qrow_t rhs = qrow_scale(a, &la.den, &lb.row);
                out->row = qrow_add(a, &lhs, &rhs);
            } else {
                out->row = q_dif(a, &la, &lb);
            }
            out->den = gdp_bi_mul(a, &la.den, &lb.den);
            return !a->oom;
        }
        case GDP_QE_MUL: {
            gdp_rat_t k;
            if (!rat_norm(a, &e->q, &k)) { *err = true; return false; }
            qlf_t la;
            if (!q_try_linear(a, e->a, path, &la, err)) return false;
            out->row = qrow_scale(a, &k.num, &la.row);
            out->den = gdp_bi_mul(a, &k.den, &la.den);
            return !a->oom;
        }
        case GDP_QE_MIN:
        case GDP_QE_MAX: {
            qlf_t la, lb;
            if (!q_try_linear(a, e->a, path, &la, err)) return false;
            if (!q_try_linear(a, e->b, path, &lb, err)) return false;
            qrow_t d = q_dif(a, &la, &lb);
            int dec = q_dec(a, path, &d);
            if (dec == -1) return false;
            *out = ((dec == 1) == (e->op == GDP_QE_MIN)) ? la : lb;
            return true;
        }
        case GDP_QE_IF: {
            int t = q_try_truth(a, e->cond, path, err);
            if (*err || t == -1) return false;
            return q_try_linear(a, t == 1 ? e->a : e->b, path, out, err);
        }
    }
    return false;
}

static int q_try_truth(gdp_arena_t *a, const gdp_qc_t *c, const kern_path_t *path, bool *err) {
    if (!c || *err) return -1;
    switch (c->op) {
        case GDP_QC_LE:
        case GDP_QC_LT:
        case GDP_QC_EQ: {
            qlf_t la, lb;
            if (!q_try_linear(a, c->a, path, &la, err)) return -1;
            if (!q_try_linear(a, c->b, path, &lb, err)) return -1;
            if (c->op == GDP_QC_LE) {
                qrow_t d = q_dif(a, &la, &lb);
                return q_dec(a, path, &d);
            }
            if (c->op == GDP_QC_LT) {
                qrow_t d = q_dif(a, &lb, &la);
                int r = q_dec(a, path, &d);
                return r == -1 ? -1 : (1 - r);
            }
            qrow_t d1 = q_dif(a, &la, &lb);
            qrow_t d2 = q_dif(a, &lb, &la);
            int r1 = q_dec(a, path, &d1);
            int r2 = q_dec(a, path, &d2);
            if (r1 == 0 || r2 == 0) return 0;
            if (r1 == 1 && r2 == 1) return 1;
            return -1;
        }
        case GDP_QC_AND:
        case GDP_QC_OR: {
            int dom = (c->op == GDP_QC_OR) ? 1 : 0;
            int ta = q_try_truth(a, c->ca, path, err);
            int tb = q_try_truth(a, c->cb, path, err);
            if (*err) return -1;
            if (ta == dom || tb == dom) return dom;
            if (ta == 1 - dom && tb == 1 - dom) return 1 - dom;
            return -1;
        }
        case GDP_QC_NOT: {
            int t = q_try_truth(a, c->ca, path, err);
            return t == -1 ? -1 : (1 - t);
        }
    }
    return -1;
}

typedef struct qfact_vec {
    qrow_t *rows;
    bool *strict;
    size_t len;
    size_t cap;
} qfact_vec_t;

static bool qfact_push(gdp_arena_t *a, qfact_vec_t *v, qrow_t r, bool st) {
    if (v->len == v->cap) {
        size_t ncap = v->cap ? v->cap * 2u : 16u;
        qrow_t *nr = (qrow_t *)gdp_arena_alloc(a, ncap * sizeof(qrow_t), sizeof(void *));
        bool *ns = (bool *)gdp_arena_alloc(a, ncap * sizeof(bool), 1u);
        if (!nr || !ns) return false;
        if (v->len > 0) {
            memcpy(nr, v->rows, v->len * sizeof(qrow_t));
            memcpy(ns, v->strict, v->len * sizeof(bool));
        }
        v->rows = nr;
        v->strict = ns;
        v->cap = ncap;
    }
    v->rows[v->len] = r;
    v->strict[v->len] = st;
    v->len++;
    return true;
}

static bool q_try_facts(gdp_arena_t *a, const gdp_qc_t *c, const kern_path_t *path,
                        bool pos, qfact_vec_t *out, bool *err) {
    if (!c || *err) return false;
    switch (c->op) {
        case GDP_QC_NOT:
            return q_try_facts(a, c->ca, path, !pos, out, err);
        case GDP_QC_AND:
        case GDP_QC_OR:
            if ((c->op == GDP_QC_AND) == pos) {
                return q_try_facts(a, c->ca, path, pos, out, err) &&
                       q_try_facts(a, c->cb, path, pos, out, err);
            }
            if (q_try_truth(a, c->ca, path, err) == (pos ? 0 : 1)) {
                return q_try_facts(a, c->cb, path, pos, out, err);
            }
            if (*err) return false;
            if (q_try_truth(a, c->cb, path, err) == (pos ? 0 : 1)) {
                return q_try_facts(a, c->ca, path, pos, out, err);
            }
            return !*err;
        case GDP_QC_LE:
        case GDP_QC_LT:
        case GDP_QC_EQ: {
            qlf_t la, lb;
            if (!q_try_linear(a, c->a, path, &la, err)) return !*err;
            if (!q_try_linear(a, c->b, path, &lb, err)) return !*err;
            if (c->op == GDP_QC_LE) {
                return pos ? qfact_push(a, out, q_dif(a, &la, &lb), false)
                           : qfact_push(a, out, q_dif(a, &lb, &la), true);
            }
            if (c->op == GDP_QC_LT) {
                return pos ? qfact_push(a, out, q_dif(a, &la, &lb), true)
                           : qfact_push(a, out, q_dif(a, &lb, &la), false);
            }
            if (pos) {
                return qfact_push(a, out, q_dif(a, &la, &lb), false) &&
                       qfact_push(a, out, q_dif(a, &lb, &la), false);
            }
            qrow_t dab = q_dif(a, &la, &lb);
            if (q_dec(a, path, &dab) == 1) return qfact_push(a, out, dab, true);
            qrow_t dba = q_dif(a, &lb, &la);
            if (q_dec(a, path, &dba) == 1) return qfact_push(a, out, dba, true);
            return true;
        }
    }
    return false;
}

static bool check_q_tree_at(gdp_arena_t *a, const gdp_qgoal_t *goal, const gdp_tree_t *tree,
                            kern_path_t *path) {
    if (!tree) return false;
    if (!tree->is_split) {
        if (tree->n_products > 0 || tree->n_squares > 0) return false;
        qfact_vec_t facts = {NULL, NULL, 0, 0};
        gdp_bigint_t neg_one = gdp_bi_from_i64(a, -1);
        for (size_t i = 0; i < path->len; i++) {
            qrow_t r;
            if (!q_lin_to_row(a, &path->entries[i].lin, &r)) return false;
            if (path->entries[i].holds) {
                if (!qfact_push(a, &facts, r, false)) return false;
            } else {
                if (!qfact_push(a, &facts, qrow_scale(a, &neg_one, &r), true)) return false;
            }
        }
        bool err = false;
        for (size_t i = 0; i < goal->n_hyps; i++) {
            if (!q_try_facts(a, goal->hyps[i], path, true, &facts, &err) || err) return false;
        }
        gdp_constraint_t *cs = (gdp_constraint_t *)gdp_arena_calloc(a, facts.len ? facts.len : 1u, sizeof(gdp_constraint_t));
        if (!cs) return false;
        size_t n_cs = 0;
        for (size_t i = 0; i < facts.len; i++) {
            gdp_lin_t l;
            if (q_lin(a, &facts.rows[i], &l)) {
                cs[n_cs].lin = l;
                cs[n_cs].strict = facts.strict[i];
                n_cs++;
            }
        }
        return gdp_check_refutation(cs, n_cs, tree->leaf, tree->n_leaf, false);
    }
    qrow_t row;
    if (!q_lin_to_row(a, &tree->split, &row)) return false;
    gdp_lin_t lin;
    if (!q_lin(a, &row, &lin)) return false;
    if (q_dec(a, path, &row) != -1) return false;
    char *key = lin_canon(a, &lin);
    if (!key) return false;
    size_t saved = path->len;
    if (!path_push(a, path, key, lin, true)) return false;
    bool ok_y = check_q_tree_at(a, goal, tree->yes, path);
    path->len = saved;
    if (!ok_y) return false;
    if (!path_push(a, path, key, lin, false)) return false;
    bool ok_n = check_q_tree_at(a, goal, tree->no, path);
    path->len = saved;
    return ok_n;
}

bool gdp_check_q_goal(const gdp_qgoal_t *goal, const gdp_tree_t *tree) {
    if (!goal || !tree) return false;
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    kern_path_t path = {NULL, 0, 0};
    bool ok = check_q_tree_at(&arena, goal, tree, &path);
    gdp_arena_destroy(&arena);
    return ok;
}

/* =========================================================================
 * 10. SosLeaf Degree-2 Quadratic SOS & S-Procedure Checker (sos_leaf.rs twin)
 * ========================================================================= */

typedef struct quad_term_mut {
    size_t i;
    size_t j;
    gdp_bigint_t coef;
} quad_term_mut_t;

typedef struct lin_term_mut {
    size_t var_idx;
    gdp_bigint_t coef;
} lin_term_mut_t;

typedef struct quad_poly_mut {
    quad_term_mut_t *quad;
    size_t n_quad;
    lin_term_mut_t *lin;
    size_t n_lin;
    gdp_bigint_t constant;
} quad_poly_mut_t;

static int cmp_quad_term(const void *pa, const void *pb) {
    const quad_term_mut_t *a = (const quad_term_mut_t *)pa;
    const quad_term_mut_t *b = (const quad_term_mut_t *)pb;
    if (a->i != b->i) return a->i < b->i ? -1 : 1;
    if (a->j != b->j) return a->j < b->j ? -1 : 1;
    return 0;
}

static int cmp_lin_term(const void *pa, const void *pb) {
    const lin_term_mut_t *a = (const lin_term_mut_t *)pa;
    const lin_term_mut_t *b = (const lin_term_mut_t *)pb;
    if (a->var_idx != b->var_idx) return a->var_idx < b->var_idx ? -1 : 1;
    return 0;
}

static quad_poly_mut_t sos_canon_poly(gdp_arena_t *a, const quad_poly_mut_t *p) {
    quad_poly_mut_t out = {NULL, 0, NULL, 0, p->constant};

    if (p->n_quad > 0) {
        quad_term_mut_t *qs = (quad_term_mut_t *)gdp_arena_alloc(a, p->n_quad * sizeof(quad_term_mut_t), sizeof(void *));
        if (!qs) return out;
        size_t n = 0;
        for (size_t k = 0; k < p->n_quad; k++) {
            if (gdp_bi_is_zero(&p->quad[k].coef)) continue;
            size_t u = p->quad[k].i, v = p->quad[k].j;
            if (u > v) { size_t tmp = u; u = v; v = tmp; }
            qs[n].i = u;
            qs[n].j = v;
            qs[n].coef = p->quad[k].coef;
            n++;
        }
        if (n > 1) qsort(qs, n, sizeof(quad_term_mut_t), cmp_quad_term);
        size_t w = 0;
        for (size_t k = 0; k < n; ) {
            gdp_bigint_t sum = qs[k].coef;
            size_t j = k + 1u;
            while (j < n && qs[j].i == qs[k].i && qs[j].j == qs[k].j) {
                sum = gdp_bi_add(a, &sum, &qs[j].coef);
                j++;
            }
            if (!gdp_bi_is_zero(&sum)) {
                qs[w].i = qs[k].i;
                qs[w].j = qs[k].j;
                qs[w].coef = sum;
                w++;
            }
            k = j;
        }
        out.quad = w ? qs : NULL;
        out.n_quad = w;
    }

    if (p->n_lin > 0) {
        lin_term_mut_t *ls = (lin_term_mut_t *)gdp_arena_alloc(a, p->n_lin * sizeof(lin_term_mut_t), sizeof(void *));
        if (!ls) return out;
        size_t n = 0;
        for (size_t k = 0; k < p->n_lin; k++) {
            if (gdp_bi_is_zero(&p->lin[k].coef)) continue;
            ls[n++] = p->lin[k];
        }
        if (n > 1) qsort(ls, n, sizeof(lin_term_mut_t), cmp_lin_term);
        size_t w = 0;
        for (size_t k = 0; k < n; ) {
            gdp_bigint_t sum = ls[k].coef;
            size_t j = k + 1u;
            while (j < n && ls[j].var_idx == ls[k].var_idx) {
                sum = gdp_bi_add(a, &sum, &ls[j].coef);
                j++;
            }
            if (!gdp_bi_is_zero(&sum)) {
                ls[w].var_idx = ls[k].var_idx;
                ls[w].coef = sum;
                w++;
            }
            k = j;
        }
        out.lin = w ? ls : NULL;
        out.n_lin = w;
    }
    return out;
}

static bool sos_poly_eq(const quad_poly_mut_t *x, const quad_poly_mut_t *y) {
    if (x->n_quad != y->n_quad || x->n_lin != y->n_lin) return false;
    if (gdp_bi_cmp(&x->constant, &y->constant) != 0) return false;
    for (size_t i = 0; i < x->n_quad; i++) {
        if (x->quad[i].i != y->quad[i].i || x->quad[i].j != y->quad[i].j ||
            gdp_bi_cmp(&x->quad[i].coef, &y->quad[i].coef) != 0) {
            return false;
        }
    }
    for (size_t i = 0; i < x->n_lin; i++) {
        if (x->lin[i].var_idx != y->lin[i].var_idx ||
            gdp_bi_cmp(&x->lin[i].coef, &y->lin[i].coef) != 0) {
            return false;
        }
    }
    return true;
}

static quad_poly_mut_t sos_from_public(gdp_arena_t *a, const gdp_quad_poly_t *p) {
    quad_poly_mut_t out = {NULL, 0, NULL, 0, p->constant};
    if (p->n_quad > 0) {
        out.quad = (quad_term_mut_t *)gdp_arena_alloc(a, p->n_quad * sizeof(quad_term_mut_t), sizeof(void *));
        if (out.quad) {
            for (size_t i = 0; i < p->n_quad; i++) {
                out.quad[i].i = p->quad[i].i;
                out.quad[i].j = p->quad[i].j;
                out.quad[i].coef = p->quad[i].coef;
            }
            out.n_quad = p->n_quad;
        }
    }
    if (p->n_lin > 0) {
        out.lin = (lin_term_mut_t *)gdp_arena_alloc(a, p->n_lin * sizeof(lin_term_mut_t), sizeof(void *));
        if (out.lin) {
            for (size_t i = 0; i < p->n_lin; i++) {
                out.lin[i].var_idx = p->lin[i].var_idx;
                out.lin[i].coef = p->lin[i].coef;
            }
            out.n_lin = p->n_lin;
        }
    }
    return out;
}

static quad_poly_mut_t sos_quad_scale(gdp_arena_t *a, const gdp_bigint_t *s, const quad_poly_mut_t *p) {
    quad_poly_mut_t out = {NULL, 0, NULL, 0, gdp_bi_mul(a, s, &p->constant)};
    if (p->n_quad > 0) {
        out.quad = (quad_term_mut_t *)gdp_arena_alloc(a, p->n_quad * sizeof(quad_term_mut_t), sizeof(void *));
        if (out.quad) {
            for (size_t i = 0; i < p->n_quad; i++) {
                out.quad[i].i = p->quad[i].i;
                out.quad[i].j = p->quad[i].j;
                out.quad[i].coef = gdp_bi_mul(a, s, &p->quad[i].coef);
            }
            out.n_quad = p->n_quad;
        }
    }
    if (p->n_lin > 0) {
        out.lin = (lin_term_mut_t *)gdp_arena_alloc(a, p->n_lin * sizeof(lin_term_mut_t), sizeof(void *));
        if (out.lin) {
            for (size_t i = 0; i < p->n_lin; i++) {
                out.lin[i].var_idx = p->lin[i].var_idx;
                out.lin[i].coef = gdp_bi_mul(a, s, &p->lin[i].coef);
            }
            out.n_lin = p->n_lin;
        }
    }
    return out;
}

static quad_poly_mut_t sos_quad_add(gdp_arena_t *a, const quad_poly_mut_t *x, const quad_poly_mut_t *y) {
    quad_poly_mut_t out = {NULL, 0, NULL, 0, gdp_bi_add(a, &x->constant, &y->constant)};
    size_t nq = x->n_quad + y->n_quad;
    if (nq > 0) {
        out.quad = (quad_term_mut_t *)gdp_arena_alloc(a, nq * sizeof(quad_term_mut_t), sizeof(void *));
        if (out.quad) {
            if (x->n_quad > 0) memcpy(out.quad, x->quad, x->n_quad * sizeof(quad_term_mut_t));
            if (y->n_quad > 0) memcpy(out.quad + x->n_quad, y->quad, y->n_quad * sizeof(quad_term_mut_t));
            out.n_quad = nq;
        }
    }
    size_t nl = x->n_lin + y->n_lin;
    if (nl > 0) {
        out.lin = (lin_term_mut_t *)gdp_arena_alloc(a, nl * sizeof(lin_term_mut_t), sizeof(void *));
        if (out.lin) {
            if (x->n_lin > 0) memcpy(out.lin, x->lin, x->n_lin * sizeof(lin_term_mut_t));
            if (y->n_lin > 0) memcpy(out.lin + x->n_lin, y->lin, y->n_lin * sizeof(lin_term_mut_t));
            out.n_lin = nl;
        }
    }
    return out;
}

static quad_poly_mut_t sos_square_affine(gdp_arena_t *a, const gdp_bigint_t *weight, const gdp_affine_form_t *f) {
    gdp_bigint_t wc = gdp_bi_mul(a, weight, &f->constant);
    quad_poly_mut_t out = {NULL, 0, NULL, 0, gdp_bi_mul(a, &wc, &f->constant)};
    if (f->n_coefs > 0) {
        size_t nq = f->n_coefs * f->n_coefs;
        out.quad = (quad_term_mut_t *)gdp_arena_alloc(a, nq * sizeof(quad_term_mut_t), sizeof(void *));
        out.lin = (lin_term_mut_t *)gdp_arena_alloc(a, f->n_coefs * sizeof(lin_term_mut_t), sizeof(void *));
        if (!out.quad || !out.lin) return out;
        size_t qk = 0;
        gdp_bigint_t two = gdp_bi_from_i64(a, 2);
        gdp_bigint_t two_w = gdp_bi_mul(a, &two, weight);
        gdp_bigint_t two_wc = gdp_bi_mul(a, &two_w, &f->constant);
        for (size_t i = 0; i < f->n_coefs; i++) {
            gdp_bigint_t wci = gdp_bi_mul(a, weight, &f->coefs[i].coef);
            for (size_t j = 0; j < f->n_coefs; j++) {
                out.quad[qk].i = f->coefs[i].var_idx;
                out.quad[qk].j = f->coefs[j].var_idx;
                out.quad[qk].coef = gdp_bi_mul(a, &wci, &f->coefs[j].coef);
                qk++;
            }
            out.lin[i].var_idx = f->coefs[i].var_idx;
            out.lin[i].coef = gdp_bi_mul(a, &two_wc, &f->coefs[i].coef);
        }
        out.n_quad = qk;
        out.n_lin = f->n_coefs;
    }
    return out;
}

static quad_poly_mut_t sos_mul_affine(gdp_arena_t *a, const gdp_affine_form_t *f, const gdp_affine_form_t *g) {
    quad_poly_mut_t out = {NULL, 0, NULL, 0, gdp_bi_mul(a, &f->constant, &g->constant)};
    size_t nq = f->n_coefs * g->n_coefs;
    if (nq > 0) {
        out.quad = (quad_term_mut_t *)gdp_arena_alloc(a, nq * sizeof(quad_term_mut_t), sizeof(void *));
        if (out.quad) {
            size_t qk = 0;
            for (size_t i = 0; i < f->n_coefs; i++) {
                for (size_t j = 0; j < g->n_coefs; j++) {
                    out.quad[qk].i = f->coefs[i].var_idx;
                    out.quad[qk].j = g->coefs[j].var_idx;
                    out.quad[qk].coef = gdp_bi_mul(a, &f->coefs[i].coef, &g->coefs[j].coef);
                    qk++;
                }
            }
            out.n_quad = qk;
        }
    }
    size_t nl = f->n_coefs + g->n_coefs;
    if (nl > 0) {
        out.lin = (lin_term_mut_t *)gdp_arena_alloc(a, nl * sizeof(lin_term_mut_t), sizeof(void *));
        if (out.lin) {
            size_t lk = 0;
            for (size_t i = 0; i < f->n_coefs; i++) {
                out.lin[lk].var_idx = f->coefs[i].var_idx;
                out.lin[lk].coef = gdp_bi_mul(a, &g->constant, &f->coefs[i].coef);
                lk++;
            }
            for (size_t j = 0; j < g->n_coefs; j++) {
                out.lin[lk].var_idx = g->coefs[j].var_idx;
                out.lin[lk].coef = gdp_bi_mul(a, &f->constant, &g->coefs[j].coef);
                lk++;
            }
            out.n_lin = lk;
        }
    }
    return out;
}

static quad_poly_mut_t sos_expand_terms(gdp_arena_t *a, const gdp_sos_term_t *terms, size_t n_terms) {
    quad_poly_mut_t acc = {NULL, 0, NULL, 0, gdp_bi_zero()};
    for (size_t i = 0; i < n_terms; i++) {
        quad_poly_mut_t sq = sos_square_affine(a, &terms[i].weight, &terms[i].form);
        acc = sos_quad_add(a, &acc, &sq);
    }
    return acc;
}

bool gdp_check_sos(const gdp_quad_poly_t *p, const gdp_sos_cert_t *cert) {
    if (!p || !cert) return false;
    if (!gdp_bi_is_pos(&cert->scale)) return false;
    if (cert->n_terms > 0 && !cert->terms) return false;
    for (size_t i = 0; i < cert->n_terms; i++) {
        if (gdp_bi_is_neg(&cert->terms[i].weight)) return false;
    }
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    quad_poly_mut_t pm = sos_from_public(&arena, p);
    quad_poly_mut_t scaled = sos_quad_scale(&arena, &cert->scale, &pm);
    quad_poly_mut_t lhs = sos_canon_poly(&arena, &scaled);
    quad_poly_mut_t expanded = sos_expand_terms(&arena, cert->terms, cert->n_terms);
    quad_poly_mut_t rhs = sos_canon_poly(&arena, &expanded);
    bool ok = !arena.oom && sos_poly_eq(&lhs, &rhs);
    gdp_arena_destroy(&arena);
    return ok;
}

static bool check_quad_implies_arena(gdp_arena_t *a, const quad_poly_mut_t *hyps, size_t n_hyps,
                                     const quad_poly_mut_t *goal, const gdp_quad_implies_cert_t *cert) {
    if (!cert || !gdp_bi_is_pos(&cert->scale)) return false;
    if (cert->n_mults > 0 && !cert->mults) return false;
    if (cert->n_sos > 0 && !cert->sos) return false;
    for (size_t i = 0; i < cert->n_mults; i++) {
        if (gdp_bi_is_neg(&cert->mults[i])) return false;
    }
    for (size_t i = 0; i < cert->n_sos; i++) {
        if (gdp_bi_is_neg(&cert->sos[i].weight)) return false;
    }
    quad_poly_mut_t scaled = sos_quad_scale(a, &cert->scale, goal);
    quad_poly_mut_t lhs = sos_canon_poly(a, &scaled);
    quad_poly_mut_t acc = {NULL, 0, NULL, 0, gdp_bi_zero()};
    size_t n_pair = cert->n_mults < n_hyps ? cert->n_mults : n_hyps;
    for (size_t i = 0; i < n_pair; i++) {
        if (!gdp_bi_is_zero(&cert->mults[i])) {
            quad_poly_mut_t sh = sos_quad_scale(a, &cert->mults[i], &hyps[i]);
            acc = sos_quad_add(a, &acc, &sh);
        }
    }
    quad_poly_mut_t sos_sum = sos_expand_terms(a, cert->sos, cert->n_sos);
    quad_poly_mut_t combined = sos_quad_add(a, &acc, &sos_sum);
    quad_poly_mut_t rhs = sos_canon_poly(a, &combined);
    return !a->oom && sos_poly_eq(&lhs, &rhs);
}

bool gdp_check_quad_implies(const gdp_quad_poly_t *hyps, size_t n_hyps,
                            const gdp_quad_poly_t *goal, const gdp_quad_implies_cert_t *cert) {
    if (!goal || !cert) return false;
    if (n_hyps > 0 && !hyps) return false;
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    quad_poly_mut_t *hm = n_hyps ? (quad_poly_mut_t *)gdp_arena_alloc(&arena, n_hyps * sizeof(quad_poly_mut_t), sizeof(void *)) : NULL;
    if (n_hyps && !hm) { gdp_arena_destroy(&arena); return false; }
    for (size_t i = 0; i < n_hyps; i++) hm[i] = sos_from_public(&arena, &hyps[i]);
    quad_poly_mut_t gm = sos_from_public(&arena, goal);
    bool ok = check_quad_implies_arena(&arena, hm, n_hyps, &gm, cert);
    gdp_arena_destroy(&arena);
    return ok;
}

bool gdp_check_sos_refute(const gdp_quad_poly_t *hyps, size_t n_hyps,
                          const gdp_quad_implies_cert_t *cert) {
    if (!cert) return false;
    if (n_hyps > 0 && !hyps) return false;
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    quad_poly_mut_t *hm = n_hyps ? (quad_poly_mut_t *)gdp_arena_alloc(&arena, n_hyps * sizeof(quad_poly_mut_t), sizeof(void *)) : NULL;
    if (n_hyps && !hm) { gdp_arena_destroy(&arena); return false; }
    for (size_t i = 0; i < n_hyps; i++) hm[i] = sos_from_public(&arena, &hyps[i]);
    quad_poly_mut_t neg_one = {NULL, 0, NULL, 0, gdp_bi_from_i64(&arena, -1)};
    bool ok = check_quad_implies_arena(&arena, hm, n_hyps, &neg_one, cert);
    gdp_arena_destroy(&arena);
    return ok;
}

static bool sos_find_var(const char *const *var_order, size_t n_vars, const char *name, size_t *out) {
    for (size_t i = 0; i < n_vars; i++) {
        if (strcmp(var_order[i], name) == 0) { *out = i; return true; }
    }
    return false;
}

static bool sos_validate_var_order(gdp_arena_t *a, const char *const *var_order, size_t n_vars) {
    for (size_t i = 0; i < n_vars; i++) {
        if (!var_order[i] || var_order[i][0] == '\0' || strcmp(var_order[i], "1") == 0) return false;
        size_t nf = 0;
        if (!factors_of(a, var_order[i], &nf) || nf == 2u) return false;
        for (size_t j = 0; j < i; j++) {
            if (strcmp(var_order[j], var_order[i]) == 0) return false;
        }
    }
    return true;
}

static bool sos_lin_to_neg_quad(gdp_arena_t *a, const gdp_lin_t *lin,
                                const char *const *var_order, size_t n_vars, quad_poly_mut_t *out) {
    quad_term_mut_t *qt = lin->len ? (quad_term_mut_t *)gdp_arena_alloc(a, lin->len * sizeof(quad_term_mut_t), sizeof(void *)) : NULL;
    lin_term_mut_t *lt = lin->len ? (lin_term_mut_t *)gdp_arena_alloc(a, lin->len * sizeof(lin_term_mut_t), sizeof(void *)) : NULL;
    size_t nq = 0, nl = 0;
    gdp_bigint_t constant = gdp_bi_zero();
    for (size_t i = 0; i < lin->len; i++) {
        int64_t c = lin->terms[i].coef;
        if (!gdp_is_safe_int(c)) return false;
        if (c == 0) continue;
        gdp_bigint_t neg_c = gdp_bi_from_i64(a, -c);
        if (strcmp(lin->terms[i].key, "1") == 0) {
            constant = gdp_bi_add(a, &constant, &neg_c);
            continue;
        }
        size_t nf = 0;
        char **fs = factors_of(a, lin->terms[i].key, &nf);
        if (!fs) return false;
        if (nf == 1u) {
            size_t idx = 0;
            if (!sos_find_var(var_order, n_vars, fs[0], &idx)) return false;
            lt[nl].var_idx = idx;
            lt[nl].coef = neg_c;
            nl++;
        } else if (nf == 2u) {
            size_t u = 0, v = 0;
            if (!sos_find_var(var_order, n_vars, fs[0], &u) ||
                !sos_find_var(var_order, n_vars, fs[1], &v)) return false;
            qt[nq].i = u;
            qt[nq].j = v;
            qt[nq].coef = neg_c;
            nq++;
        } else {
            size_t idx = 0;
            if (!sos_find_var(var_order, n_vars, lin->terms[i].key, &idx)) return false;
            lt[nl].var_idx = idx;
            lt[nl].coef = neg_c;
            nl++;
        }
    }
    out->quad = nq ? qt : NULL;
    out->n_quad = nq;
    out->lin = nl ? lt : NULL;
    out->n_lin = nl;
    out->constant = constant;
    return !a->oom;
}

static bool sos_lin_to_neg_affine(gdp_arena_t *a, const gdp_lin_t *lin,
                                  const char *const *var_order, size_t n_vars, gdp_affine_form_t *out) {
    gdp_affine_term_t *cs = lin->len ? (gdp_affine_term_t *)gdp_arena_alloc(a, lin->len * sizeof(gdp_affine_term_t), sizeof(void *)) : NULL;
    size_t nc = 0;
    gdp_bigint_t constant = gdp_bi_zero();
    for (size_t i = 0; i < lin->len; i++) {
        int64_t c = lin->terms[i].coef;
        if (!gdp_is_safe_int(c)) return false;
        if (c == 0) continue;
        gdp_bigint_t neg_c = gdp_bi_from_i64(a, -c);
        if (strcmp(lin->terms[i].key, "1") == 0) {
            constant = gdp_bi_add(a, &constant, &neg_c);
            continue;
        }
        size_t nf = 0;
        char **fs = factors_of(a, lin->terms[i].key, &nf);
        if (!fs || nf != 1u) return false;
        size_t idx = 0;
        if (!sos_find_var(var_order, n_vars, fs[0], &idx)) return false;
        cs[nc].var_idx = idx;
        cs[nc].coef = neg_c;
        nc++;
    }
    out->coefs = nc ? cs : NULL;
    out->n_coefs = nc;
    out->constant = constant;
    return !a->oom;
}

static bool check_sos_tree_at_ctx(kern_ctx_t *ctx, const gdp_goal_t *goal,
                                  const gdp_sos_tree_t *tree, kern_path_t *path) {
    if (!tree || ctx->error) return false;
    gdp_arena_t *a = ctx->arena;
    if (tree->kind == GDP_SOS_TREE_LEAF_SOS) {
        const gdp_sos_leaf_data_t *ls = &tree->leaf_sos;
        if (!sos_validate_var_order(a, ls->var_order, ls->n_vars)) return false;
        gdp_constraint_t *base = NULL;
        size_t n_base = 0;
        if (!kern_try_leaf_constraints(ctx, goal, path, &base, &n_base)) return false;
        size_t n_sel = ls->has_rows ? ls->n_rows : n_base;
        const gdp_lin_t **sel = n_sel ? (const gdp_lin_t **)gdp_arena_alloc(a, n_sel * sizeof(const gdp_lin_t *), sizeof(void *)) : NULL;
        if (n_sel && !sel) return false;
        if (ls->has_rows) {
            for (size_t i = 0; i < ls->n_rows; i++) {
                if (ls->rows[i] >= n_base) return false;
                sel[i] = &base[ls->rows[i]].lin;
            }
        } else {
            for (size_t i = 0; i < n_base; i++) sel[i] = &base[i].lin;
        }
        size_t total = n_sel + ls->n_row_prods;
        quad_poly_mut_t *qhyps = total ? (quad_poly_mut_t *)gdp_arena_alloc(a, total * sizeof(quad_poly_mut_t), sizeof(void *)) : NULL;
        if (total && !qhyps) return false;
        for (size_t i = 0; i < n_sel; i++) {
            if (!sos_lin_to_neg_quad(a, sel[i], ls->var_order, ls->n_vars, &qhyps[i])) return false;
        }
        for (size_t i = 0; i < ls->n_row_prods; i++) {
            size_t pa = ls->row_prods[i].a, pb = ls->row_prods[i].b;
            if (pa >= n_sel || pb >= n_sel) return false;
            gdp_affine_form_t fa, fb;
            if (!sos_lin_to_neg_affine(a, sel[pa], ls->var_order, ls->n_vars, &fa)) return false;
            if (!sos_lin_to_neg_affine(a, sel[pb], ls->var_order, ls->n_vars, &fb)) return false;
            qhyps[n_sel + i] = sos_mul_affine(a, &fa, &fb);
        }
        quad_poly_mut_t neg_one = {NULL, 0, NULL, 0, gdp_bi_from_i64(a, -1)};
        return check_quad_implies_arena(a, qhyps, total, &neg_one, &ls->cert);
    }
    if (tree->kind == GDP_SOS_TREE_LEAF) {
        for (size_t i = 0; i < tree->n_squares; i++) {
            if (!lin_is_exact(&tree->squares[i])) return false;
        }
        gdp_constraint_t *base = NULL;
        size_t n_base = 0;
        if (!kern_try_leaf_constraints(ctx, goal, path, &base, &n_base)) return false;
        for (size_t i = 0; i < tree->n_products; i++) {
            size_t lim = n_base + tree->n_squares + i;
            if (tree->products[i].a >= lim || tree->products[i].b >= lim) return false;
        }
        gdp_constraint_t *all = NULL;
        size_t n_all = 0;
        if (!kern_with_products(a, base, n_base,
                                tree->products, tree->n_products,
                                tree->squares, tree->n_squares, &all, &n_all)) return false;
        return gdp_check_refutation(all, n_all, tree->leaf, tree->n_leaf, true);
    }
    if (tree->kind == GDP_SOS_TREE_SPLIT) {
        if (!is_valid_lit_lin(&tree->split)) return false;
        char *id = lin_canon(a, &tree->split);
        if (!id || path_find(path, id) != NULL) return false;
        size_t saved = path->len;
        if (!path_push(a, path, id, tree->split, true)) return false;
        bool ok_y = check_sos_tree_at_ctx(ctx, goal, tree->yes, path);
        path->len = saved;
        if (!ok_y) return false;
        if (!path_push(a, path, id, tree->split, false)) return false;
        bool ok_n = check_sos_tree_at_ctx(ctx, goal, tree->no, path);
        path->len = saved;
        return ok_n;
    }
    return false;
}

bool gdp_check_sos_tree(const gdp_goal_t *goal, const gdp_sos_tree_t *tree) {
    if (!goal || !tree) return false;
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    kern_ctx_t ctx;
    ctx_init(&ctx, &arena);
    kern_path_t path = {NULL, 0, 0};
    bool ok = check_sos_tree_at_ctx(&ctx, goal, tree, &path);
    gdp_arena_destroy(&arena);
    return ok;
}

/* =========================================================================
 * 11. Propositional RUP / DRAT & SAT Model Checker (rup.rs 1:1 twin)
 * ========================================================================= */

static inline bool rup_lit_valid(int32_t lit) {
    return lit != 0 && lit != INT32_MIN;
}

static inline size_t rup_lit_var(int32_t lit) {
    return (size_t)(lit > 0 ? lit : -lit);
}

static inline size_t rup_lit_idx(int32_t lit) {
    return (rup_lit_var(lit) << 1u) | (size_t)(lit < 0 ? 1u : 0u);
}

static int cmp_rup_lit(const void *pa, const void *pb) {
    int32_t a = *(const int32_t *)pa;
    int32_t b = *(const int32_t *)pb;
    size_t va = rup_lit_var(a);
    size_t vb = rup_lit_var(b);
    if (va != vb) return va < vb ? -1 : 1;
    int na = a < 0 ? 1 : 0;
    int nb = b < 0 ? 1 : 0;
    return na - nb;
}

typedef struct rup_vec_sz {
    size_t *items;
    size_t len;
    size_t cap;
} rup_vec_sz_t;

static bool rup_vec_push(rup_vec_sz_t *v, size_t x) {
    if (v->len == v->cap) {
        size_t ncap = v->cap ? v->cap * 2u : 4u;
        size_t *ni = (size_t *)realloc(v->items, ncap * sizeof(size_t));
        if (!ni) return false;
        v->items = ni;
        v->cap = ncap;
    }
    v->items[v->len++] = x;
    return true;
}

typedef struct rup_cl_store {
    int32_t *lits;
    size_t len;
    bool alive;
    uint64_t hash;
} rup_cl_store_t;

typedef struct rup_unit {
    size_t cid;
    int32_t lit;
} rup_unit_t;

typedef struct rup_checker {
    rup_cl_store_t *clauses;
    size_t n_clauses, cap_clauses;
    rup_vec_sz_t *watches;
    size_t n_watches;
    rup_unit_t *units;
    size_t n_units, cap_units;
    size_t empty_count;
    int8_t *assign;
    int32_t *trail;
    size_t trail_len, trail_cap;
    size_t max_var;
    bool oom;
} rup_checker_t;

static uint64_t rup_hash_canon(const int32_t *lits, size_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) {
        uint32_t u = (uint32_t)lits[i];
        h ^= u;
        h *= 1099511628211ULL;
    }
    return h;
}

static bool rup_canon(const gdp_rup_clause_t *cl, int32_t **out_lits, size_t *out_len, bool *is_taut) {
    *out_lits = NULL;
    *out_len = 0;
    *is_taut = false;
    if (cl->len == 0) return true;
    int32_t *buf = (int32_t *)malloc(cl->len * sizeof(int32_t));
    if (!buf) return false;
    memcpy(buf, cl->lits, cl->len * sizeof(int32_t));
    if (cl->len > 1) qsort(buf, cl->len, sizeof(int32_t), cmp_rup_lit);
    size_t w = 0;
    for (size_t i = 0; i < cl->len; i++) {
        if (w == 0 || buf[w - 1] != buf[i]) buf[w++] = buf[i];
    }
    for (size_t i = 1; i < w; i++) {
        if (buf[i - 1] == -buf[i]) {
            *is_taut = true;
            free(buf);
            return true;
        }
    }
    *out_lits = buf;
    *out_len = w;
    return true;
}

static bool rup_add_clause(rup_checker_t *rc, const gdp_rup_clause_t *cl) {
    int32_t *canon = NULL;
    size_t clen = 0;
    bool taut = false;
    if (!rup_canon(cl, &canon, &clen, &taut)) { rc->oom = true; return false; }
    if (taut) return true;

    if (rc->n_clauses == rc->cap_clauses) {
        size_t ncap = rc->cap_clauses ? rc->cap_clauses * 2u : 64u;
        rup_cl_store_t *nc = (rup_cl_store_t *)realloc(rc->clauses, ncap * sizeof(rup_cl_store_t));
        if (!nc) { free(canon); rc->oom = true; return false; }
        rc->clauses = nc;
        rc->cap_clauses = ncap;
    }
    size_t cid = rc->n_clauses++;
    rc->clauses[cid].lits = canon;
    rc->clauses[cid].len = clen;
    rc->clauses[cid].alive = true;
    rc->clauses[cid].hash = rup_hash_canon(canon, clen);

    if (clen == 0) {
        rc->empty_count++;
    } else if (clen == 1u) {
        if (rc->n_units == rc->cap_units) {
            size_t ncap = rc->cap_units ? rc->cap_units * 2u : 32u;
            rup_unit_t *nu = (rup_unit_t *)realloc(rc->units, ncap * sizeof(rup_unit_t));
            if (!nu) { rc->oom = true; return false; }
            rc->units = nu;
            rc->cap_units = ncap;
        }
        rc->units[rc->n_units].cid = cid;
        rc->units[rc->n_units].lit = canon[0];
        rc->n_units++;
    } else {
        if (!rup_vec_push(&rc->watches[rup_lit_idx(canon[0])], cid) ||
            !rup_vec_push(&rc->watches[rup_lit_idx(canon[1])], cid)) {
            rc->oom = true;
            return false;
        }
    }
    return true;
}

static bool rup_same_multiset(const int32_t *a, size_t n, const int32_t *b) {
    /* Both a and b are same length; b may have watches swapped to front, so sort a copy if len > 1 */
    if (n == 0) return true;
    if (n == 1u) return a[0] == b[0];
    int32_t tmp_stack[64];
    int32_t *tmp = n <= 64u ? tmp_stack : (int32_t *)malloc(n * sizeof(int32_t));
    if (!tmp) return false;
    memcpy(tmp, b, n * sizeof(int32_t));
    qsort(tmp, n, sizeof(int32_t), cmp_rup_lit);
    bool eq = (memcmp(a, tmp, n * sizeof(int32_t)) == 0);
    if (tmp != tmp_stack) free(tmp);
    return eq;
}

static void rup_delete_clause(rup_checker_t *rc, const gdp_rup_clause_t *cl) {
    int32_t *canon = NULL;
    size_t clen = 0;
    bool taut = false;
    if (!rup_canon(cl, &canon, &clen, &taut)) { rc->oom = true; return; }
    if (taut) return;
    uint64_t h = rup_hash_canon(canon, clen);
    /* Delete most recently added matching alive clause (matches Vec::pop in rup.rs) */
    for (size_t i = rc->n_clauses; i > 0; i--) {
        rup_cl_store_t *c = &rc->clauses[i - 1u];
        if (c->alive && c->len == clen && c->hash == h && rup_same_multiset(canon, clen, c->lits)) {
            c->alive = false;
            if (clen == 0 && rc->empty_count > 0) rc->empty_count--;
            break;
        }
    }
    free(canon);
}

static inline int8_t rup_lit_val(const int8_t *assign, int32_t lit) {
    int8_t v = assign[rup_lit_var(lit)];
    return lit > 0 ? v : (int8_t)(-v);
}

static bool rup_enqueue(rup_checker_t *rc, int32_t lit) {
    size_t v = rup_lit_var(lit);
    int8_t want = lit > 0 ? 1 : -1;
    int8_t cur = rc->assign[v];
    if (cur == want) return true;
    if (cur == -want) return false;
    rc->assign[v] = want;
    rc->trail[rc->trail_len++] = lit;
    return true;
}

static bool rup_is_rup(rup_checker_t *rc, const gdp_rup_clause_t *cl) {
    if (rc->empty_count > 0) return true;
    bool conflict = false;
    for (size_t i = 0; i < cl->len; i++) {
        if (!rup_enqueue(rc, -cl->lits[i])) {
            conflict = true;
            break;
        }
    }
    if (!conflict) {
        for (size_t i = 0; i < rc->n_units; i++) {
            if (rc->clauses[rc->units[i].cid].alive) {
                if (!rup_enqueue(rc, rc->units[i].lit)) {
                    conflict = true;
                    break;
                }
            }
        }
    }
    size_t qhead = 0;
    while (!conflict && qhead < rc->trail_len) {
        int32_t p = rc->trail[qhead++];
        int32_t false_lit = -p;
        size_t widx = rup_lit_idx(false_lit);
        rup_vec_sz_t list = rc->watches[widx];
        rc->watches[widx].items = NULL;
        rc->watches[widx].len = 0;
        rc->watches[widx].cap = 0;

        size_t i = 0, j = 0;
        while (i < list.len) {
            size_t cid = list.items[i++];
            if (!rc->clauses[cid].alive) continue;
            int32_t *c = rc->clauses[cid].lits;
            size_t clen = rc->clauses[cid].len;
            if (c[0] == false_lit) {
                int32_t tmp = c[0]; c[0] = c[1]; c[1] = tmp;
            }
            if (rup_lit_val(rc->assign, c[0]) == 1) {
                list.items[j++] = cid;
                continue;
            }
            bool moved = false;
            for (size_t k = 2u; k < clen; k++) {
                if (rup_lit_val(rc->assign, c[k]) != -1) {
                    int32_t tmp = c[1]; c[1] = c[k]; c[k] = tmp;
                    if (!rup_vec_push(&rc->watches[rup_lit_idx(c[1])], cid)) rc->oom = true;
                    moved = true;
                    break;
                }
            }
            if (moved) continue;
            list.items[j++] = cid;
            if (!rup_enqueue(rc, c[0])) {
                conflict = true;
                break;
            }
        }
        while (i < list.len) list.items[j++] = list.items[i++];
        list.len = j;
        /* Merge back with any newly pushed watches if watches[widx] received entries */
        if (rc->watches[widx].len == 0) {
            free(rc->watches[widx].items);
            rc->watches[widx] = list;
        } else {
            for (size_t k = 0; k < rc->watches[widx].len; k++) {
                if (!rup_vec_push(&list, rc->watches[widx].items[k])) rc->oom = true;
            }
            free(rc->watches[widx].items);
            rc->watches[widx] = list;
        }
    }
    for (size_t i = 0; i < rc->trail_len; i++) {
        rc->assign[rup_lit_var(rc->trail[i])] = 0;
    }
    rc->trail_len = 0;
    return conflict && !rc->oom;
}

static void rup_checker_destroy(rup_checker_t *rc) {
    for (size_t i = 0; i < rc->n_clauses; i++) free(rc->clauses[i].lits);
    free(rc->clauses);
    if (rc->watches) {
        for (size_t i = 0; i < rc->n_watches; i++) free(rc->watches[i].items);
        free(rc->watches);
    }
    free(rc->units);
    free(rc->assign);
    free(rc->trail);
}

bool gdp_check_rup(const gdp_rup_clause_t *cnf, size_t n_cnf, const gdp_rup_proof_t *proof) {
    if (!proof) return false;
    if (n_cnf > 0 && !cnf) return false;
    if (proof->n_steps > 0 && !proof->steps) return false;

    size_t max_var = 0;
    for (size_t i = 0; i < n_cnf; i++) {
        if (cnf[i].len > 0 && !cnf[i].lits) return false;
        for (size_t j = 0; j < cnf[i].len; j++) {
            if (!rup_lit_valid(cnf[i].lits[j])) return false;
            size_t v = rup_lit_var(cnf[i].lits[j]);
            if (v > GDP_MAX_RUP_VARS) return false;
            if (v > max_var) max_var = v;
        }
    }
    for (size_t i = 0; i < proof->n_steps; i++) {
        const gdp_rup_clause_t *c = &proof->steps[i].clause;
        if (c->len > 0 && !c->lits) return false;
        for (size_t j = 0; j < c->len; j++) {
            if (!rup_lit_valid(c->lits[j])) return false;
            if (rup_lit_var(c->lits[j]) > max_var) return false;
        }
    }

    rup_checker_t rc;
    memset(&rc, 0, sizeof(rc));
    rc.max_var = max_var;
    rc.n_watches = (max_var + 1u) * 2u;
    rc.watches = (rup_vec_sz_t *)calloc(rc.n_watches, sizeof(rup_vec_sz_t));
    rc.assign = (int8_t *)calloc(max_var + 1u, sizeof(int8_t));
    rc.trail_cap = max_var + 2u;
    rc.trail = (int32_t *)malloc(rc.trail_cap * sizeof(int32_t));
    if (!rc.watches || !rc.assign || !rc.trail) {
        rup_checker_destroy(&rc);
        return false;
    }

    for (size_t i = 0; i < n_cnf; i++) {
        if (!rup_add_clause(&rc, &cnf[i])) {
            rup_checker_destroy(&rc);
            return false;
        }
    }
    bool accepted = false;
    for (size_t i = 0; i < proof->n_steps; i++) {
        const gdp_rup_step_t *st = &proof->steps[i];
        if (st->kind == GDP_RUP_ADD) {
            if (!rup_is_rup(&rc, &st->clause)) { accepted = false; break; }
            if (st->clause.len == 0) { accepted = true; break; }
            if (!rup_add_clause(&rc, &st->clause)) { accepted = false; break; }
        } else if (st->kind == GDP_RUP_DELETE) {
            rup_delete_clause(&rc, &st->clause);
            if (rc.oom) { accepted = false; break; }
        } else {
            accepted = false;
            break;
        }
    }
    rup_checker_destroy(&rc);
    return accepted;
}

bool gdp_check_sat_model(const gdp_rup_clause_t *cnf, size_t n_cnf,
                         const bool *model, size_t model_len) {
    if (n_cnf > 0 && !cnf) return false;
    if (model_len > 0 && !model) return false;
    for (size_t i = 0; i < n_cnf; i++) {
        if (cnf[i].len > 0 && !cnf[i].lits) return false;
        bool sat = false;
        for (size_t j = 0; j < cnf[i].len; j++) {
            int32_t lit = cnf[i].lits[j];
            if (!rup_lit_valid(lit)) return false;
            size_t v = rup_lit_var(lit);
            if (v >= model_len) return false;
            bool val = model[v];
            if ((lit > 0 && val) || (lit < 0 && !val)) sat = true;
        }
        if (!sat) return false;
    }
    return true;
}

/* =========================================================================
 * 12. Interchange v1.0 / v1.1 / v1.2 Decoder, Round-Trip Guard & Checker
 * ========================================================================= */

const char *gdp_decided_by(const char *kind) {
    if (!kind) return "the kernel";
    if (strcmp(kind, "goals") == 0) return "gdp_wired_kernel.c gdp_check_goal";
    if (strcmp(kind, "dagGoals") == 0) return "gdp_wired_kernel.c gdp_check_dag_goal";
    if (strcmp(kind, "qgoals") == 0) return "gdp_wired_kernel.c gdp_check_q_goal";
    if (strcmp(kind, "laws") == 0) return "gdp_wired_kernel.c check_laws";
    return "the kernel";
}

typedef struct dec_state {
    gdp_arena_t *arena;
    kern_ctx_t *ctx;
    const gdp_e_t **cols;
    size_t n_cols;
    const char *err;
} dec_state_t;

static void dec_fail(dec_state_t *ds, const char *msg) {
    if (!ds->err) ds->err = gdp_arena_strdup(ds->arena, msg);
}

static bool json_obj_check_keys(dec_state_t *ds, const gdp_json_t *o,
                                const char *const *req, size_t n_req,
                                const char *const *opt, size_t n_opt,
                                const char *ctx_name) {
    if (!o || o->kind != GDP_JSON_OBJECT) {
        char buf[128];
        snprintf(buf, sizeof(buf), "%s: expected an object", ctx_name);
        dec_fail(ds, buf);
        return false;
    }
    for (size_t i = 0; i < o->u.obj.len; i++) {
        const char *k = o->u.obj.entries[i].key;
        bool ok = false;
        for (size_t r = 0; r < n_req && !ok; r++) if (strcmp(k, req[r]) == 0) ok = true;
        for (size_t p = 0; p < n_opt && !ok; p++) if (strcmp(k, opt[p]) == 0) ok = true;
        if (!ok) {
            char buf[192];
            snprintf(buf, sizeof(buf), "%s: unexpected field %s", ctx_name, k);
            dec_fail(ds, buf);
            return false;
        }
    }
    for (size_t r = 0; r < n_req; r++) {
        if (!gdp_json_obj_get(o, req[r])) {
            char buf[192];
            snprintf(buf, sizeof(buf), "%s: missing required field %s", ctx_name, req[r]);
            dec_fail(ds, buf);
            return false;
        }
    }
    return true;
}

static bool dec_safe_int(dec_state_t *ds, const gdp_json_t *v, int64_t *out, const char *at) {
    if (!v) { dec_fail(ds, at); return false; }
    if (v->kind == GDP_JSON_INT && gdp_is_safe_int(v->u.i)) {
        *out = v->u.i;
        return true;
    }
    if (v->kind == GDP_JSON_DOUBLE && floor(v->u.d) == v->u.d &&
        v->u.d >= (double)GDP_SAFE_MIN && v->u.d <= (double)GDP_SAFE_MAX) {
        *out = (int64_t)v->u.d;
        return true;
    }
    char buf[128];
    snprintf(buf, sizeof(buf), "%s: expected a safe integer", at);
    dec_fail(ds, buf);
    return false;
}

static bool dec_nat(dec_state_t *ds, const gdp_json_t *v, uint64_t *out, const char *at) {
    int64_t x = 0;
    if (!dec_safe_int(ds, v, &x, at)) return false;
    if (x < 0) {
        char buf[128];
        snprintf(buf, sizeof(buf), "%s: expected a natural", at);
        dec_fail(ds, buf);
        return false;
    }
    *out = (uint64_t)x;
    return true;
}

static bool is_valid_ident_name(const char *s, size_t len) {
    if (!s || len == 0) return false;
    if (strcmp(s, "__proto__") == 0) return false;
    /* Reject canonical array index (0 or [1-9][0-9]* < 2^32 - 1) */
    bool all_digits = true;
    for (size_t i = 0; i < len; i++) {
        if (s[i] < '0' || s[i] > '9') { all_digits = false; break; }
    }
    if (all_digits && (len == 1 || s[0] != '0')) {
        uint64_t val = 0;
        bool big = false;
        for (size_t i = 0; i < len; i++) {
            val = val * 10ULL + (uint64_t)(s[i] - '0');
            if (val >= 0xFFFFFFFFULL) { big = true; break; }
        }
        if (!big) return false;
    }
    return true;
}

static const char *dec_name(dec_state_t *ds, const gdp_json_t *v, const char *at) {
    if (!v || v->kind != GDP_JSON_STRING || !is_valid_ident_name(v->u.s.ptr, v->u.s.len)) {
        char buf[160];
        snprintf(buf, sizeof(buf), "%s: expected a valid name", at);
        dec_fail(ds, buf);
        return NULL;
    }
    return v->u.s.ptr;
}

static const char *dec_str(dec_state_t *ds, const gdp_json_t *v, const char *at) {
    if (!v || v->kind != GDP_JSON_STRING) {
        char buf[160];
        snprintf(buf, sizeof(buf), "%s: expected a string", at);
        dec_fail(ds, buf);
        return NULL;
    }
    return v->u.s.ptr;
}

static const gdp_e_t *dec_e(dec_state_t *ds, const gdp_json_t *v);
static const gdp_c_t *dec_c(dec_state_t *ds, const gdp_json_t *v);

static const gdp_e_t *dec_e(dec_state_t *ds, const gdp_json_t *v) {
    if (!v || v->kind != GDP_JSON_OBJECT) { dec_fail(ds, "term: expected object"); return NULL; }
    const gdp_json_t *opv = gdp_json_obj_get(v, "op");
    if (!opv || opv->kind != GDP_JSON_STRING) { dec_fail(ds, "term: missing op"); return NULL; }
    const char *op = opv->u.s.ptr;
    gdp_e_t *e = (gdp_e_t *)gdp_arena_calloc(ds->arena, 1, sizeof(gdp_e_t));
    if (!e) { dec_fail(ds, "out of memory"); return NULL; }

    if (strcmp(op, "var") == 0) {
        const char *req[] = {"op", "name"};
        if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "term(var)")) return NULL;
        e->op = GDP_E_VAR;
        e->name = dec_name(ds, gdp_json_obj_get(v, "name"), "term.name");
        return e->name ? e : NULL;
    }
    if (strcmp(op, "const") == 0) {
        const char *req[] = {"op", "value"};
        if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "term(const)")) return NULL;
        e->op = GDP_E_CONST;
        return dec_nat(ds, gdp_json_obj_get(v, "value"), &e->val, "term.value") ? e : NULL;
    }
    if (strcmp(op, "add") == 0 || strcmp(op, "sub") == 0 || strcmp(op, "min") == 0 ||
        strcmp(op, "max") == 0 || strcmp(op, "prod") == 0) {
        const char *req[] = {"op", "a", "b"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "term(binop)")) return NULL;
        e->op = (op[0] == 'a') ? GDP_E_ADD : (op[0] == 's') ? GDP_E_SUB
              : (op[0] == 'p') ? GDP_E_PROD : (op[1] == 'i') ? GDP_E_MIN : GDP_E_MAX;
        e->a = dec_e(ds, gdp_json_obj_get(v, "a"));
        e->b = dec_e(ds, gdp_json_obj_get(v, "b"));
        return (e->a && e->b) ? e : NULL;
    }
    if (strcmp(op, "mul") == 0) {
        const char *req[] = {"op", "k", "a"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "term(mul)")) return NULL;
        e->op = GDP_E_MUL;
        if (!dec_nat(ds, gdp_json_obj_get(v, "k"), &e->val, "term.k")) return NULL;
        e->a = dec_e(ds, gdp_json_obj_get(v, "a"));
        return e->a ? e : NULL;
    }
    if (strcmp(op, "if") == 0) {
        const char *req[] = {"op", "c", "then", "else"};
        if (!json_obj_check_keys(ds, v, req, 4, NULL, 0, "term(if)")) return NULL;
        e->op = GDP_E_IF;
        e->cond = dec_c(ds, gdp_json_obj_get(v, "c"));
        e->a = dec_e(ds, gdp_json_obj_get(v, "then"));
        e->b = dec_e(ds, gdp_json_obj_get(v, "else"));
        return (e->cond && e->a && e->b) ? e : NULL;
    }
    if (strcmp(op, "get") == 0) {
        const char *req[] = {"op", "map", "key"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "term(get)")) return NULL;
        e->op = GDP_E_GET;
        e->name = dec_name(ds, gdp_json_obj_get(v, "map"), "term.map");
        e->a = dec_e(ds, gdp_json_obj_get(v, "key"));
        return (e->name && e->a) ? e : NULL;
    }
    if (strcmp(op, "tup") == 0) {
        const char *req[] = {"op", "a", "b"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "term(tup)")) return NULL;
        e->op = GDP_E_TUP;
        e->a = dec_e(ds, gdp_json_obj_get(v, "a"));
        e->b = dec_e(ds, gdp_json_obj_get(v, "b"));
        return (e->a && e->b) ? e : NULL;
    }
    if (strcmp(op, "proj") == 0) {
        const char *req[] = {"op", "k", "a"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "term(proj)")) return NULL;
        e->op = GDP_E_PROJ;
        if (!dec_nat(ds, gdp_json_obj_get(v, "k"), &e->val, "term.k")) return NULL;
        if (e->val > 1u) { dec_fail(ds, "term(proj): k must be 0 or 1"); return NULL; }
        e->a = dec_e(ds, gdp_json_obj_get(v, "a"));
        return e->a ? e : NULL;
    }
    dec_fail(ds, "term: unsupported op");
    return NULL;
}

static const gdp_c_t *dec_c(dec_state_t *ds, const gdp_json_t *v) {
    if (!v || v->kind != GDP_JSON_OBJECT) { dec_fail(ds, "condition: expected object"); return NULL; }
    const gdp_json_t *opv = gdp_json_obj_get(v, "op");
    if (!opv || opv->kind != GDP_JSON_STRING) { dec_fail(ds, "condition: missing op"); return NULL; }
    const char *op = opv->u.s.ptr;
    gdp_c_t *c = (gdp_c_t *)gdp_arena_calloc(ds->arena, 1, sizeof(gdp_c_t));
    if (!c) { dec_fail(ds, "out of memory"); return NULL; }

    if (strcmp(op, "<") == 0 || strcmp(op, "<=") == 0 || strcmp(op, "=") == 0) {
        const char *req[] = {"op", "a", "b"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "condition(cmp)")) return NULL;
        c->op = (op[0] == '=') ? GDP_C_EQ : (op[1] == '=') ? GDP_C_LE : GDP_C_LT;
        c->a = dec_e(ds, gdp_json_obj_get(v, "a"));
        c->b = dec_e(ds, gdp_json_obj_get(v, "b"));
        return (c->a && c->b) ? c : NULL;
    }
    if (strcmp(op, "and") == 0 || strcmp(op, "or") == 0) {
        const char *req[] = {"op", "xs"};
        if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "condition(and/or)")) return NULL;
        c->op = (op[0] == 'a') ? GDP_C_AND : GDP_C_OR;
        const gdp_json_t *xs = gdp_json_obj_get(v, "xs");
        if (!xs || xs->kind != GDP_JSON_ARRAY) { dec_fail(ds, "condition.xs: expected array"); return NULL; }
        c->n_xs = xs->u.arr.len;
        if (c->n_xs > 0) {
            const gdp_c_t **arr = (const gdp_c_t **)gdp_arena_alloc(ds->arena, c->n_xs * sizeof(const gdp_c_t *), sizeof(void *));
            if (!arr) { dec_fail(ds, "out of memory"); return NULL; }
            for (size_t i = 0; i < c->n_xs; i++) {
                arr[i] = dec_c(ds, xs->u.arr.items[i]);
                if (!arr[i]) return NULL;
            }
            c->xs = arr;
        }
        return c;
    }
    if (strcmp(op, "not") == 0) {
        const char *req[] = {"op", "x"};
        if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "condition(not)")) return NULL;
        c->op = GDP_C_NOT;
        c->x = dec_c(ds, gdp_json_obj_get(v, "x"));
        return c->x ? c : NULL;
    }
    if (strcmp(op, "flag") == 0) {
        const char *req[] = {"op", "name"};
        if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "condition(flag)")) return NULL;
        c->op = GDP_C_FLAG;
        c->name = dec_name(ds, gdp_json_obj_get(v, "name"), "condition.name");
        return c->name ? c : NULL;
    }
    if (strcmp(op, "all") == 0) {
        const char *req[] = {"op", "key", "c"};
        const char *opt[] = {"keys", "witness"};
        if (!json_obj_check_keys(ds, v, req, 3, opt, 2, "condition(all)")) return NULL;
        c->op = GDP_C_ALL;
        c->name = dec_name(ds, gdp_json_obj_get(v, "key"), "condition.key");
        c->x = dec_c(ds, gdp_json_obj_get(v, "c"));
        if (!c->name || !c->x) return NULL;
        const gdp_json_t *ks = gdp_json_obj_get(v, "keys");
        if (ks) {
            if (ks->kind != GDP_JSON_ARRAY) { dec_fail(ds, "condition.keys: expected array"); return NULL; }
            c->n_keys = ks->u.arr.len;
            if (c->n_keys > 0) {
                const char **ka = (const char **)gdp_arena_alloc(ds->arena, c->n_keys * sizeof(const char *), sizeof(void *));
                if (!ka) { dec_fail(ds, "out of memory"); return NULL; }
                for (size_t i = 0; i < c->n_keys; i++) {
                    ka[i] = dec_name(ds, ks->u.arr.items[i], "condition.keys[i]");
                    if (!ka[i]) return NULL;
                }
                c->keys = ka;
            }
        }
        const gdp_json_t *w = gdp_json_obj_get(v, "witness");
        if (w) {
            c->witness = dec_e(ds, w);
            if (!c->witness) return NULL;
        }
        return c;
    }
    dec_fail(ds, "condition: unsupported op");
    return NULL;
}

static bool dec_lin_json(dec_state_t *ds, const gdp_json_t *v, gdp_lin_t *out);

static const char *dec_atom_json(dec_state_t *ds, const gdp_json_t *v) {
    if (!v) { dec_fail(ds, "atom: null"); return NULL; }
    if (v->kind == GDP_JSON_STRING) {
        const char *s = dec_name(ds, v, "atom");
        if (!s || is_bad_var_name(s)) {
            dec_fail(ds, "atom: invalid variable name");
            return NULL;
        }
        return s;
    }
    if (v->kind != GDP_JSON_OBJECT) {
        dec_fail(ds, "atom: expected string or object");
        return NULL;
    }
    if (gdp_json_obj_get(v, "col")) {
        const char *req[] = {"col"};
        if (!json_obj_check_keys(ds, v, req, 1, NULL, 0, "atom(col)")) return NULL;
        uint64_t idx = 0;
        if (!dec_nat(ds, gdp_json_obj_get(v, "col"), &idx, "atom.col")) return NULL;
        if (idx >= ds->n_cols) {
            dec_fail(ds, "atom.col: column index out of range");
            return NULL;
        }
        return ctx_term_column(ds->ctx, ds->cols[idx]);
    }
    if (gdp_json_obj_get(v, "mono")) {
        const char *req[] = {"mono"};
        if (!json_obj_check_keys(ds, v, req, 1, NULL, 0, "atom(mono)")) return NULL;
        const gdp_json_t *arr = gdp_json_obj_get(v, "mono");
        if (!arr || arr->kind != GDP_JSON_ARRAY || arr->u.arr.len < 2u) {
            dec_fail(ds, "atom.mono: expected at least 2 factors");
            return NULL;
        }
        size_t nf = arr->u.arr.len;
        const char **fs = (const char **)gdp_arena_alloc(ds->arena, nf * sizeof(const char *), sizeof(void *));
        if (!fs) { dec_fail(ds, "out of memory"); return NULL; }
        for (size_t i = 0; i < nf; i++) {
            fs[i] = dec_atom_json(ds, arr->u.arr.items[i]);
            if (!fs[i]) return NULL;
            if (!is_cell_name(fs[i]) && is_bad_var_name(fs[i])) {
                dec_fail(ds, "atom.mono: factor must be plain var or cell");
                return NULL;
            }
        }
        qsort(fs, nf, sizeof(const char *), cmp_str_ptr_utf16);
        gdp_sb_t sb;
        sb_init(&sb);
        for (size_t i = 0; i < nf; i++) {
            if (i > 0) sb_putc(&sb, '*');
            sb_puts(&sb, fs[i]);
        }
        return sb_finish_arena(&sb, ds->arena, NULL);
    }
    const char *req[] = {"cell", "key"};
    if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "atom(cell)")) return NULL;
    const char *map = dec_name(ds, gdp_json_obj_get(v, "cell"), "atom.cell");
    if (!map) return NULL;
    gdp_lin_t key_lin;
    if (!dec_lin_json(ds, gdp_json_obj_get(v, "key"), &key_lin)) return NULL;
    char *kc = lin_canon(ds->arena, &key_lin);
    if (!kc) { dec_fail(ds, "out of memory"); return NULL; }
    gdp_sb_t sb;
    sb_init(&sb);
    sb_puts(&sb, map);
    sb_putc(&sb, '[');
    sb_puts(&sb, kc);
    sb_putc(&sb, ']');
    return sb_finish_arena(&sb, ds->arena, NULL);
}

static bool dec_lin_json(dec_state_t *ds, const gdp_json_t *v, gdp_lin_t *out) {
    if (!v || v->kind != GDP_JSON_ARRAY || v->u.arr.len == 0) {
        dec_fail(ds, "lin: expected non-empty array");
        return false;
    }
    size_t max_terms = v->u.arr.len;
    gdp_lin_term_t *ts = (gdp_lin_term_t *)gdp_arena_alloc(ds->arena, max_terms * sizeof(gdp_lin_term_t), sizeof(void *));
    if (!ts) { dec_fail(ds, "out of memory"); return false; }
    size_t n = 0;
    const gdp_json_t *c0 = v->u.arr.items[0];
    if (c0->kind != GDP_JSON_NULL) {
        int64_t cv = 0;
        if (!dec_safe_int(ds, c0, &cv, "lin[0]")) return false;
        ts[n].key = "1";
        ts[n].coef = cv;
        n++;
    }
    for (size_t i = 1u; i < v->u.arr.len; i++) {
        const gdp_json_t *pair = v->u.arr.items[i];
        if (!pair || pair->kind != GDP_JSON_ARRAY || pair->u.arr.len != 2u) {
            dec_fail(ds, "lin[i]: expected [coef, atom]");
            return false;
        }
        int64_t coef = 0;
        if (!dec_safe_int(ds, pair->u.arr.items[0], &coef, "lin[i][0]")) return false;
        const char *key = dec_atom_json(ds, pair->u.arr.items[1]);
        if (!key) return false;
        for (size_t j = 0; j < n; j++) {
            if (strcmp(ts[j].key, key) == 0) {
                dec_fail(ds, "lin: duplicate atom");
                return false;
            }
        }
        ts[n].key = key;
        ts[n].coef = coef;
        n++;
    }
    out->terms = n ? ts : NULL;
    out->len = n;
    return true;
}

static bool dec_step_json(dec_state_t *ds, const gdp_json_t *v, gdp_step_t *out) {
    if (!v || v->kind != GDP_JSON_ARRAY || v->u.arr.len < 2u ||
        v->u.arr.items[0]->kind != GDP_JSON_STRING) {
        dec_fail(ds, "step: expected [kind, ...]");
        return false;
    }
    const char *k = v->u.arr.items[0]->u.s.ptr;
    memset(out, 0, sizeof(*out));
    if (strcmp(k, "input") == 0 && v->u.arr.len == 2u) {
        uint64_t idx = 0;
        if (!dec_nat(ds, v->u.arr.items[1], &idx, "step.input")) return false;
        out->kind = GDP_STEP_INPUT;
        out->index = (size_t)idx;
        return true;
    }
    if (strcmp(k, "combine") == 0 && v->u.arr.len == 5u) {
        int64_t a = 0, b = 0, ma = 0, mb = 0;
        if (!dec_safe_int(ds, v->u.arr.items[1], &a, "step.combine.a") ||
            !dec_safe_int(ds, v->u.arr.items[2], &b, "step.combine.b") ||
            !dec_safe_int(ds, v->u.arr.items[3], &ma, "step.combine.ma") ||
            !dec_safe_int(ds, v->u.arr.items[4], &mb, "step.combine.mb")) return false;
        out->kind = GDP_STEP_COMBINE;
        out->index = a < 0 ? SIZE_MAX : (size_t)a;
        out->b = b < 0 ? SIZE_MAX : (size_t)b;
        out->ma = ma;
        out->mb = mb;
        return true;
    }
    if (strcmp(k, "cut") == 0 && v->u.arr.len == 3u) {
        int64_t of = 0, g = 0;
        if (!dec_safe_int(ds, v->u.arr.items[1], &of, "step.cut.of") ||
            !dec_safe_int(ds, v->u.arr.items[2], &g, "step.cut.g")) return false;
        out->kind = GDP_STEP_CUT;
        out->index = of < 0 ? SIZE_MAX : (size_t)of;
        out->ma = g;
        return true;
    }
    dec_fail(ds, "step: expected input, combine, or cut");
    return false;
}

static bool dec_leaf_arrays(dec_state_t *ds, const gdp_json_t *o,
                            const gdp_step_t **out_leaf, size_t *out_nleaf,
                            const gdp_prod_pair_t **out_prods, size_t *out_nprods,
                            const gdp_lin_t **out_sqs, size_t *out_nsqs) {
    const gdp_json_t *lv = gdp_json_obj_get(o, "leaf");
    if (!lv || lv->kind != GDP_JSON_ARRAY) { dec_fail(ds, "leaf: expected array"); return false; }
    *out_nleaf = lv->u.arr.len;
    gdp_step_t *steps = lv->u.arr.len ? (gdp_step_t *)gdp_arena_alloc(ds->arena, lv->u.arr.len * sizeof(gdp_step_t), sizeof(void *)) : NULL;
    if (lv->u.arr.len && !steps) { dec_fail(ds, "out of memory"); return false; }
    for (size_t i = 0; i < lv->u.arr.len; i++) {
        if (!dec_step_json(ds, lv->u.arr.items[i], &steps[i])) return false;
    }
    *out_leaf = steps;

    *out_prods = NULL;
    *out_nprods = 0;
    const gdp_json_t *pv = gdp_json_obj_get(o, "products");
    if (pv) {
        if (pv->kind != GDP_JSON_ARRAY) { dec_fail(ds, "products: expected array"); return false; }
        *out_nprods = pv->u.arr.len;
        if (pv->u.arr.len > 0) {
            gdp_prod_pair_t *ps = (gdp_prod_pair_t *)gdp_arena_alloc(ds->arena, pv->u.arr.len * sizeof(gdp_prod_pair_t), sizeof(void *));
            if (!ps) { dec_fail(ds, "out of memory"); return false; }
            for (size_t i = 0; i < pv->u.arr.len; i++) {
                const gdp_json_t *pr = pv->u.arr.items[i];
                if (!pr || pr->kind != GDP_JSON_ARRAY || pr->u.arr.len != 2u) {
                    dec_fail(ds, "products[i]: expected [a, b]");
                    return false;
                }
                uint64_t pa = 0, pb = 0;
                if (!dec_nat(ds, pr->u.arr.items[0], &pa, "products[i][0]") ||
                    !dec_nat(ds, pr->u.arr.items[1], &pb, "products[i][1]")) return false;
                ps[i].a = (size_t)pa;
                ps[i].b = (size_t)pb;
            }
            *out_prods = ps;
        }
    }

    *out_sqs = NULL;
    *out_nsqs = 0;
    const gdp_json_t *sv = gdp_json_obj_get(o, "squares");
    if (sv) {
        if (sv->kind != GDP_JSON_ARRAY) { dec_fail(ds, "squares: expected array"); return false; }
        *out_nsqs = sv->u.arr.len;
        if (sv->u.arr.len > 0) {
            gdp_lin_t *sqs = (gdp_lin_t *)gdp_arena_alloc(ds->arena, sv->u.arr.len * sizeof(gdp_lin_t), sizeof(void *));
            if (!sqs) { dec_fail(ds, "out of memory"); return false; }
            for (size_t i = 0; i < sv->u.arr.len; i++) {
                if (!dec_lin_json(ds, sv->u.arr.items[i], &sqs[i])) return false;
            }
            *out_sqs = sqs;
        }
    }
    return true;
}

static const gdp_tree_t *dec_tree_json(dec_state_t *ds, const gdp_json_t *v) {
    if (!v || v->kind != GDP_JSON_OBJECT) { dec_fail(ds, "tree: expected object"); return NULL; }
    gdp_tree_t *t = (gdp_tree_t *)gdp_arena_calloc(ds->arena, 1, sizeof(gdp_tree_t));
    if (!t) { dec_fail(ds, "out of memory"); return NULL; }
    if (gdp_json_obj_get(v, "split")) {
        const char *req[] = {"split", "yes", "no"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "tree(split)")) return NULL;
        t->is_split = true;
        if (!dec_lin_json(ds, gdp_json_obj_get(v, "split"), &t->split)) return NULL;
        t->yes = dec_tree_json(ds, gdp_json_obj_get(v, "yes"));
        t->no = dec_tree_json(ds, gdp_json_obj_get(v, "no"));
        return (t->yes && t->no) ? t : NULL;
    }
    const char *req[] = {"leaf"};
    const char *opt[] = {"products", "squares"};
    if (!json_obj_check_keys(ds, v, req, 1, opt, 2, "tree(leaf)")) return NULL;
    t->is_split = false;
    if (!dec_leaf_arrays(ds, v, &t->leaf, &t->n_leaf, &t->products, &t->n_products,
                         &t->squares, &t->n_squares)) return NULL;
    return t;
}

static bool dec_dag_json(dec_state_t *ds, const gdp_json_t *v, gdp_dag_cert_t *out) {
    const char *req[] = {"nodes"};
    if (!json_obj_check_keys(ds, v, req, 1, NULL, 0, "dag")) return false;
    const gdp_json_t *ns = gdp_json_obj_get(v, "nodes");
    if (!ns || ns->kind != GDP_JSON_ARRAY) { dec_fail(ds, "dag.nodes: expected array"); return false; }
    size_t n = ns->u.arr.len;
    gdp_dag_node_t *nodes = n ? (gdp_dag_node_t *)gdp_arena_calloc(ds->arena, n, sizeof(gdp_dag_node_t)) : NULL;
    if (n && !nodes) { dec_fail(ds, "out of memory"); return false; }

    for (size_t i = 0; i < n; i++) {
        const gdp_json_t *nd = ns->u.arr.items[i];
        if (!nd || nd->kind != GDP_JSON_OBJECT) { dec_fail(ds, "dag.node: expected object"); return false; }
        const gdp_json_t *kv = gdp_json_obj_get(nd, "kind");
        if (!kv || kv->kind != GDP_JSON_STRING) { dec_fail(ds, "dag.node: missing kind"); return false; }
        if (strcmp(kv->u.s.ptr, "res") == 0) {
            const char *rreq[] = {"kind", "yes", "no", "pivot"};
            if (!json_obj_check_keys(ds, nd, rreq, 4, NULL, 0, "dag.node(res)")) return false;
            uint64_t y = 0, no = 0;
            if (!dec_nat(ds, gdp_json_obj_get(nd, "yes"), &y, "dag.res.yes") ||
                !dec_nat(ds, gdp_json_obj_get(nd, "no"), &no, "dag.res.no")) return false;
            nodes[i].kind = GDP_DAG_RES;
            nodes[i].yes = (size_t)y;
            nodes[i].no = (size_t)no;
            if (!dec_lin_json(ds, gdp_json_obj_get(nd, "pivot"), &nodes[i].pivot)) return false;
        } else if (strcmp(kv->u.s.ptr, "leaf") == 0) {
            const char *lreq[] = {"kind", "lits", "leaf"};
            const char *lopt[] = {"products", "squares"};
            if (!json_obj_check_keys(ds, nd, lreq, 3, lopt, 2, "dag.node(leaf)")) return false;
            nodes[i].kind = GDP_DAG_LEAF;
            const gdp_json_t *lits_j = gdp_json_obj_get(nd, "lits");
            if (!lits_j || lits_j->kind != GDP_JSON_ARRAY) { dec_fail(ds, "dag.leaf.lits: expected array"); return false; }
            nodes[i].n_lits = lits_j->u.arr.len;
            if (lits_j->u.arr.len > 0) {
                gdp_dag_lit_t *lits = (gdp_dag_lit_t *)gdp_arena_calloc(ds->arena, lits_j->u.arr.len, sizeof(gdp_dag_lit_t));
                if (!lits) { dec_fail(ds, "out of memory"); return false; }
                for (size_t li = 0; li < lits_j->u.arr.len; li++) {
                    const gdp_json_t *lj = lits_j->u.arr.items[li];
                    const char *litreq[] = {"lin", "holds"};
                    if (!json_obj_check_keys(ds, lj, litreq, 2, NULL, 0, "dag.lit")) return false;
                    if (!dec_lin_json(ds, gdp_json_obj_get(lj, "lin"), &lits[li].lin)) return false;
                    const gdp_json_t *hv = gdp_json_obj_get(lj, "holds");
                    if (!hv || hv->kind != GDP_JSON_BOOL) { dec_fail(ds, "dag.lit.holds: expected bool"); return false; }
                    lits[li].holds = hv->u.b;
                }
                nodes[i].lits = lits;
            }
            if (!dec_leaf_arrays(ds, nd, &nodes[i].leaf, &nodes[i].n_leaf,
                                 &nodes[i].products, &nodes[i].n_products,
                                 &nodes[i].squares, &nodes[i].n_squares)) return false;
        } else {
            dec_fail(ds, "dag.node: unknown kind");
            return false;
        }
    }
    out->nodes = nodes;
    out->n_nodes = n;
    return true;
}

/* Rational QE/QC decoders */
static bool dec_rat_json(dec_state_t *ds, const gdp_json_t *v, gdp_rat_t *out) {
    const char *req[] = {"num", "den"};
    if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "rat")) return false;
    const gdp_json_t *nv = gdp_json_obj_get(v, "num");
    const gdp_json_t *dv = gdp_json_obj_get(v, "den");
    if (!nv || nv->kind != GDP_JSON_STRING || !dv || dv->kind != GDP_JSON_STRING) {
        dec_fail(ds, "rat: num/den must be decimal strings");
        return false;
    }
    if (!gdp_bi_parse_dec(ds->arena, nv->u.s.ptr, nv->u.s.len, &out->num) ||
        !gdp_bi_parse_dec(ds->arena, dv->u.s.ptr, dv->u.s.len, &out->den) ||
        !gdp_bi_is_pos(&out->den)) {
        dec_fail(ds, "rat: invalid numerator or non-positive denominator");
        return false;
    }
    return true;
}

static const gdp_qe_t *dec_qe_json(dec_state_t *ds, const gdp_json_t *v);
static const gdp_qc_t *dec_qc_json(dec_state_t *ds, const gdp_json_t *v);

static const gdp_qe_t *dec_qe_json(dec_state_t *ds, const gdp_json_t *v) {
    if (!v || v->kind != GDP_JSON_OBJECT) { dec_fail(ds, "qterm: expected object"); return NULL; }
    const gdp_json_t *opv = gdp_json_obj_get(v, "op");
    if (!opv || opv->kind != GDP_JSON_STRING) { dec_fail(ds, "qterm: missing op"); return NULL; }
    const char *op = opv->u.s.ptr;
    gdp_qe_t *e = (gdp_qe_t *)gdp_arena_calloc(ds->arena, 1, sizeof(gdp_qe_t));
    if (!e) return NULL;
    if (strcmp(op, "var") == 0) {
        const char *req[] = {"op", "name"};
        if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "qterm(var)")) return NULL;
        e->op = GDP_QE_VAR;
        e->name = dec_name(ds, gdp_json_obj_get(v, "name"), "qterm.name");
        return e->name ? e : NULL;
    }
    if (strcmp(op, "const") == 0) {
        const char *req[] = {"op", "q"};
        if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "qterm(const)")) return NULL;
        e->op = GDP_QE_CONST;
        return dec_rat_json(ds, gdp_json_obj_get(v, "q"), &e->q) ? e : NULL;
    }
    if (strcmp(op, "add") == 0 || strcmp(op, "sub") == 0 || strcmp(op, "min") == 0 || strcmp(op, "max") == 0) {
        const char *req[] = {"op", "a", "b"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "qterm(binop)")) return NULL;
        e->op = (op[0] == 'a') ? GDP_QE_ADD : (op[0] == 's') ? GDP_QE_SUB
              : (op[1] == 'i') ? GDP_QE_MIN : GDP_QE_MAX;
        e->a = dec_qe_json(ds, gdp_json_obj_get(v, "a"));
        e->b = dec_qe_json(ds, gdp_json_obj_get(v, "b"));
        return (e->a && e->b) ? e : NULL;
    }
    if (strcmp(op, "mul") == 0) {
        const char *req[] = {"op", "k", "a"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "qterm(mul)")) return NULL;
        e->op = GDP_QE_MUL;
        if (!dec_rat_json(ds, gdp_json_obj_get(v, "k"), &e->q)) return NULL;
        e->a = dec_qe_json(ds, gdp_json_obj_get(v, "a"));
        return e->a ? e : NULL;
    }
    if (strcmp(op, "if") == 0) {
        const char *req[] = {"op", "c", "then", "else"};
        if (!json_obj_check_keys(ds, v, req, 4, NULL, 0, "qterm(if)")) return NULL;
        e->op = GDP_QE_IF;
        e->cond = dec_qc_json(ds, gdp_json_obj_get(v, "c"));
        e->a = dec_qe_json(ds, gdp_json_obj_get(v, "then"));
        e->b = dec_qe_json(ds, gdp_json_obj_get(v, "else"));
        return (e->cond && e->a && e->b) ? e : NULL;
    }
    dec_fail(ds, "qterm: unsupported op");
    return NULL;
}

static const gdp_qc_t *dec_qc_json(dec_state_t *ds, const gdp_json_t *v) {
    if (!v || v->kind != GDP_JSON_OBJECT) { dec_fail(ds, "qcond: expected object"); return NULL; }
    const gdp_json_t *opv = gdp_json_obj_get(v, "op");
    if (!opv || opv->kind != GDP_JSON_STRING) { dec_fail(ds, "qcond: missing op"); return NULL; }
    const char *op = opv->u.s.ptr;
    gdp_qc_t *c = (gdp_qc_t *)gdp_arena_calloc(ds->arena, 1, sizeof(gdp_qc_t));
    if (!c) return NULL;
    if (strcmp(op, "<") == 0 || strcmp(op, "<=") == 0 || strcmp(op, "=") == 0) {
        const char *req[] = {"op", "a", "b"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "qcond(cmp)")) return NULL;
        c->op = (op[0] == '=') ? GDP_QC_EQ : (op[1] == '=') ? GDP_QC_LE : GDP_QC_LT;
        c->a = dec_qe_json(ds, gdp_json_obj_get(v, "a"));
        c->b = dec_qe_json(ds, gdp_json_obj_get(v, "b"));
        return (c->a && c->b) ? c : NULL;
    }
    if (strcmp(op, "and") == 0 || strcmp(op, "or") == 0) {
        const char *req[] = {"op", "a", "b"};
        if (!json_obj_check_keys(ds, v, req, 3, NULL, 0, "qcond(and/or)")) return NULL;
        c->op = (op[0] == 'a') ? GDP_QC_AND : GDP_QC_OR;
        c->ca = dec_qc_json(ds, gdp_json_obj_get(v, "a"));
        c->cb = dec_qc_json(ds, gdp_json_obj_get(v, "b"));
        return (c->ca && c->cb) ? c : NULL;
    }
    if (strcmp(op, "not") == 0) {
        const char *req[] = {"op", "x"};
        if (!json_obj_check_keys(ds, v, req, 2, NULL, 0, "qcond(not)")) return NULL;
        c->op = GDP_QC_NOT;
        c->ca = dec_qc_json(ds, gdp_json_obj_get(v, "x"));
        return c->ca ? c : NULL;
    }
    dec_fail(ds, "qcond: unsupported op");
    return NULL;
}

/* --- Strict resolved(doc) + same_json round-trip guard --- */

static gdp_json_t *json_resolve_cols(gdp_arena_t *a, const gdp_json_t *node,
                                     const gdp_json_t *const *cols, size_t n_cols, bool drop_top_cols) {
    if (!node) return NULL;
    if (node->kind == GDP_JSON_ARRAY) {
        gdp_json_t *out = (gdp_json_t *)gdp_arena_calloc(a, 1, sizeof(gdp_json_t));
        if (!out) return NULL;
        out->kind = GDP_JSON_ARRAY;
        out->u.arr.len = node->u.arr.len;
        if (node->u.arr.len > 0) {
            out->u.arr.items = (gdp_json_t **)gdp_arena_alloc(a, node->u.arr.len * sizeof(gdp_json_t *), sizeof(void *));
            if (!out->u.arr.items) return NULL;
            for (size_t i = 0; i < node->u.arr.len; i++) {
                out->u.arr.items[i] = json_resolve_cols(a, node->u.arr.items[i], cols, n_cols, false);
            }
        }
        return out;
    }
    if (node->kind == GDP_JSON_OBJECT) {
        if (!drop_top_cols && node->u.obj.len == 1u &&
            strcmp(node->u.obj.entries[0].key, "col") == 0 &&
            node->u.obj.entries[0].val->kind == GDP_JSON_INT) {
            int64_t ci = node->u.obj.entries[0].val->u.i;
            gdp_json_t *out = (gdp_json_t *)gdp_arena_calloc(a, 1, sizeof(gdp_json_t));
            gdp_json_kv_t *kv = (gdp_json_kv_t *)gdp_arena_calloc(a, 1, sizeof(gdp_json_kv_t));
            if (!out || !kv) return NULL;
            out->kind = GDP_JSON_OBJECT;
            out->u.obj.entries = kv;
            out->u.obj.len = 1;
            kv[0].key = gdp_arena_strdup(a, "col");
            kv[0].key_len = 3;
            if (ci >= 0 && (size_t)ci < n_cols) {
                kv[0].val = (gdp_json_t *)cols[ci];
            } else {
                gdp_json_t *nv = (gdp_json_t *)gdp_arena_calloc(a, 1, sizeof(gdp_json_t));
                nv->kind = GDP_JSON_NULL;
                kv[0].val = nv;
            }
            return out;
        }
        gdp_json_t *out = (gdp_json_t *)gdp_arena_calloc(a, 1, sizeof(gdp_json_t));
        if (!out) return NULL;
        out->kind = GDP_JSON_OBJECT;
        size_t cap = node->u.obj.len;
        gdp_json_kv_t *ents = cap ? (gdp_json_kv_t *)gdp_arena_alloc(a, cap * sizeof(gdp_json_kv_t), sizeof(void *)) : NULL;
        size_t n = 0;
        for (size_t i = 0; i < node->u.obj.len; i++) {
            if (drop_top_cols && strcmp(node->u.obj.entries[i].key, "columns") == 0) continue;
            ents[n].key = node->u.obj.entries[i].key;
            ents[n].key_len = node->u.obj.entries[i].key_len;
            ents[n].val = json_resolve_cols(a, node->u.obj.entries[i].val, cols, n_cols, false);
            n++;
        }
        out->u.obj.entries = n ? ents : NULL;
        out->u.obj.len = n;
        return out;
    }
    return (gdp_json_t *)node;
}

/* Re-encoder helpers for strict round-trip verification */
static void sb_enc_e_interchange(gdp_sb_t *sb, const gdp_e_t *e);
static void sb_enc_c_interchange(gdp_sb_t *sb, const gdp_c_t *c);

static void sb_enc_e_interchange(gdp_sb_t *sb, const gdp_e_t *e) {
    sb_putc(sb, '{');
    switch (e->op) {
        case GDP_E_VAR:
            sb_puts(sb, "\"op\":\"var\",\"name\":");
            sb_put_json_str(sb, e->name, strlen(e->name));
            break;
        case GDP_E_CONST:
            sb_puts(sb, "\"op\":\"const\",\"value\":");
            sb_put_u64(sb, e->val);
            break;
        case GDP_E_ADD: case GDP_E_SUB: case GDP_E_MIN: case GDP_E_MAX: case GDP_E_PROD: {
            const char *op = (e->op == GDP_E_ADD) ? "add" : (e->op == GDP_E_SUB) ? "sub"
                           : (e->op == GDP_E_MIN) ? "min" : (e->op == GDP_E_MAX) ? "max" : "prod";
            sb_puts(sb, "\"op\":\""); sb_puts(sb, op); sb_puts(sb, "\",\"a\":");
            sb_enc_e_interchange(sb, e->a);
            sb_puts(sb, ",\"b\":");
            sb_enc_e_interchange(sb, e->b);
            break;
        }
        case GDP_E_MUL:
            sb_puts(sb, "\"op\":\"mul\",\"k\":");
            sb_put_u64(sb, e->val);
            sb_puts(sb, ",\"a\":");
            sb_enc_e_interchange(sb, e->a);
            break;
        case GDP_E_IF:
            sb_puts(sb, "\"op\":\"if\",\"c\":");
            sb_enc_c_interchange(sb, e->cond);
            sb_puts(sb, ",\"then\":");
            sb_enc_e_interchange(sb, e->a);
            sb_puts(sb, ",\"else\":");
            sb_enc_e_interchange(sb, e->b);
            break;
        case GDP_E_GET:
            sb_puts(sb, "\"op\":\"get\",\"map\":");
            sb_put_json_str(sb, e->name, strlen(e->name));
            sb_puts(sb, ",\"key\":");
            sb_enc_e_interchange(sb, e->a);
            break;
        case GDP_E_TUP:
            sb_puts(sb, "\"op\":\"tup\",\"a\":");
            sb_enc_e_interchange(sb, e->a);
            sb_puts(sb, ",\"b\":");
            sb_enc_e_interchange(sb, e->b);
            break;
        case GDP_E_PROJ:
            sb_puts(sb, "\"op\":\"proj\",\"k\":");
            sb_put_u64(sb, e->val);
            sb_puts(sb, ",\"a\":");
            sb_enc_e_interchange(sb, e->a);
            break;
    }
    sb_putc(sb, '}');
}

static void sb_enc_c_interchange(gdp_sb_t *sb, const gdp_c_t *c) {
    sb_putc(sb, '{');
    switch (c->op) {
        case GDP_C_LT: case GDP_C_LE: case GDP_C_EQ: {
            const char *op = (c->op == GDP_C_LT) ? "<" : (c->op == GDP_C_LE) ? "<=" : "=";
            sb_puts(sb, "\"op\":\""); sb_puts(sb, op); sb_puts(sb, "\",\"a\":");
            sb_enc_e_interchange(sb, c->a);
            sb_puts(sb, ",\"b\":");
            sb_enc_e_interchange(sb, c->b);
            break;
        }
        case GDP_C_AND: case GDP_C_OR:
            sb_puts(sb, "\"op\":\""); sb_puts(sb, c->op == GDP_C_AND ? "and" : "or");
            sb_puts(sb, "\",\"xs\":[");
            for (size_t i = 0; i < c->n_xs; i++) {
                if (i > 0) sb_putc(sb, ',');
                sb_enc_c_interchange(sb, c->xs[i]);
            }
            sb_putc(sb, ']');
            break;
        case GDP_C_NOT:
            sb_puts(sb, "\"op\":\"not\",\"x\":");
            sb_enc_c_interchange(sb, c->x);
            break;
        case GDP_C_FLAG:
            sb_puts(sb, "\"op\":\"flag\",\"name\":");
            sb_put_json_str(sb, c->name, strlen(c->name));
            break;
        case GDP_C_ALL:
            sb_puts(sb, "\"op\":\"all\",\"key\":");
            sb_put_json_str(sb, c->name, strlen(c->name));
            if (c->n_keys > 0) {
                sb_puts(sb, ",\"keys\":[");
                for (size_t i = 0; i < c->n_keys; i++) {
                    if (i > 0) sb_putc(sb, ',');
                    sb_put_json_str(sb, c->keys[i], strlen(c->keys[i]));
                }
                sb_putc(sb, ']');
            }
            sb_puts(sb, ",\"c\":");
            sb_enc_c_interchange(sb, c->x);
            if (c->witness) {
                sb_puts(sb, ",\"witness\":");
                sb_enc_e_interchange(sb, c->witness);
            }
            break;
    }
    sb_putc(sb, '}');
}

static void sb_enc_lin_interchange(gdp_sb_t *sb, const kern_ctx_t *ctx, const gdp_lin_t *l);

static void sb_enc_atom_interchange(gdp_sb_t *sb, const kern_ctx_t *ctx, const char *key) {
    const gdp_e_t *col_e = ctx_column_term(ctx, key);
    if (col_e) {
        sb_puts(sb, "{\"col\":");
        sb_enc_e_interchange(sb, col_e);
        sb_putc(sb, '}');
        return;
    }
    if (is_monomial_name(key)) {
        gdp_arena_t tmp;
        gdp_arena_init_heap(&tmp, 1024u * 1024u);
        size_t nf = 0;
        char **fs = factors_of(&tmp, key, &nf);
        sb_puts(sb, "{\"mono\":[");
        for (size_t i = 0; i < nf; i++) {
            if (i > 0) sb_putc(sb, ',');
            sb_enc_atom_interchange(sb, ctx, fs[i]);
        }
        sb_puts(sb, "]}");
        gdp_arena_destroy(&tmp);
        return;
    }
    if (is_cell_name(key)) {
        gdp_arena_t tmp;
        gdp_arena_init_heap(&tmp, 1024u * 1024u);
        const char *open = strchr(key, '[');
        size_t slen = strlen(key);
        size_t mlen = (size_t)(open - key);
        char *inner = gdp_arena_strndup(&tmp, open + 1, slen - mlen - 2u);
        gdp_lin_t klin = parse_cell_key_lin(&tmp, inner ? inner : "");
        sb_puts(sb, "{\"cell\":");
        sb_put_json_str(sb, key, mlen);
        sb_puts(sb, ",\"key\":");
        sb_enc_lin_interchange(sb, ctx, &klin);
        sb_putc(sb, '}');
        gdp_arena_destroy(&tmp);
        return;
    }
    sb_put_json_str(sb, key, strlen(key));
}

static void sb_enc_lin_interchange(gdp_sb_t *sb, const kern_ctx_t *ctx, const gdp_lin_t *l) {
    sb_putc(sb, '[');
    if (lin_has_key(l, "1")) sb_put_i64(sb, lin_const(l));
    else sb_puts(sb, "null");
    for (size_t i = 0; i < l->len; i++) {
        if (strcmp(l->terms[i].key, "1") == 0) continue;
        sb_puts(sb, ",[");
        sb_put_i64(sb, l->terms[i].coef);
        sb_putc(sb, ',');
        sb_enc_atom_interchange(sb, ctx, l->terms[i].key);
        sb_putc(sb, ']');
    }
    sb_putc(sb, ']');
}

static void sb_enc_step_interchange(gdp_sb_t *sb, const gdp_step_t *s) {
    if (s->kind == GDP_STEP_INPUT) {
        sb_puts(sb, "[\"input\",");
        sb_put_u64(sb, (uint64_t)s->index);
        sb_putc(sb, ']');
    } else if (s->kind == GDP_STEP_COMBINE) {
        sb_puts(sb, "[\"combine\",");
        if (s->index == SIZE_MAX) sb_puts(sb, "-1"); else sb_put_u64(sb, (uint64_t)s->index);
        sb_putc(sb, ',');
        if (s->b == SIZE_MAX) sb_puts(sb, "-1"); else sb_put_u64(sb, (uint64_t)s->b);
        sb_putc(sb, ',');
        sb_put_i64(sb, s->ma);
        sb_putc(sb, ',');
        sb_put_i64(sb, s->mb);
        sb_putc(sb, ']');
    } else {
        sb_puts(sb, "[\"cut\",");
        if (s->index == SIZE_MAX) sb_puts(sb, "-1"); else sb_put_u64(sb, (uint64_t)s->index);
        sb_putc(sb, ',');
        sb_put_i64(sb, s->ma);
        sb_putc(sb, ']');
    }
}

static void sb_enc_tree_interchange(gdp_sb_t *sb, const kern_ctx_t *ctx, const gdp_tree_t *t,
                                    bool had_prods, bool had_sqs) {
    if (t->is_split) {
        sb_puts(sb, "{\"split\":");
        sb_enc_lin_interchange(sb, ctx, &t->split);
        sb_puts(sb, ",\"yes\":");
        sb_enc_tree_interchange(sb, ctx, t->yes, false, false);
        sb_puts(sb, ",\"no\":");
        sb_enc_tree_interchange(sb, ctx, t->no, false, false);
        sb_putc(sb, '}');
    } else {
        sb_puts(sb, "{\"leaf\":[");
        for (size_t i = 0; i < t->n_leaf; i++) {
            if (i > 0) sb_putc(sb, ',');
            sb_enc_step_interchange(sb, &t->leaf[i]);
        }
        sb_putc(sb, ']');
        if (had_prods || t->n_products > 0) {
            sb_puts(sb, ",\"products\":[");
            for (size_t i = 0; i < t->n_products; i++) {
                if (i > 0) sb_putc(sb, ',');
                sb_putc(sb, '[');
                sb_put_u64(sb, (uint64_t)t->products[i].a);
                sb_putc(sb, ',');
                sb_put_u64(sb, (uint64_t)t->products[i].b);
                sb_putc(sb, ']');
            }
            sb_putc(sb, ']');
        }
        if (had_sqs || t->n_squares > 0) {
            sb_puts(sb, ",\"squares\":[");
            for (size_t i = 0; i < t->n_squares; i++) {
                if (i > 0) sb_putc(sb, ',');
                sb_enc_lin_interchange(sb, ctx, &t->squares[i]);
            }
            sb_putc(sb, ']');
        }
        sb_putc(sb, '}');
    }
}

/* --- Native C23 `laws` machine obligations (supports state, maps, flags, pre, assume, forall) --- */

typedef struct law_map_write {
    const char *map;
    bool is_each;
    const char *each_var;
    const gdp_e_t *key;
    const gdp_e_t *value;
} law_map_write_t;

typedef struct law_machine {
    const char *name;
    const char **params;
    size_t n_params;
    const char **inputs;
    size_t n_inputs;
    const char **state_names;
    const gdp_e_t **state_init;
    size_t n_state;
    const char **map_names;
    uint64_t *map_defaults;
    size_t n_maps;
    const char **flag_names;
    const gdp_c_t **flag_conds;
    size_t n_flags;
    const char **step_state_names;
    const gdp_e_t **step_state_exprs;
    size_t n_step_state;
    law_map_write_t *step_maps;
    size_t n_step_maps;
    const gdp_c_t *pre;
    const gdp_c_t *assume;
} law_machine_t;

typedef struct law_def {
    const char *name;
    const gdp_c_t *holds;
    const char *forall;
} law_def_t;

typedef struct law_inst_entry {
    const char *law_name;
    const gdp_e_t **keys;
    size_t n_keys;
} law_inst_entry_t;

typedef struct law_inst_map {
    const char *for_law;
    law_inst_entry_t *entries;
    size_t n_entries;
} law_inst_map_t;

typedef struct law_tree_entry {
    const char *goal_name;
    const gdp_tree_t *tree;
} law_tree_entry_t;

typedef struct subst_ctx {
    gdp_arena_t *a;
    const char * const *var_keys;
    const gdp_e_t * const *var_vals;
    size_t n_vars;
    const char * const *flag_keys;
    const gdp_c_t * const *flag_vals;
    size_t n_flags;
    /* Map substitutions: either const default (is_const=true) or step map write */
    const char * const *map_const_names;
    const uint64_t *map_const_vals;
    size_t n_map_const;
    const law_map_write_t *map_writes;
    size_t n_map_writes;
} subst_ctx_t;

static const gdp_c_t *subst_c(const subst_ctx_t *s, const gdp_c_t *c, bool *ok);

static const gdp_e_t *subst_e(const subst_ctx_t *s, const gdp_e_t *e, bool *ok) {
    if (!e || !*ok) return NULL;
    gdp_arena_t *a = s->a;
    switch (e->op) {
        case GDP_E_VAR:
            for (size_t i = 0; i < s->n_vars; i++) {
                if (strcmp(s->var_keys[i], e->name) == 0) return s->var_vals[i];
            }
            return e;
        case GDP_E_CONST:
            return e;
        case GDP_E_MUL:
            return gdp_e_mul(a, e->val, subst_e(s, e->a, ok));
        case GDP_E_ADD:
            return gdp_e_add(a, subst_e(s, e->a, ok), subst_e(s, e->b, ok));
        case GDP_E_SUB:
            return gdp_e_sub(a, subst_e(s, e->a, ok), subst_e(s, e->b, ok));
        case GDP_E_MIN:
            return gdp_e_min(a, subst_e(s, e->a, ok), subst_e(s, e->b, ok));
        case GDP_E_MAX:
            return gdp_e_max(a, subst_e(s, e->a, ok), subst_e(s, e->b, ok));
        case GDP_E_PROD:
            return gdp_e_prod(a, subst_e(s, e->a, ok), subst_e(s, e->b, ok));
        case GDP_E_IF:
            return gdp_e_if(a, subst_c(s, e->cond, ok), subst_e(s, e->a, ok), subst_e(s, e->b, ok));
        case GDP_E_GET: {
            const gdp_e_t *k = subst_e(s, e->a, ok);
            if (!*ok) return NULL;
            for (size_t i = 0; i < s->n_map_const; i++) {
                if (strcmp(s->map_const_names[i], e->name) == 0) {
                    return gdp_e_const(a, s->map_const_vals[i]);
                }
            }
            for (size_t i = 0; i < s->n_map_writes; i++) {
                if (strcmp(s->map_writes[i].map, e->name) == 0) {
                    const law_map_write_t *w = &s->map_writes[i];
                    if (w->is_each) {
                        subst_ctx_t sub = {a, &w->each_var, &k, 1, s->flag_keys, s->flag_vals, s->n_flags,
                                           NULL, NULL, 0, NULL, 0};
                        return subst_e(&sub, w->value, ok);
                    }
                    const gdp_e_t *prev = gdp_e_get(a, e->name, k);
                    return gdp_e_if(a, gdp_c_eq(a, k, w->key), w->value, prev);
                }
            }
            return gdp_e_get(a, e->name, k);
        }
        case GDP_E_TUP:
            return gdp_e_tup(a, subst_e(s, e->a, ok), subst_e(s, e->b, ok));
        case GDP_E_PROJ: {
            const gdp_e_t *inner = subst_e(s, e->a, ok);
            if (!*ok || !inner) return NULL;
            if (inner->op == GDP_E_TUP) {
                return (e->val == 0u) ? inner->a : inner->b;
            }
            return gdp_e_proj(a, (uint8_t)e->val, inner);
        }
    }
    *ok = false;
    return NULL;
}

static const gdp_c_t *subst_c(const subst_ctx_t *s, const gdp_c_t *c, bool *ok) {
    if (!c || !*ok) return NULL;
    gdp_arena_t *a = s->a;
    switch (c->op) {
        case GDP_C_FLAG:
            for (size_t i = 0; i < s->n_flags; i++) {
                if (strcmp(s->flag_keys[i], c->name) == 0) return s->flag_vals[i];
            }
            *ok = false;
            return NULL;
        case GDP_C_NOT:
            return gdp_c_not(a, subst_c(s, c->x, ok));
        case GDP_C_LT:
            return gdp_c_lt(a, subst_e(s, c->a, ok), subst_e(s, c->b, ok));
        case GDP_C_LE:
            return gdp_c_le(a, subst_e(s, c->a, ok), subst_e(s, c->b, ok));
        case GDP_C_EQ:
            return gdp_c_eq(a, subst_e(s, c->a, ok), subst_e(s, c->b, ok));
        case GDP_C_AND:
        case GDP_C_OR: {
            const gdp_c_t **xs = c->n_xs ? (const gdp_c_t **)gdp_arena_alloc(a, c->n_xs * sizeof(const gdp_c_t *), sizeof(void *)) : NULL;
            for (size_t i = 0; i < c->n_xs; i++) xs[i] = subst_c(s, c->xs[i], ok);
            return c->op == GDP_C_AND ? gdp_c_and(a, xs, c->n_xs) : gdp_c_or(a, xs, c->n_xs);
        }
        case GDP_C_ALL:
            *ok = false;
            return NULL;
    }
    *ok = false;
    return NULL;
}

static bool check_laws_cert(kern_ctx_t *ctx, const law_machine_t *m,
                            const law_def_t *laws, size_t n_laws,
                            const law_inst_map_t *insts, size_t n_insts,
                            const law_tree_entry_t *trees, size_t n_trees) {
    gdp_arena_t *a = ctx->arena;
    /* Inline flags in order (non-cyclic, non-quantified) */
    const char **fkeys = m->n_flags ? (const char **)gdp_arena_alloc(a, m->n_flags * sizeof(const char *), sizeof(void *)) : NULL;
    const gdp_c_t **fvals = m->n_flags ? (const gdp_c_t **)gdp_arena_alloc(a, m->n_flags * sizeof(const gdp_c_t *), sizeof(void *)) : NULL;
    size_t n_resolved_flags = 0;
    for (size_t pass = 0; pass < m->n_flags && n_resolved_flags < m->n_flags; pass++) {
        for (size_t i = 0; i < m->n_flags; i++) {
            bool done = false;
            for (size_t j = 0; j < n_resolved_flags; j++) {
                if (strcmp(fkeys[j], m->flag_names[i]) == 0) { done = true; break; }
            }
            if (done) continue;
            bool ok = true;
            subst_ctx_t fs = {a, NULL, NULL, 0, fkeys, fvals, n_resolved_flags, NULL, NULL, 0, NULL, 0};
            const gdp_c_t *inlined = subst_c(&fs, m->flag_conds[i], &ok);
            if (ok && inlined) {
                fkeys[n_resolved_flags] = m->flag_names[i];
                fvals[n_resolved_flags] = inlined;
                n_resolved_flags++;
            }
        }
    }
    if (n_resolved_flags != m->n_flags) return false;

    subst_ctx_t flag_sub = {a, NULL, NULL, 0, fkeys, fvals, n_resolved_flags, NULL, NULL, 0, NULL, 0};
    bool ok = true;
    const gdp_e_t **u_state = m->n_step_state ? (const gdp_e_t **)gdp_arena_alloc(a, m->n_step_state * sizeof(const gdp_e_t *), sizeof(void *)) : NULL;
    for (size_t i = 0; i < m->n_step_state; i++) {
        u_state[i] = subst_e(&flag_sub, m->step_state_exprs[i], &ok);
        if (!ok) return false;
    }
    law_map_write_t *u_maps = m->n_step_maps ? (law_map_write_t *)gdp_arena_alloc(a, m->n_step_maps * sizeof(law_map_write_t), sizeof(void *)) : NULL;
    for (size_t i = 0; i < m->n_step_maps; i++) {
        u_maps[i] = m->step_maps[i];
        if (!u_maps[i].is_each) u_maps[i].key = subst_e(&flag_sub, u_maps[i].key, &ok);
        u_maps[i].value = subst_e(&flag_sub, u_maps[i].value, &ok);
        if (!ok) return false;
    }
    const gdp_c_t *inlined_assume = m->assume ? subst_c(&flag_sub, m->assume, &ok) : NULL;
    if (!ok) return false;

    subst_ctx_t start_sub = {a, m->state_names, m->state_init, m->n_state, NULL, NULL, 0,
                             m->map_names, m->map_defaults, m->n_maps, NULL, 0};
    subst_ctx_t step_sub = {a, m->step_state_names, u_state, m->n_step_state, NULL, NULL, 0,
                            NULL, NULL, 0, u_maps, m->n_step_maps};

    for (size_t li = 0; li < n_laws; li++) {
        const law_def_t *law = &laws[li];
        const gdp_c_t *p = law->holds;
        if (law->forall) {
            gdp_sb_t sb;
            sb_init(&sb);
            sb_puts(&sb, law->forall);
            sb_putc(&sb, '#');
            char *sk = sb_finish_arena(&sb, a, NULL);
            const gdp_e_t *skv = gdp_e_var(a, sk);
            subst_ctx_t sk_sub = {a, &law->forall, &skv, 1, NULL, NULL, 0, NULL, NULL, 0, NULL, 0};
            p = subst_c(&sk_sub, law->holds, &ok);
            if (!ok) return false;
        }

        /* @start goal */
        gdp_sb_t sb_st;
        sb_init(&sb_st);
        sb_puts(&sb_st, law->name);
        sb_puts(&sb_st, " @start");
        char *start_name = sb_finish_arena(&sb_st, a, NULL);
        const gdp_tree_t *start_tree = NULL;
        for (size_t ti = 0; ti < n_trees; ti++) {
            if (strcmp(trees[ti].goal_name, start_name) == 0) { start_tree = trees[ti].tree; break; }
        }
        if (!start_tree) return false;

        const gdp_c_t *start_concl = subst_c(&start_sub, p, &ok);
        if (!ok) return false;
        const gdp_c_t *start_hyps[2];
        size_t n_start_hyps = 0;
        if (m->pre) start_hyps[n_start_hyps++] = m->pre;
        start_hyps[n_start_hyps++] = gdp_c_not(a, start_concl);
        gdp_goal_t sg = {start_name, start_hyps, n_start_hyps};
        if (!check_goal_with_ctx(ctx, &sg, start_tree)) return false;

        /* @step goal */
        gdp_sb_t sb_sp;
        sb_init(&sb_sp);
        sb_puts(&sb_sp, law->name);
        sb_puts(&sb_sp, " @step");
        char *step_name = sb_finish_arena(&sb_sp, a, NULL);
        const gdp_tree_t *step_tree = NULL;
        for (size_t ti = 0; ti < n_trees; ti++) {
            if (strcmp(trees[ti].goal_name, step_name) == 0) { step_tree = trees[ti].tree; break; }
        }
        if (!step_tree) return false;

        const law_inst_map_t *linst = NULL;
        for (size_t ii = 0; ii < n_insts; ii++) {
            if (strcmp(insts[ii].for_law, law->name) == 0) { linst = &insts[ii]; break; }
        }
        /* Assemble step hypotheses: pre, assume, assumed(laws, linst), not(subst(p, step_sub)) */
        size_t cap_hyps = 4u + n_laws;
        if (linst) {
            for (size_t ei = 0; ei < linst->n_entries; ei++) cap_hyps += linst->entries[ei].n_keys;
        }
        const gdp_c_t **step_hyps = (const gdp_c_t **)gdp_arena_alloc(a, cap_hyps * sizeof(const gdp_c_t *), sizeof(void *));
        if (!step_hyps) return false;
        size_t n_sh = 0;
        if (m->pre) step_hyps[n_sh++] = m->pre;
        if (inlined_assume) step_hyps[n_sh++] = inlined_assume;
        for (size_t al = 0; al < n_laws; al++) {
            if (!laws[al].forall) {
                step_hyps[n_sh++] = laws[al].holds;
            } else if (linst) {
                for (size_t ei = 0; ei < linst->n_entries; ei++) {
                    if (strcmp(linst->entries[ei].law_name, laws[al].name) != 0) continue;
                    for (size_t ki = 0; ki < linst->entries[ei].n_keys; ki++) {
                        const gdp_e_t *kv = linst->entries[ei].keys[ki];
                        subst_ctx_t ksub = {a, &laws[al].forall, &kv, 1, NULL, NULL, 0, NULL, NULL, 0, NULL, 0};
                        step_hyps[n_sh++] = subst_c(&ksub, laws[al].holds, &ok);
                        if (!ok) return false;
                    }
                }
            }
        }
        const gdp_c_t *step_concl = subst_c(&step_sub, p, &ok);
        if (!ok) return false;
        step_hyps[n_sh++] = gdp_c_not(a, step_concl);
        gdp_goal_t stg = {step_name, step_hyps, n_sh};
        if (!check_goal_with_ctx(ctx, &stg, step_tree)) return false;
    }
    return true;
}

static void sb_append_json_raw(gdp_sb_t *sb, const gdp_json_t *v) {
    if (!v) { sb_puts(sb, "null"); return; }
    switch (v->kind) {
        case GDP_JSON_NULL: sb_puts(sb, "null"); break;
        case GDP_JSON_BOOL: sb_puts(sb, v->u.b ? "true" : "false"); break;
        case GDP_JSON_INT:  sb_put_i64(sb, v->u.i); break;
        case GDP_JSON_DOUBLE: {
            char buf[64];
            snprintf(buf, sizeof(buf), "%.17g", v->u.d);
            sb_puts(sb, buf);
            break;
        }
        case GDP_JSON_STRING: sb_put_json_str(sb, v->u.s.ptr, v->u.s.len); break;
        case GDP_JSON_ARRAY:
            sb_putc(sb, '[');
            for (size_t i = 0; i < v->u.arr.len; i++) {
                if (i > 0) sb_putc(sb, ',');
                sb_append_json_raw(sb, v->u.arr.items[i]);
            }
            sb_putc(sb, ']');
            break;
        case GDP_JSON_OBJECT:
            sb_putc(sb, '{');
            for (size_t i = 0; i < v->u.obj.len; i++) {
                if (i > 0) sb_putc(sb, ',');
                sb_put_json_str(sb, v->u.obj.entries[i].key, v->u.obj.entries[i].key_len);
                sb_putc(sb, ':');
                sb_append_json_raw(sb, v->u.obj.entries[i].val);
            }
            sb_putc(sb, '}');
            break;
    }
}

bool gdp_check_interchange_json(const char *json_bytes, size_t json_len,
                                gdp_arena_t *arena, gdp_report_t *out_report) {
    if (!out_report) return false;
    memset(out_report, 0, sizeof(*out_report));
    if (!json_bytes || !arena) {
        out_report->malformed = "null input";
        return false;
    }
    gdp_sha256_hex((const uint8_t *)json_bytes, json_len, out_report->sha256);

    char jerr[256];
    gdp_json_t *doc = NULL;
    if (!gdp_json_parse(json_bytes, json_len, arena, &doc, jerr, sizeof(jerr))) {
        out_report->malformed = gdp_arena_strdup(arena, jerr);
        return false;
    }
    if (doc->kind != GDP_JSON_OBJECT) {
        out_report->malformed = "document: expected a JSON object";
        return false;
    }
    const gdp_json_t *fmt = gdp_json_obj_get(doc, "format");
    const gdp_json_t *ver = gdp_json_obj_get(doc, "version");
    const gdp_json_t *kind_j = gdp_json_obj_get(doc, "kind");
    if (!fmt || fmt->kind != GDP_JSON_STRING || strcmp(fmt->u.s.ptr, GDP_INTERCHANGE_FORMAT) != 0) {
        out_report->malformed = "format: expected \"gdp-wired-interchange\"";
        return false;
    }
    if (!ver || ver->kind != GDP_JSON_STRING ||
        (strcmp(ver->u.s.ptr, "1.0") != 0 && strcmp(ver->u.s.ptr, "1.1") != 0 &&
         strcmp(ver->u.s.ptr, "1.2") != 0)) {
        out_report->malformed = "version: expected 1.0, 1.1, or 1.2";
        return false;
    }
    if (!kind_j || kind_j->kind != GDP_JSON_STRING) {
        out_report->malformed = "kind: expected a string";
        return false;
    }
    const char *version = ver->u.s.ptr;
    const char *kind = kind_j->u.s.ptr;
    out_report->version = version;
    out_report->kind = kind;

    if (strcmp(kind, "dagGoals") == 0 && strcmp(version, "1.2") != 0) {
        out_report->malformed = "kind: dagGoals requires interchange version 1.2";
        return false;
    }

    kern_ctx_t ctx;
    ctx_init(&ctx, arena);
    dec_state_t ds = {arena, &ctx, NULL, 0, NULL};

    /* Decode optional columns table */
    const gdp_json_t *cols_j = gdp_json_obj_get(doc, "columns");
    const gdp_json_t *const *raw_cols = NULL;
    size_t n_raw_cols = 0;
    if (cols_j) {
        if (cols_j->kind != GDP_JSON_ARRAY) {
            out_report->malformed = "columns: expected an array";
            return false;
        }
        n_raw_cols = cols_j->u.arr.len;
        raw_cols = (const gdp_json_t *const *)cols_j->u.arr.items;
        if (n_raw_cols > 0) {
            ds.cols = (const gdp_e_t **)gdp_arena_alloc(arena, n_raw_cols * sizeof(const gdp_e_t *), sizeof(void *));
            if (!ds.cols) { out_report->malformed = "out of memory"; return false; }
            for (size_t i = 0; i < n_raw_cols; i++) {
                ds.cols[i] = dec_e(&ds, cols_j->u.arr.items[i]);
                if (!ds.cols[i]) { out_report->malformed = ds.err; return false; }
            }
            ds.n_cols = n_raw_cols;
        }
    }

    const gdp_json_t *meta_j = gdp_json_obj_get(doc, "meta");

    /* --- kind: "goals" --- */
    if (strcmp(kind, "goals") == 0) {
        const char *req[] = {"format", "version", "kind", "goals"};
        const char *opt[] = {"meta", "columns"};
        if (!json_obj_check_keys(&ds, doc, req, 4, opt, 2, "document")) {
            out_report->malformed = ds.err;
            return false;
        }
        const gdp_json_t *gs_j = gdp_json_obj_get(doc, "goals");
        if (!gs_j || gs_j->kind != GDP_JSON_ARRAY) {
            out_report->malformed = "goals: expected array";
            return false;
        }
        size_t ng = gs_j->u.arr.len;
        gdp_goal_t *goals = ng ? (gdp_goal_t *)gdp_arena_calloc(arena, ng, sizeof(gdp_goal_t)) : NULL;
        const gdp_tree_t **trees = ng ? (const gdp_tree_t **)gdp_arena_calloc(arena, ng, sizeof(const gdp_tree_t *)) : NULL;
        bool *had_prods = ng ? (bool *)gdp_arena_calloc(arena, ng, sizeof(bool)) : NULL;
        bool *had_sqs = ng ? (bool *)gdp_arena_calloc(arena, ng, sizeof(bool)) : NULL;
        for (size_t i = 0; i < ng; i++) {
            const gdp_json_t *gj = gs_j->u.arr.items[i];
            const char *greq[] = {"name", "hyps", "tree"};
            if (!json_obj_check_keys(&ds, gj, greq, 3, NULL, 0, "goals[i]")) {
                out_report->malformed = ds.err;
                return false;
            }
            goals[i].name = dec_str(&ds, gdp_json_obj_get(gj, "name"), "goals[i].name");
            const gdp_json_t *hj = gdp_json_obj_get(gj, "hyps");
            if (!goals[i].name || !hj || hj->kind != GDP_JSON_ARRAY) {
                out_report->malformed = ds.err ? ds.err : "goals[i].hyps: expected array";
                return false;
            }
            goals[i].n_hyps = hj->u.arr.len;
            if (hj->u.arr.len > 0) {
                const gdp_c_t **hs = (const gdp_c_t **)gdp_arena_alloc(arena, hj->u.arr.len * sizeof(const gdp_c_t *), sizeof(void *));
                for (size_t hi = 0; hi < hj->u.arr.len; hi++) {
                    hs[hi] = dec_c(&ds, hj->u.arr.items[hi]);
                    if (!hs[hi]) { out_report->malformed = ds.err; return false; }
                }
                goals[i].hyps = hs;
            }
            const gdp_json_t *tj = gdp_json_obj_get(gj, "tree");
            had_prods[i] = gdp_json_obj_get(tj, "products") != NULL;
            had_sqs[i] = gdp_json_obj_get(tj, "squares") != NULL;
            trees[i] = dec_tree_json(&ds, tj);
            if (!trees[i]) { out_report->malformed = ds.err; return false; }
        }
        /* Strict resolved + same_json round-trip guard */
        gdp_sb_t sb;
        sb_init(&sb);
        sb_puts(&sb, "{\"format\":\"gdp-wired-interchange\",\"version\":");
        sb_put_json_str(&sb, version, strlen(version));
        sb_puts(&sb, ",\"kind\":\"goals\"");
        if (meta_j) { sb_puts(&sb, ",\"meta\":"); sb_append_json_raw(&sb, meta_j); }
        sb_puts(&sb, ",\"goals\":[");
        for (size_t i = 0; i < ng; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_puts(&sb, "{\"name\":");
            sb_put_json_str(&sb, goals[i].name, strlen(goals[i].name));
            sb_puts(&sb, ",\"hyps\":[");
            for (size_t hi = 0; hi < goals[i].n_hyps; hi++) {
                if (hi > 0) sb_putc(&sb, ',');
                sb_enc_c_interchange(&sb, goals[i].hyps[hi]);
            }
            sb_puts(&sb, "],\"tree\":");
            sb_enc_tree_interchange(&sb, &ctx, trees[i], had_prods[i], had_sqs[i]);
            sb_putc(&sb, '}');
        }
        sb_puts(&sb, "]}");
        size_t rlen = 0;
        char *rstr = sb_finish_arena(&sb, arena, &rlen);
        gdp_json_t *reenc = NULL;
        if (!rstr || !gdp_json_parse(rstr, rlen, arena, &reenc, jerr, sizeof(jerr))) {
            out_report->malformed = "internal round-trip encode failure";
            return false;
        }
        gdp_json_t *res_in = json_resolve_cols(arena, doc, raw_cols, n_raw_cols, true);
        if (!gdp_same_json(reenc, res_in)) {
            out_report->malformed = "read back, the document is not the same (a field the format drops, or a value it changes)";
            return false;
        }
        /* Check each goal in the trusted kernel */
        out_report->n_claims = ng;
        out_report->claims = ng ? (gdp_claim_t *)gdp_arena_calloc(arena, ng, sizeof(gdp_claim_t)) : NULL;
        bool all_ok = true;
        for (size_t i = 0; i < ng; i++) {
            bool ok = check_goal_with_ctx(&ctx, &goals[i], trees[i]);
            out_report->claims[i].name = goals[i].name;
            out_report->claims[i].accepted = ok;
            out_report->claims[i].why = ok ? NULL : "the tree doesn't refute the goal";
            if (!ok) all_ok = false;
        }
        out_report->accepted = all_ok;
        return all_ok;
    }

    /* --- kind: "dagGoals" (Interchange v1.2) --- */
    if (strcmp(kind, "dagGoals") == 0) {
        const char *req[] = {"format", "version", "kind", "goals"};
        const char *opt[] = {"meta", "columns"};
        if (!json_obj_check_keys(&ds, doc, req, 4, opt, 2, "document")) {
            out_report->malformed = ds.err;
            return false;
        }
        const gdp_json_t *gs_j = gdp_json_obj_get(doc, "goals");
        if (!gs_j || gs_j->kind != GDP_JSON_ARRAY) {
            out_report->malformed = "goals: expected array";
            return false;
        }
        size_t ng = gs_j->u.arr.len;
        gdp_goal_t *goals = ng ? (gdp_goal_t *)gdp_arena_calloc(arena, ng, sizeof(gdp_goal_t)) : NULL;
        gdp_dag_cert_t *dags = ng ? (gdp_dag_cert_t *)gdp_arena_calloc(arena, ng, sizeof(gdp_dag_cert_t)) : NULL;
        for (size_t i = 0; i < ng; i++) {
            const gdp_json_t *gj = gs_j->u.arr.items[i];
            const char *greq[] = {"name", "hyps", "dag"};
            if (!json_obj_check_keys(&ds, gj, greq, 3, NULL, 0, "goals[i]")) {
                out_report->malformed = ds.err;
                return false;
            }
            goals[i].name = dec_str(&ds, gdp_json_obj_get(gj, "name"), "goals[i].name");
            const gdp_json_t *hj = gdp_json_obj_get(gj, "hyps");
            if (!goals[i].name || !hj || hj->kind != GDP_JSON_ARRAY) {
                out_report->malformed = ds.err ? ds.err : "goals[i].hyps: expected array";
                return false;
            }
            goals[i].n_hyps = hj->u.arr.len;
            if (hj->u.arr.len > 0) {
                const gdp_c_t **hs = (const gdp_c_t **)gdp_arena_alloc(arena, hj->u.arr.len * sizeof(const gdp_c_t *), sizeof(void *));
                for (size_t hi = 0; hi < hj->u.arr.len; hi++) {
                    hs[hi] = dec_c(&ds, hj->u.arr.items[hi]);
                    if (!hs[hi]) { out_report->malformed = ds.err; return false; }
                }
                goals[i].hyps = hs;
            }
            if (!dec_dag_json(&ds, gdp_json_obj_get(gj, "dag"), &dags[i])) {
                out_report->malformed = ds.err;
                return false;
            }
        }
        /* Strict resolved + same_json round-trip guard for dagGoals */
        gdp_sb_t sb;
        sb_init(&sb);
        sb_puts(&sb, "{\"format\":\"gdp-wired-interchange\",\"version\":");
        sb_put_json_str(&sb, version, strlen(version));
        sb_puts(&sb, ",\"kind\":\"dagGoals\"");
        if (meta_j) { sb_puts(&sb, ",\"meta\":"); sb_append_json_raw(&sb, meta_j); }
        sb_puts(&sb, ",\"goals\":[");
        for (size_t i = 0; i < ng; i++) {
            if (i > 0) sb_putc(&sb, ',');
            const gdp_json_t *dag_raw = gdp_json_obj_get(gs_j->u.arr.items[i], "dag");
            const gdp_json_t *nodes_raw = gdp_json_obj_get(dag_raw, "nodes");
            sb_puts(&sb, "{\"name\":");
            sb_put_json_str(&sb, goals[i].name, strlen(goals[i].name));
            sb_puts(&sb, ",\"hyps\":[");
            for (size_t hi = 0; hi < goals[i].n_hyps; hi++) {
                if (hi > 0) sb_putc(&sb, ',');
                sb_enc_c_interchange(&sb, goals[i].hyps[hi]);
            }
            sb_puts(&sb, "],\"dag\":{\"nodes\":[");
            for (size_t ni = 0; ni < dags[i].n_nodes; ni++) {
                if (ni > 0) sb_putc(&sb, ',');
                const gdp_dag_node_t *nd = &dags[i].nodes[ni];
                if (nd->kind == GDP_DAG_RES) {
                    sb_puts(&sb, "{\"kind\":\"res\",\"yes\":");
                    sb_put_u64(&sb, (uint64_t)nd->yes);
                    sb_puts(&sb, ",\"no\":");
                    sb_put_u64(&sb, (uint64_t)nd->no);
                    sb_puts(&sb, ",\"pivot\":");
                    sb_enc_lin_interchange(&sb, &ctx, &nd->pivot);
                    sb_putc(&sb, '}');
                } else {
                    const gdp_json_t *nd_raw = nodes_raw->u.arr.items[ni];
                    bool hp = gdp_json_obj_get(nd_raw, "products") != NULL;
                    bool hs = gdp_json_obj_get(nd_raw, "squares") != NULL;
                    sb_puts(&sb, "{\"kind\":\"leaf\",\"lits\":[");
                    for (size_t li = 0; li < nd->n_lits; li++) {
                        if (li > 0) sb_putc(&sb, ',');
                        sb_puts(&sb, "{\"lin\":");
                        sb_enc_lin_interchange(&sb, &ctx, &nd->lits[li].lin);
                        sb_puts(&sb, ",\"holds\":");
                        sb_puts(&sb, nd->lits[li].holds ? "true" : "false");
                        sb_putc(&sb, '}');
                    }
                    sb_puts(&sb, "],\"leaf\":[");
                    for (size_t si = 0; si < nd->n_leaf; si++) {
                        if (si > 0) sb_putc(&sb, ',');
                        sb_enc_step_interchange(&sb, &nd->leaf[si]);
                    }
                    sb_putc(&sb, ']');
                    if (hp) {
                        sb_puts(&sb, ",\"products\":[");
                        for (size_t pi = 0; pi < nd->n_products; pi++) {
                            if (pi > 0) sb_putc(&sb, ',');
                            sb_putc(&sb, '[');
                            sb_put_u64(&sb, (uint64_t)nd->products[pi].a);
                            sb_putc(&sb, ',');
                            sb_put_u64(&sb, (uint64_t)nd->products[pi].b);
                            sb_putc(&sb, ']');
                        }
                        sb_putc(&sb, ']');
                    }
                    if (hs) {
                        sb_puts(&sb, ",\"squares\":[");
                        for (size_t qi = 0; qi < nd->n_squares; qi++) {
                            if (qi > 0) sb_putc(&sb, ',');
                            sb_enc_lin_interchange(&sb, &ctx, &nd->squares[qi]);
                        }
                        sb_putc(&sb, ']');
                    }
                    sb_putc(&sb, '}');
                }
            }
            sb_puts(&sb, "]}}");
        }
        sb_puts(&sb, "]}");
        size_t rlen = 0;
        char *rstr = sb_finish_arena(&sb, arena, &rlen);
        gdp_json_t *reenc = NULL;
        if (!rstr || !gdp_json_parse(rstr, rlen, arena, &reenc, jerr, sizeof(jerr))) {
            out_report->malformed = "internal round-trip encode failure";
            return false;
        }
        gdp_json_t *res_in = json_resolve_cols(arena, doc, raw_cols, n_raw_cols, true);
        if (!gdp_same_json(reenc, res_in)) {
            out_report->malformed = "read back, the document is not the same (a field the format drops, or a value it changes)";
            return false;
        }
        out_report->n_claims = ng;
        out_report->claims = ng ? (gdp_claim_t *)gdp_arena_calloc(arena, ng, sizeof(gdp_claim_t)) : NULL;
        bool all_ok = true;
        for (size_t i = 0; i < ng; i++) {
            bool ok = check_dag_goal_with_ctx(&ctx, &goals[i], &dags[i]);
            out_report->claims[i].name = goals[i].name;
            out_report->claims[i].accepted = ok;
            out_report->claims[i].why = ok ? NULL : "the dag certificate doesn't refute the goal";
            if (!ok) all_ok = false;
        }
        out_report->accepted = all_ok;
        return all_ok;
    }

    /* --- kind: "qgoals" --- */
    if (strcmp(kind, "qgoals") == 0) {
        const char *req[] = {"format", "version", "kind", "goals"};
        const char *opt[] = {"meta", "columns"};
        if (!json_obj_check_keys(&ds, doc, req, 4, opt, 2, "document")) {
            out_report->malformed = ds.err;
            return false;
        }
        const gdp_json_t *gs_j = gdp_json_obj_get(doc, "goals");
        if (!gs_j || gs_j->kind != GDP_JSON_ARRAY) {
            out_report->malformed = "goals: expected array";
            return false;
        }
        size_t ng = gs_j->u.arr.len;
        gdp_qgoal_t *goals = ng ? (gdp_qgoal_t *)gdp_arena_calloc(arena, ng, sizeof(gdp_qgoal_t)) : NULL;
        const gdp_tree_t **trees = ng ? (const gdp_tree_t **)gdp_arena_calloc(arena, ng, sizeof(const gdp_tree_t *)) : NULL;
        for (size_t i = 0; i < ng; i++) {
            const gdp_json_t *gj = gs_j->u.arr.items[i];
            const char *greq[] = {"name", "hyps", "tree"};
            if (!json_obj_check_keys(&ds, gj, greq, 3, NULL, 0, "qgoals[i]")) {
                out_report->malformed = ds.err;
                return false;
            }
            goals[i].name = dec_str(&ds, gdp_json_obj_get(gj, "name"), "qgoals[i].name");
            const gdp_json_t *hj = gdp_json_obj_get(gj, "hyps");
            if (!goals[i].name || !hj || hj->kind != GDP_JSON_ARRAY) {
                out_report->malformed = ds.err ? ds.err : "qgoals[i].hyps: expected array";
                return false;
            }
            goals[i].n_hyps = hj->u.arr.len;
            if (hj->u.arr.len > 0) {
                const gdp_qc_t **hs = (const gdp_qc_t **)gdp_arena_alloc(arena, hj->u.arr.len * sizeof(const gdp_qc_t *), sizeof(void *));
                for (size_t hi = 0; hi < hj->u.arr.len; hi++) {
                    hs[hi] = dec_qc_json(&ds, hj->u.arr.items[hi]);
                    if (!hs[hi]) { out_report->malformed = ds.err; return false; }
                }
                goals[i].hyps = hs;
            }
            trees[i] = dec_tree_json(&ds, gdp_json_obj_get(gj, "tree"));
            if (!trees[i]) { out_report->malformed = ds.err; return false; }
        }
        out_report->n_claims = ng;
        out_report->claims = ng ? (gdp_claim_t *)gdp_arena_calloc(arena, ng, sizeof(gdp_claim_t)) : NULL;
        bool all_ok = true;
        for (size_t i = 0; i < ng; i++) {
            bool ok = gdp_check_q_goal(&goals[i], trees[i]);
            out_report->claims[i].name = goals[i].name;
            out_report->claims[i].accepted = ok;
            out_report->claims[i].why = ok ? NULL : "the tree doesn't refute the rational goal";
            if (!ok) all_ok = false;
        }
        out_report->accepted = all_ok;
        return all_ok;
    }

    /* --- kind: "laws" (machine + laws + proof) --- */
    if (strcmp(kind, "laws") == 0) {
        const char *req[] = {"format", "version", "kind", "machine", "laws", "proof"};
        const char *opt[] = {"meta", "columns"};
        if (!json_obj_check_keys(&ds, doc, req, 6, opt, 2, "document")) {
            out_report->malformed = ds.err;
            return false;
        }
        const gdp_json_t *mj = gdp_json_obj_get(doc, "machine");
        const char *mreq[] = {"name", "params", "inputs", "state", "step"};
        const char *mopt[] = {"maps", "inputMaps", "pre", "assume"};
        if (!json_obj_check_keys(&ds, mj, mreq, 5, mopt, 4, "machine")) {
            out_report->malformed = ds.err;
            return false;
        }
        law_machine_t m;
        memset(&m, 0, sizeof(m));
        m.name = dec_str(&ds, gdp_json_obj_get(mj, "name"), "machine.name");
        const gdp_json_t *pj = gdp_json_obj_get(mj, "params");
        const gdp_json_t *ij = gdp_json_obj_get(mj, "inputs");
        const gdp_json_t *sj = gdp_json_obj_get(mj, "state");
        const gdp_json_t *stj = gdp_json_obj_get(mj, "step");
        if (!m.name || !pj || pj->kind != GDP_JSON_ARRAY || !ij || ij->kind != GDP_JSON_ARRAY ||
            !sj || sj->kind != GDP_JSON_ARRAY || !stj || stj->kind != GDP_JSON_OBJECT) {
            out_report->malformed = "machine: invalid required fields";
            return false;
        }
        m.n_state = sj->u.arr.len;
        if (m.n_state > 0) {
            m.state_names = (const char **)gdp_arena_alloc(arena, m.n_state * sizeof(const char *), sizeof(void *));
            m.state_init = (const gdp_e_t **)gdp_arena_alloc(arena, m.n_state * sizeof(const gdp_e_t *), sizeof(void *));
            for (size_t i = 0; i < m.n_state; i++) {
                const gdp_json_t *pr = sj->u.arr.items[i];
                if (!pr || pr->kind != GDP_JSON_ARRAY || pr->u.arr.len != 2u) {
                    out_report->malformed = "machine.state[i]: expected [name, expr]";
                    return false;
                }
                m.state_names[i] = dec_name(&ds, pr->u.arr.items[0], "machine.state[i][0]");
                m.state_init[i] = dec_e(&ds, pr->u.arr.items[1]);
                if (!m.state_names[i] || !m.state_init[i]) { out_report->malformed = ds.err; return false; }
            }
        }
        const gdp_json_t *maps_j = gdp_json_obj_get(mj, "maps");
        if (maps_j) {
            if (maps_j->kind != GDP_JSON_ARRAY) { out_report->malformed = "machine.maps: expected array"; return false; }
            m.n_maps = maps_j->u.arr.len;
            if (m.n_maps > 0) {
                m.map_names = (const char **)gdp_arena_alloc(arena, m.n_maps * sizeof(const char *), sizeof(void *));
                m.map_defaults = (uint64_t *)gdp_arena_alloc(arena, m.n_maps * sizeof(uint64_t), sizeof(uint64_t));
                for (size_t i = 0; i < m.n_maps; i++) {
                    const gdp_json_t *pr = maps_j->u.arr.items[i];
                    if (!pr || pr->kind != GDP_JSON_ARRAY || pr->u.arr.len != 2u) {
                        out_report->malformed = "machine.maps[i]: expected [name, nat]";
                        return false;
                    }
                    m.map_names[i] = dec_name(&ds, pr->u.arr.items[0], "machine.maps[i][0]");
                    if (!m.map_names[i] || !dec_nat(&ds, pr->u.arr.items[1], &m.map_defaults[i], "machine.maps[i][1]")) {
                        out_report->malformed = ds.err;
                        return false;
                    }
                }
            }
        }
        const gdp_json_t *pre_j = gdp_json_obj_get(mj, "pre");
        if (pre_j) { m.pre = dec_c(&ds, pre_j); if (!m.pre) { out_report->malformed = ds.err; return false; } }
        const gdp_json_t *ass_j = gdp_json_obj_get(mj, "assume");
        if (ass_j) { m.assume = dec_c(&ds, ass_j); if (!m.assume) { out_report->malformed = ds.err; return false; } }

        const char *stopt[] = {"flags", "state", "maps"};
        if (!json_obj_check_keys(&ds, stj, NULL, 0, stopt, 3, "machine.step")) {
            out_report->malformed = ds.err;
            return false;
        }
        const gdp_json_t *sfj = gdp_json_obj_get(stj, "flags");
        if (sfj) {
            if (sfj->kind != GDP_JSON_ARRAY) { out_report->malformed = "step.flags: expected array"; return false; }
            m.n_flags = sfj->u.arr.len;
            if (m.n_flags > 0) {
                m.flag_names = (const char **)gdp_arena_alloc(arena, m.n_flags * sizeof(const char *), sizeof(void *));
                m.flag_conds = (const gdp_c_t **)gdp_arena_alloc(arena, m.n_flags * sizeof(const gdp_c_t *), sizeof(void *));
                for (size_t i = 0; i < m.n_flags; i++) {
                    const gdp_json_t *pr = sfj->u.arr.items[i];
                    if (!pr || pr->kind != GDP_JSON_ARRAY || pr->u.arr.len != 2u) { out_report->malformed = "step.flags[i]"; return false; }
                    m.flag_names[i] = dec_name(&ds, pr->u.arr.items[0], "step.flags[i][0]");
                    m.flag_conds[i] = dec_c(&ds, pr->u.arr.items[1]);
                    if (!m.flag_names[i] || !m.flag_conds[i]) { out_report->malformed = ds.err; return false; }
                }
            }
        }
        const gdp_json_t *ssj = gdp_json_obj_get(stj, "state");
        if (ssj) {
            if (ssj->kind != GDP_JSON_ARRAY) { out_report->malformed = "step.state: expected array"; return false; }
            m.n_step_state = ssj->u.arr.len;
            if (m.n_step_state > 0) {
                m.step_state_names = (const char **)gdp_arena_alloc(arena, m.n_step_state * sizeof(const char *), sizeof(void *));
                m.step_state_exprs = (const gdp_e_t **)gdp_arena_alloc(arena, m.n_step_state * sizeof(const gdp_e_t *), sizeof(void *));
                for (size_t i = 0; i < m.n_step_state; i++) {
                    const gdp_json_t *pr = ssj->u.arr.items[i];
                    if (!pr || pr->kind != GDP_JSON_ARRAY || pr->u.arr.len != 2u) { out_report->malformed = "step.state[i]"; return false; }
                    m.step_state_names[i] = dec_name(&ds, pr->u.arr.items[0], "step.state[i][0]");
                    m.step_state_exprs[i] = dec_e(&ds, pr->u.arr.items[1]);
                    if (!m.step_state_names[i] || !m.step_state_exprs[i]) { out_report->malformed = ds.err; return false; }
                }
            }
        }
        const gdp_json_t *smj = gdp_json_obj_get(stj, "maps");
        if (smj) {
            if (smj->kind != GDP_JSON_ARRAY) { out_report->malformed = "step.maps: expected array"; return false; }
            m.n_step_maps = smj->u.arr.len;
            if (m.n_step_maps > 0) {
                m.step_maps = (law_map_write_t *)gdp_arena_calloc(arena, m.n_step_maps, sizeof(law_map_write_t));
                for (size_t i = 0; i < m.n_step_maps; i++) {
                    const gdp_json_t *pr = smj->u.arr.items[i];
                    if (!pr || pr->kind != GDP_JSON_ARRAY || pr->u.arr.len != 2u) { out_report->malformed = "step.maps[i]"; return false; }
                    m.step_maps[i].map = dec_name(&ds, pr->u.arr.items[0], "step.maps[i][0]");
                    const gdp_json_t *w = pr->u.arr.items[1];
                    if (gdp_json_obj_get(w, "each")) {
                        const char *wreq[] = {"each", "value"};
                        if (!json_obj_check_keys(&ds, w, wreq, 2, NULL, 0, "step.maps.each")) { out_report->malformed = ds.err; return false; }
                        m.step_maps[i].is_each = true;
                        m.step_maps[i].each_var = dec_name(&ds, gdp_json_obj_get(w, "each"), "step.maps.each");
                        m.step_maps[i].value = dec_e(&ds, gdp_json_obj_get(w, "value"));
                    } else {
                        const char *wreq[] = {"key", "value"};
                        if (!json_obj_check_keys(&ds, w, wreq, 2, NULL, 0, "step.maps.point")) { out_report->malformed = ds.err; return false; }
                        m.step_maps[i].is_each = false;
                        m.step_maps[i].key = dec_e(&ds, gdp_json_obj_get(w, "key"));
                        m.step_maps[i].value = dec_e(&ds, gdp_json_obj_get(w, "value"));
                    }
                    if (!m.step_maps[i].map || !m.step_maps[i].value || (!m.step_maps[i].is_each && !m.step_maps[i].key)) {
                        out_report->malformed = ds.err ? ds.err : "step.maps: invalid update";
                        return false;
                    }
                }
            }
        }

        const gdp_json_t *lj = gdp_json_obj_get(doc, "laws");
        if (!lj || lj->kind != GDP_JSON_ARRAY) { out_report->malformed = "laws: expected array"; return false; }
        size_t n_laws = lj->u.arr.len;
        law_def_t *laws = n_laws ? (law_def_t *)gdp_arena_calloc(arena, n_laws, sizeof(law_def_t)) : NULL;
        for (size_t i = 0; i < n_laws; i++) {
            const gdp_json_t *li = lj->u.arr.items[i];
            const char *lreq[] = {"name", "holds"};
            const char *lopt[] = {"forall"};
            if (!json_obj_check_keys(&ds, li, lreq, 2, lopt, 1, "law")) { out_report->malformed = ds.err; return false; }
            laws[i].name = dec_str(&ds, gdp_json_obj_get(li, "name"), "law.name");
            laws[i].holds = dec_c(&ds, gdp_json_obj_get(li, "holds"));
            const gdp_json_t *fa = gdp_json_obj_get(li, "forall");
            if (fa) laws[i].forall = dec_name(&ds, fa, "law.forall");
            if (!laws[i].name || !laws[i].holds || (fa && !laws[i].forall)) { out_report->malformed = ds.err; return false; }
        }

        const gdp_json_t *prj = gdp_json_obj_get(doc, "proof");
        const char *preq[] = {"instances", "trees"};
        if (!json_obj_check_keys(&ds, prj, preq, 2, NULL, 0, "proof")) { out_report->malformed = ds.err; return false; }
        const gdp_json_t *inj = gdp_json_obj_get(prj, "instances");
        const gdp_json_t *trj = gdp_json_obj_get(prj, "trees");
        if (!inj || inj->kind != GDP_JSON_ARRAY || !trj || trj->kind != GDP_JSON_ARRAY) {
            out_report->malformed = "proof: instances/trees must be arrays";
            return false;
        }
        size_t n_insts = inj->u.arr.len;
        law_inst_map_t *insts = n_insts ? (law_inst_map_t *)gdp_arena_calloc(arena, n_insts, sizeof(law_inst_map_t)) : NULL;
        for (size_t i = 0; i < n_insts; i++) {
            const gdp_json_t *pr = inj->u.arr.items[i];
            if (!pr || pr->kind != GDP_JSON_ARRAY || pr->u.arr.len != 2u || pr->u.arr.items[1]->kind != GDP_JSON_ARRAY) {
                out_report->malformed = "proof.instances[i]: expected [law, entries]";
                return false;
            }
            insts[i].for_law = dec_str(&ds, pr->u.arr.items[0], "proof.instances[i][0]");
            const gdp_json_t *es = pr->u.arr.items[1];
            insts[i].n_entries = es->u.arr.len;
            if (es->u.arr.len > 0) {
                insts[i].entries = (law_inst_entry_t *)gdp_arena_calloc(arena, es->u.arr.len, sizeof(law_inst_entry_t));
                for (size_t j = 0; j < es->u.arr.len; j++) {
                    const gdp_json_t *ep = es->u.arr.items[j];
                    if (!ep || ep->kind != GDP_JSON_ARRAY || ep->u.arr.len != 2u || ep->u.arr.items[1]->kind != GDP_JSON_ARRAY) {
                        out_report->malformed = "proof.instances entry: expected [name, [expr...]]";
                        return false;
                    }
                    insts[i].entries[j].law_name = dec_str(&ds, ep->u.arr.items[0], "inst.name");
                    const gdp_json_t *ks = ep->u.arr.items[1];
                    insts[i].entries[j].n_keys = ks->u.arr.len;
                    if (ks->u.arr.len > 0) {
                        insts[i].entries[j].keys = (const gdp_e_t **)gdp_arena_alloc(arena, ks->u.arr.len * sizeof(const gdp_e_t *), sizeof(void *));
                        for (size_t k = 0; k < ks->u.arr.len; k++) {
                            insts[i].entries[j].keys[k] = dec_e(&ds, ks->u.arr.items[k]);
                            if (!insts[i].entries[j].keys[k]) { out_report->malformed = ds.err; return false; }
                        }
                    }
                }
            }
        }
        size_t n_trees = trj->u.arr.len;
        law_tree_entry_t *trees = n_trees ? (law_tree_entry_t *)gdp_arena_calloc(arena, n_trees, sizeof(law_tree_entry_t)) : NULL;
        for (size_t i = 0; i < n_trees; i++) {
            const gdp_json_t *pr = trj->u.arr.items[i];
            if (!pr || pr->kind != GDP_JSON_ARRAY || pr->u.arr.len != 2u) {
                out_report->malformed = "proof.trees[i]: expected [goal, tree]";
                return false;
            }
            trees[i].goal_name = dec_str(&ds, pr->u.arr.items[0], "proof.trees[i][0]");
            trees[i].tree = dec_tree_json(&ds, pr->u.arr.items[1]);
            if (!trees[i].goal_name || !trees[i].tree) { out_report->malformed = ds.err; return false; }
        }

        bool ok = check_laws_cert(&ctx, &m, laws, n_laws, insts, n_insts, trees, n_trees);
        size_t n_claims = n_laws ? n_laws : 1u;
        out_report->n_claims = n_claims;
        out_report->claims = (gdp_claim_t *)gdp_arena_calloc(arena, n_claims, sizeof(gdp_claim_t));
        for (size_t i = 0; i < n_claims; i++) {
            out_report->claims[i].name = n_laws ? laws[i].name : "(no claims)";
            out_report->claims[i].accepted = ok;
            out_report->claims[i].why = ok ? NULL : "laws proof tree refused by kernel";
        }
        out_report->accepted = ok;
        return ok;
    }

    char ubuf[160];
    snprintf(ubuf, sizeof(ubuf),
             "kind '%s': convert to goals/dagGoals via `gdp-wired-check --goals` for C23 standalone checking",
             kind);
    out_report->malformed = gdp_arena_strdup(arena, ubuf);
    return false;
}

/* =========================================================================
 * 13. Sealed Proof Tokens, Runtime Policy Shield & Rule Builder API
 * ========================================================================= */

static size_t gdp_strnlen(const char *s, size_t max) {
    size_t n = 0;
    while (n < max && s[n] != '\0') n++;
    return n;
}

static uint64_t compute_proof_seal(const gdp_proof_t *p) {
    uint64_t h = GDP_PROOF_MAGIC ^ 0xA5C3F1927E4B6D01ULL;
    h ^= (uint64_t)(p->proven ? 0x1111111111111111ULL : 0ULL);
    h *= 1099511628211ULL;
    h ^= (uint64_t)(p->checked ? 0x2222222222222222ULL : 0ULL);
    h *= 1099511628211ULL;
    h ^= (uint64_t)p->goal_count;
    h *= 1099511628211ULL;
    h ^= fnv1a_str(p->kind, gdp_strnlen(p->kind, sizeof(p->kind)));
    h *= 1099511628211ULL;
    h ^= fnv1a_str(p->sha256, gdp_strnlen(p->sha256, sizeof(p->sha256)));
    h ^= (h >> 33);
    h *= 0xFF51AFD7ED558CCDULL;
    h ^= (h >> 33);
    return h;
}

static void seal_proof_ok(gdp_proof_t *out, const char *kind, uint32_t goal_count, const char sha[65]) {
    memset(out, 0, sizeof(*out));
    out->proven = true;
    out->checked = true;
    out->goal_count = goal_count;
    snprintf(out->kind, sizeof(out->kind), "%s", kind ? kind : "unknown");
    if (sha) memcpy(out->sha256, sha, 65);
    out->_seal = compute_proof_seal(out);
}

bool gdp_proof_is_valid(const gdp_proof_t *proof) {
    if (!proof || !proof->proven || !proof->checked) return false;
    return proof->_seal == compute_proof_seal(proof);
}

bool gdp_seal_interchange_proof(const char *json_bytes, size_t json_len, gdp_proof_t *out_proof) {
    if (!out_proof) return false;
    memset(out_proof, 0, sizeof(*out_proof));
    if (!json_bytes || json_len == 0) return false;
    gdp_arena_t arena;
    gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
    gdp_report_t rep;
    bool ok = gdp_check_interchange_json(json_bytes, json_len, &arena, &rep);
    if (ok && rep.accepted && !rep.malformed) {
        seal_proof_ok(out_proof, rep.kind, (uint32_t)rep.n_claims, rep.sha256);
    } else {
        ok = false;
    }
    gdp_arena_destroy(&arena);
    return ok;
}

bool gdp_seal_goal_proof(const gdp_goal_t *goal, const gdp_tree_t *tree, gdp_proof_t *out_proof) {
    if (!out_proof) return false;
    memset(out_proof, 0, sizeof(*out_proof));
    if (!gdp_check_goal(goal, tree)) return false;
    char sha[65];
    const char *nm = (goal && goal->name) ? goal->name : "goal";
    gdp_sha256_hex((const uint8_t *)nm, strlen(nm), sha);
    seal_proof_ok(out_proof, "goals", 1u, sha);
    return true;
}

bool gdp_seal_dag_proof(const gdp_goal_t *goal, const gdp_dag_cert_t *cert, gdp_proof_t *out_proof) {
    if (!out_proof) return false;
    memset(out_proof, 0, sizeof(*out_proof));
    if (!gdp_check_dag_goal(goal, cert)) return false;
    char sha[65];
    const char *nm = (goal && goal->name) ? goal->name : "dagGoal";
    gdp_sha256_hex((const uint8_t *)nm, strlen(nm), sha);
    seal_proof_ok(out_proof, "dagGoals", 1u, sha);
    return true;
}

bool gdp_seal_sos_proof(const gdp_quad_poly_t *p, const gdp_sos_cert_t *cert, gdp_proof_t *out_proof) {
    if (!out_proof) return false;
    memset(out_proof, 0, sizeof(*out_proof));
    if (!gdp_check_sos(p, cert)) return false;
    char sha[65];
    gdp_sha256_hex((const uint8_t *)"sos", 3u, sha);
    seal_proof_ok(out_proof, "sos", 1u, sha);
    return true;
}

bool gdp_seal_rup_proof(const gdp_rup_clause_t *cnf, size_t n_cnf,
                        const gdp_rup_proof_t *rup, gdp_proof_t *out_proof) {
    if (!out_proof) return false;
    memset(out_proof, 0, sizeof(*out_proof));
    if (!gdp_check_rup(cnf, n_cnf, rup)) return false;
    char sha[65];
    gdp_sha256_hex((const uint8_t *)"rup", 3u, sha);
    seal_proof_ok(out_proof, "rup", 1u, sha);
    return true;
}

/* --- Fail-Closed Runtime Policy Shield --- */

gdp_shield_status_t gdp_shield_init(gdp_policy_shield_t *shield,
                                    const gdp_proof_t *proof,
                                    const void *params,
                                    void *state,
                                    gdp_shield_allow_fn allow_fn,
                                    gdp_shield_flag_fn flag_fn,
                                    gdp_shield_step_fn step_fn) {
    if (!shield) return GDP_SHIELD_ERR_INVALID_ARG;
    memset(shield, 0, sizeof(*shield));
    if (!proof || !gdp_proof_is_valid(proof)) return GDP_SHIELD_ERR_UNPROVEN;
    if (!state || !flag_fn || !step_fn) return GDP_SHIELD_ERR_INVALID_ARG;
    shield->proof = *proof;
    shield->params = params;
    shield->state = state;
    shield->allow_fn = allow_fn;
    shield->flag_fn = flag_fn;
    shield->step_fn = step_fn;
    shield->step_count = 0;
    shield->initialized = true;
    return GDP_SHIELD_OK;
}

void gdp_shield_set_audit(gdp_policy_shield_t *shield, gdp_shield_audit_fn fn, void *ctx) {
    if (!shield) return;
    shield->audit_fn = fn;
    shield->audit_ctx = ctx;
}

bool gdp_shield_check(const gdp_policy_shield_t *shield, uint32_t flag_id, const void *input) {
    if (!shield || !shield->initialized || !gdp_proof_is_valid(&shield->proof)) return false;
    if (shield->allow_fn && !shield->allow_fn(shield->params, shield->state, input)) return false;
    return shield->flag_fn(shield->params, shield->state, input, flag_id);
}

gdp_shield_status_t gdp_shield_enforce(gdp_policy_shield_t *shield,
                                       uint32_t flag_id,
                                       const void *input,
                                       gdp_shield_action_fn action,
                                       void *action_ctx,
                                       int *out_action_rc) {
    if (out_action_rc) *out_action_rc = -1;
    if (!shield || !shield->initialized || !gdp_proof_is_valid(&shield->proof)) {
        return GDP_SHIELD_ERR_UNPROVEN;
    }
    if (shield->allow_fn && !shield->allow_fn(shield->params, shield->state, input)) {
        return GDP_SHIELD_ERR_ASSUME_FAILED;
    }
    bool granted = shield->flag_fn(shield->params, shield->state, input, flag_id);
    if (!shield->step_fn(shield->params, shield->state, input)) {
        return GDP_SHIELD_ERR_DENIED;
    }
    shield->step_count++;
    if (shield->audit_fn) {
        shield->audit_fn(shield->step_count, flag_id, granted, shield->state, shield->audit_ctx);
    }
    if (!granted) return GDP_SHIELD_ERR_DENIED;
    if (action) {
        int rc = action(action_ctx);
        if (out_action_rc) *out_action_rc = rc;
        if (rc != 0) return GDP_SHIELD_ERR_ACTION_FAILED;
    } else if (out_action_rc) {
        *out_action_rc = 0;
    }
    return GDP_SHIELD_OK;
}

uint64_t gdp_shield_step_count(const gdp_policy_shield_t *shield) {
    return (shield && shield->initialized) ? shield->step_count : 0ULL;
}

/* --- C23 Rule Builder API --- */

const gdp_e_t *gdp_e_var(gdp_arena_t *a, const char *name) {
    gdp_e_t *e = (gdp_e_t *)gdp_arena_calloc(a, 1, sizeof(gdp_e_t));
    if (!e) return NULL;
    e->op = GDP_E_VAR;
    e->name = gdp_arena_strdup(a, name);
    return e;
}
const gdp_e_t *gdp_e_const(gdp_arena_t *a, uint64_t val) {
    gdp_e_t *e = (gdp_e_t *)gdp_arena_calloc(a, 1, sizeof(gdp_e_t));
    if (!e) return NULL;
    e->op = GDP_E_CONST;
    e->val = val;
    return e;
}
static const gdp_e_t *mk_bin_e(gdp_arena_t *a, gdp_e_op_t op, const gdp_e_t *lhs, const gdp_e_t *rhs) {
    gdp_e_t *e = (gdp_e_t *)gdp_arena_calloc(a, 1, sizeof(gdp_e_t));
    if (!e) return NULL;
    e->op = op; e->a = lhs; e->b = rhs;
    return e;
}
const gdp_e_t *gdp_e_add(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_bin_e(a, GDP_E_ADD, l, r); }
const gdp_e_t *gdp_e_sub(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_bin_e(a, GDP_E_SUB, l, r); }
const gdp_e_t *gdp_e_prod(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_bin_e(a, GDP_E_PROD, l, r); }
const gdp_e_t *gdp_e_min(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_bin_e(a, GDP_E_MIN, l, r); }
const gdp_e_t *gdp_e_max(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_bin_e(a, GDP_E_MAX, l, r); }
const gdp_e_t *gdp_e_mul(gdp_arena_t *a, uint64_t k, const gdp_e_t *expr) {
    gdp_e_t *e = (gdp_e_t *)gdp_arena_calloc(a, 1, sizeof(gdp_e_t));
    if (!e) return NULL;
    e->op = GDP_E_MUL; e->val = k; e->a = expr;
    return e;
}
const gdp_e_t *gdp_e_if(gdp_arena_t *a, const gdp_c_t *cond, const gdp_e_t *te, const gdp_e_t *ee) {
    gdp_e_t *e = (gdp_e_t *)gdp_arena_calloc(a, 1, sizeof(gdp_e_t));
    if (!e) return NULL;
    e->op = GDP_E_IF; e->cond = cond; e->a = te; e->b = ee;
    return e;
}
const gdp_e_t *gdp_e_get(gdp_arena_t *a, const char *map, const gdp_e_t *key) {
    gdp_e_t *e = (gdp_e_t *)gdp_arena_calloc(a, 1, sizeof(gdp_e_t));
    if (!e) return NULL;
    e->op = GDP_E_GET; e->name = gdp_arena_strdup(a, map); e->a = key;
    return e;
}
const gdp_e_t *gdp_e_tup(gdp_arena_t *a, const gdp_e_t *lhs, const gdp_e_t *rhs) {
    return mk_bin_e(a, GDP_E_TUP, lhs, rhs);
}
const gdp_e_t *gdp_e_proj(gdp_arena_t *a, uint8_t k, const gdp_e_t *expr) {
    if (k > 1u) return NULL;
    gdp_e_t *e = (gdp_e_t *)gdp_arena_calloc(a, 1, sizeof(gdp_e_t));
    if (!e) return NULL;
    e->op = GDP_E_PROJ; e->val = (uint64_t)k; e->a = expr;
    return e;
}

static const gdp_c_t *mk_cmp_c(gdp_arena_t *a, gdp_c_op_t op, const gdp_e_t *l, const gdp_e_t *r) {
    gdp_c_t *c = (gdp_c_t *)gdp_arena_calloc(a, 1, sizeof(gdp_c_t));
    if (!c) return NULL;
    c->op = op; c->a = l; c->b = r;
    return c;
}
const gdp_c_t *gdp_c_lt(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_cmp_c(a, GDP_C_LT, l, r); }
const gdp_c_t *gdp_c_le(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_cmp_c(a, GDP_C_LE, l, r); }
const gdp_c_t *gdp_c_eq(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_cmp_c(a, GDP_C_EQ, l, r); }
const gdp_c_t *gdp_c_gt(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_cmp_c(a, GDP_C_LT, r, l); }
const gdp_c_t *gdp_c_ge(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) { return mk_cmp_c(a, GDP_C_LE, r, l); }
const gdp_c_t *gdp_c_ne(gdp_arena_t *a, const gdp_e_t *l, const gdp_e_t *r) {
    return gdp_c_not(a, gdp_c_eq(a, l, r));
}
const gdp_c_t *gdp_c_not(gdp_arena_t *a, const gdp_c_t *x) {
    gdp_c_t *c = (gdp_c_t *)gdp_arena_calloc(a, 1, sizeof(gdp_c_t));
    if (!c) return NULL;
    c->op = GDP_C_NOT; c->x = x;
    return c;
}
const gdp_c_t *gdp_c_flag(gdp_arena_t *a, const char *name) {
    gdp_c_t *c = (gdp_c_t *)gdp_arena_calloc(a, 1, sizeof(gdp_c_t));
    if (!c) return NULL;
    c->op = GDP_C_FLAG; c->name = gdp_arena_strdup(a, name);
    return c;
}
static const gdp_c_t *mk_logic_c(gdp_arena_t *a, gdp_c_op_t op, const gdp_c_t *const *xs, size_t n) {
    gdp_c_t *c = (gdp_c_t *)gdp_arena_calloc(a, 1, sizeof(gdp_c_t));
    if (!c) return NULL;
    c->op = op;
    c->n_xs = n;
    if (n > 0) {
        const gdp_c_t **copy = (const gdp_c_t **)gdp_arena_alloc(a, n * sizeof(const gdp_c_t *), sizeof(void *));
        if (!copy) return NULL;
        memcpy(copy, xs, n * sizeof(const gdp_c_t *));
        c->xs = copy;
    }
    return c;
}
const gdp_c_t *gdp_c_and(gdp_arena_t *a, const gdp_c_t *const *xs, size_t n) { return mk_logic_c(a, GDP_C_AND, xs, n); }
const gdp_c_t *gdp_c_or(gdp_arena_t *a, const gdp_c_t *const *xs, size_t n) { return mk_logic_c(a, GDP_C_OR, xs, n); }
const gdp_c_t *gdp_c_implies(gdp_arena_t *a, const gdp_c_t *lhs, const gdp_c_t *rhs) {
    const gdp_c_t *xs[2] = { gdp_c_not(a, lhs), rhs };
    return (xs[0] && rhs) ? gdp_c_or(a, xs, 2u) : NULL;
}
const gdp_c_t *gdp_c_iff(gdp_arena_t *a, const gdp_c_t *lhs, const gdp_c_t *rhs) {
    const gdp_c_t *ab[2] = { lhs, rhs };
    const gdp_c_t *nab[2] = { gdp_c_not(a, lhs), gdp_c_not(a, rhs) };
    const gdp_c_t *both = gdp_c_and(a, ab, 2u);
    const gdp_c_t *neither = (nab[0] && nab[1]) ? gdp_c_and(a, nab, 2u) : NULL;
    const gdp_c_t *disj[2] = { both, neither };
    return (both && neither) ? gdp_c_or(a, disj, 2u) : NULL;
}
const gdp_c_t *gdp_c_in_range(gdp_arena_t *a, const gdp_e_t *expr, uint64_t lo, uint64_t hi) {
    const gdp_c_t *xs[2] = {
        gdp_c_le(a, gdp_e_const(a, lo), expr),
        gdp_c_le(a, expr, gdp_e_const(a, hi))
    };
    return (xs[0] && xs[1]) ? gdp_c_and(a, xs, 2u) : NULL;
}
const gdp_c_t *gdp_c_is_choice(gdp_arena_t *a, const char *var_name, uint64_t variant_idx) {
    return gdp_c_eq(a, gdp_e_var(a, var_name), gdp_e_const(a, variant_idx));
}
static const char *option_some_var_name(gdp_arena_t *a, const char *name) {
    if (!a || !name) return NULL;
    size_t n = strlen(name);
    char *buf = (char *)gdp_arena_alloc(a, n + 6u, 1u);
    if (!buf) return NULL;
    memcpy(buf, name, n);
    memcpy(buf + n, "$some", 6u);
    return buf;
}
const gdp_c_t *gdp_c_is_some(gdp_arena_t *a, const char *var_name) {
    const char *sn = option_some_var_name(a, var_name);
    return sn ? gdp_c_eq(a, gdp_e_var(a, sn), gdp_e_const(a, 1u)) : NULL;
}
const gdp_c_t *gdp_c_is_none(gdp_arena_t *a, const char *var_name) {
    const char *sn = option_some_var_name(a, var_name);
    return sn ? gdp_c_eq(a, gdp_e_var(a, sn), gdp_e_const(a, 0u)) : NULL;
}

void gdp_rb_init(gdp_rule_builder_t *rb, gdp_arena_t *arena, const char *name) {
    if (!rb) return;
    memset(rb, 0, sizeof(*rb));
    rb->arena = arena;
    rb->name = gdp_arena_strdup(arena, name ? name : "rule");
}

static bool rb_push_str(gdp_arena_t *a, const char ***arr, size_t *n, size_t *cap, const char *s) {
    if (*n == *cap) {
        size_t nc = *cap ? *cap * 2u : 8u;
        const char **na = (const char **)gdp_arena_alloc(a, nc * sizeof(const char *), sizeof(void *));
        if (!na) return false;
        if (*n > 0) memcpy(na, *arr, *n * sizeof(const char *));
        *arr = na;
        *cap = nc;
    }
    (*arr)[(*n)++] = gdp_arena_strdup(a, s);
    return !a->oom;
}

static bool rb_push_e(gdp_arena_t *a, gdp_rb_kv_e_t **arr, size_t *n, size_t *cap,
                      const char *k, const gdp_e_t *e) {
    if (*n == *cap) {
        size_t nc = *cap ? *cap * 2u : 8u;
        gdp_rb_kv_e_t *na = (gdp_rb_kv_e_t *)gdp_arena_alloc(a, nc * sizeof(gdp_rb_kv_e_t), sizeof(void *));
        if (!na) return false;
        if (*n > 0) memcpy(na, *arr, *n * sizeof(gdp_rb_kv_e_t));
        *arr = na;
        *cap = nc;
    }
    (*arr)[*n].name = gdp_arena_strdup(a, k);
    (*arr)[*n].expr = e;
    (*n)++;
    return !a->oom;
}

static bool rb_push_c(gdp_arena_t *a, gdp_rb_kv_c_t **arr, size_t *n, size_t *cap,
                      const char *k, const gdp_c_t *c) {
    if (*n == *cap) {
        size_t nc = *cap ? *cap * 2u : 8u;
        gdp_rb_kv_c_t *na = (gdp_rb_kv_c_t *)gdp_arena_alloc(a, nc * sizeof(gdp_rb_kv_c_t), sizeof(void *));
        if (!na) return false;
        if (*n > 0) memcpy(na, *arr, *n * sizeof(gdp_rb_kv_c_t));
        *arr = na;
        *cap = nc;
    }
    (*arr)[*n].name = gdp_arena_strdup(a, k);
    (*arr)[*n].cond = c;
    (*n)++;
    return !a->oom;
}

bool gdp_rb_add_param(gdp_rule_builder_t *rb, const char *name) {
    return rb && name && rb_push_str(rb->arena, &rb->params, &rb->n_params, &rb->cap_params, name);
}
bool gdp_rb_add_input(gdp_rule_builder_t *rb, const char *name) {
    return rb && name && rb_push_str(rb->arena, &rb->inputs, &rb->n_inputs, &rb->cap_inputs, name);
}
bool gdp_rb_add_state(gdp_rule_builder_t *rb, const char *name, const gdp_e_t *init_expr,
                      const gdp_e_t *step_expr) {
    if (!rb || !name || !init_expr || !step_expr) return false;
    return rb_push_e(rb->arena, &rb->init_state, &rb->n_init_state, &rb->cap_init_state, name, init_expr) &&
           rb_push_e(rb->arena, &rb->step_state, &rb->n_step_state, &rb->cap_step_state, name, step_expr);
}
bool gdp_rb_add_flag(gdp_rule_builder_t *rb, const char *name, const gdp_c_t *cond) {
    return rb && name && cond && rb_push_c(rb->arena, &rb->flags, &rb->n_flags, &rb->cap_flags, name, cond);
}
void gdp_rb_set_pre(gdp_rule_builder_t *rb, const gdp_c_t *pre) { if (rb) rb->pre = pre; }
void gdp_rb_set_assume(gdp_rule_builder_t *rb, const gdp_c_t *assume) { if (rb) rb->assume = assume; }

static const gdp_c_t *conjoin_cond(gdp_arena_t *a, const gdp_c_t *existing, const gdp_c_t *extra) {
    if (!extra) return existing;
    if (!existing) return extra;
    const gdp_c_t *xs[2] = { existing, extra };
    return gdp_c_and(a, xs, 2u);
}

bool gdp_rb_conjoin_pre(gdp_rule_builder_t *rb, const gdp_c_t *cond) {
    if (!rb || !rb->arena || !cond) return false;
    rb->pre = conjoin_cond(rb->arena, rb->pre, cond);
    return rb->pre != NULL && !rb->arena->oom;
}

bool gdp_rb_conjoin_assume(gdp_rule_builder_t *rb, const gdp_c_t *cond) {
    if (!rb || !rb->arena || !cond) return false;
    rb->assume = conjoin_cond(rb->arena, rb->assume, cond);
    return rb->assume != NULL && !rb->arena->oom;
}

bool gdp_rb_add_law(gdp_rule_builder_t *rb, const char *name, const gdp_c_t *holds) {
    return rb && name && holds && rb_push_c(rb->arena, &rb->laws, &rb->n_laws, &rb->cap_laws, name, holds);
}

/* Bounded & typed domain helpers */
bool gdp_rb_add_upto_param(gdp_rule_builder_t *rb, const char *name, uint64_t max_val) {
    if (!gdp_rb_add_param(rb, name)) return false;
    return gdp_rb_conjoin_pre(rb, gdp_c_le(rb->arena, gdp_e_var(rb->arena, name), gdp_e_const(rb->arena, max_val)));
}
bool gdp_rb_add_upto_input(gdp_rule_builder_t *rb, const char *name, uint64_t max_val) {
    if (!gdp_rb_add_input(rb, name)) return false;
    return gdp_rb_conjoin_assume(rb, gdp_c_le(rb->arena, gdp_e_var(rb->arena, name), gdp_e_const(rb->arena, max_val)));
}
bool gdp_rb_add_bool_param(gdp_rule_builder_t *rb, const char *name) {
    return gdp_rb_add_upto_param(rb, name, 1u);
}
bool gdp_rb_add_bool_input(gdp_rule_builder_t *rb, const char *name) {
    return gdp_rb_add_upto_input(rb, name, 1u);
}
bool gdp_rb_add_choice_param(gdp_rule_builder_t *rb, const char *name, uint64_t n_variants) {
    if (n_variants == 0u || !gdp_rb_add_param(rb, name)) return false;
    return gdp_rb_conjoin_pre(rb, gdp_c_lt(rb->arena, gdp_e_var(rb->arena, name), gdp_e_const(rb->arena, n_variants)));
}
bool gdp_rb_add_choice_input(gdp_rule_builder_t *rb, const char *name, uint64_t n_variants) {
    if (n_variants == 0u || !gdp_rb_add_input(rb, name)) return false;
    return gdp_rb_conjoin_assume(rb, gdp_c_lt(rb->arena, gdp_e_var(rb->arena, name), gdp_e_const(rb->arena, n_variants)));
}
bool gdp_rb_add_option_param(gdp_rule_builder_t *rb, const char *name) {
    if (!rb || !rb->arena || !name) return false;
    const char *sn = option_some_var_name(rb->arena, name);
    if (!sn) return false;
    return gdp_rb_add_upto_param(rb, sn, 1u) && gdp_rb_add_param(rb, name);
}
bool gdp_rb_add_option_input(gdp_rule_builder_t *rb, const char *name) {
    if (!rb || !rb->arena || !name) return false;
    const char *sn = option_some_var_name(rb->arena, name);
    if (!sn) return false;
    return gdp_rb_add_upto_input(rb, sn, 1u) && gdp_rb_add_input(rb, name);
}

/* DirectFn registration (deduplicated by name) */
static bool rb_ensure_fn(gdp_rule_builder_t *rb, const char *name, gdp_fn_kind_t kind, uint64_t arg) {
    if (!rb || !rb->arena || !name) return false;
    for (size_t i = 0; i < rb->n_fns; i++) {
        if (strcmp(rb->fns[i].name, name) == 0) {
            return rb->fns[i].kind == kind && rb->fns[i].arg == arg;
        }
    }
    if (rb->n_fns == rb->cap_fns) {
        size_t nc = rb->cap_fns ? rb->cap_fns * 2u : 8u;
        gdp_rb_fn_t *na = (gdp_rb_fn_t *)gdp_arena_alloc(rb->arena, nc * sizeof(gdp_rb_fn_t), sizeof(void *));
        if (!na) return false;
        if (rb->n_fns > 0) memcpy(na, rb->fns, rb->n_fns * sizeof(gdp_rb_fn_t));
        rb->fns = na;
        rb->cap_fns = nc;
    }
    char *dup = gdp_arena_strdup(rb->arena, name);
    if (!dup) return false;
    rb->fns[rb->n_fns].name = dup;
    rb->fns[rb->n_fns].arg = arg;
    rb->fns[rb->n_fns].kind = kind;
    rb->fns[rb->n_fns]._pad = 0u;
    rb->n_fns++;
    return !rb->arena->oom;
}

const gdp_e_t *gdp_rb_div(gdp_rule_builder_t *rb, const gdp_e_t *expr, uint64_t divisor) {
    if (!rb || !rb->arena || !expr || divisor == 0u) return NULL;
    char dname[48], mname[48];
    snprintf(dname, sizeof(dname), "div$%llu", (unsigned long long)divisor);
    snprintf(mname, sizeof(mname), "mod$%llu", (unsigned long long)divisor);
    if (!rb_ensure_fn(rb, dname, GDP_FN_DIV, divisor)) return NULL;
    if (!rb_ensure_fn(rb, mname, GDP_FN_MOD, divisor)) return NULL;
    return gdp_e_get(rb->arena, dname, expr);
}

const gdp_e_t *gdp_rb_mod(gdp_rule_builder_t *rb, const gdp_e_t *expr, uint64_t divisor) {
    if (!rb || !rb->arena || !expr || divisor == 0u) return NULL;
    char dname[48], mname[48];
    snprintf(dname, sizeof(dname), "div$%llu", (unsigned long long)divisor);
    snprintf(mname, sizeof(mname), "mod$%llu", (unsigned long long)divisor);
    if (!rb_ensure_fn(rb, dname, GDP_FN_DIV, divisor)) return NULL;
    if (!rb_ensure_fn(rb, mname, GDP_FN_MOD, divisor)) return NULL;
    return gdp_e_get(rb->arena, mname, expr);
}

const gdp_e_t *gdp_rb_const_fn(gdp_rule_builder_t *rb, const char *name, uint64_t value,
                               const gdp_e_t *arg) {
    if (!rb || !rb->arena || !name || !arg) return NULL;
    if (!rb_ensure_fn(rb, name, GDP_FN_CONST, value)) return NULL;
    return gdp_e_get(rb->arena, name, arg);
}

/* Maps, input maps, sums, counts */
bool gdp_rb_add_map(gdp_rule_builder_t *rb, const char *name, uint64_t default_val) {
    if (!rb || !rb->arena || !name) return false;
    if (rb->n_maps == rb->cap_maps) {
        size_t nc = rb->cap_maps ? rb->cap_maps * 2u : 8u;
        gdp_rb_map_t *na = (gdp_rb_map_t *)gdp_arena_alloc(rb->arena, nc * sizeof(gdp_rb_map_t), sizeof(void *));
        if (!na) return false;
        if (rb->n_maps > 0) memcpy(na, rb->maps, rb->n_maps * sizeof(gdp_rb_map_t));
        rb->maps = na;
        rb->cap_maps = nc;
    }
    rb->maps[rb->n_maps].name = gdp_arena_strdup(rb->arena, name);
    rb->maps[rb->n_maps].default_val = default_val;
    rb->n_maps++;
    return !rb->arena->oom;
}

static bool rb_push_map_step(gdp_rule_builder_t *rb, const char *map_name,
                             const char *each_var, const gdp_e_t *key, const gdp_e_t *value) {
    if (!rb || !rb->arena || !map_name || !value) return false;
    if (rb->n_step_maps == rb->cap_step_maps) {
        size_t nc = rb->cap_step_maps ? rb->cap_step_maps * 2u : 8u;
        gdp_rb_map_step_t *na = (gdp_rb_map_step_t *)gdp_arena_alloc(
            rb->arena, nc * sizeof(gdp_rb_map_step_t), sizeof(void *));
        if (!na) return false;
        if (rb->n_step_maps > 0) memcpy(na, rb->step_maps, rb->n_step_maps * sizeof(gdp_rb_map_step_t));
        rb->step_maps = na;
        rb->cap_step_maps = nc;
    }
    rb->step_maps[rb->n_step_maps].map_name = gdp_arena_strdup(rb->arena, map_name);
    rb->step_maps[rb->n_step_maps].each_var = each_var ? gdp_arena_strdup(rb->arena, each_var) : NULL;
    rb->step_maps[rb->n_step_maps].key = key;
    rb->step_maps[rb->n_step_maps].value = value;
    rb->n_step_maps++;
    return !rb->arena->oom;
}

bool gdp_rb_set_map_step_point(gdp_rule_builder_t *rb, const char *map_name,
                               const gdp_e_t *key, const gdp_e_t *value) {
    if (!key) return false;
    return rb_push_map_step(rb, map_name, NULL, key, value);
}

bool gdp_rb_set_map_step_each(gdp_rule_builder_t *rb, const char *map_name,
                              const char *each_var, const gdp_e_t *value) {
    if (!each_var || !each_var[0]) return false;
    return rb_push_map_step(rb, map_name, each_var, NULL, value);
}

bool gdp_rb_add_input_map(gdp_rule_builder_t *rb, const char *name) {
    return rb && name && rb_push_str(rb->arena, &rb->input_maps, &rb->n_input_maps, &rb->cap_input_maps, name);
}

bool gdp_rb_add_sum(gdp_rule_builder_t *rb, const char *name, const char *key_var,
                    const gdp_e_t *term, const gdp_c_t *reset_cond) {
    if (!rb || !rb->arena || !name || !key_var || !term) return false;
    if (rb->n_sums == rb->cap_sums) {
        size_t nc = rb->cap_sums ? rb->cap_sums * 2u : 8u;
        gdp_rb_sum_t *na = (gdp_rb_sum_t *)gdp_arena_alloc(rb->arena, nc * sizeof(gdp_rb_sum_t), sizeof(void *));
        if (!na) return false;
        if (rb->n_sums > 0) memcpy(na, rb->sums, rb->n_sums * sizeof(gdp_rb_sum_t));
        rb->sums = na;
        rb->cap_sums = nc;
    }
    rb->sums[rb->n_sums].name = gdp_arena_strdup(rb->arena, name);
    rb->sums[rb->n_sums].key_var = gdp_arena_strdup(rb->arena, key_var);
    rb->sums[rb->n_sums].term = term;
    rb->sums[rb->n_sums].reset = reset_cond;
    rb->n_sums++;
    return !rb->arena->oom;
}

bool gdp_rb_add_map_sum(gdp_rule_builder_t *rb, const char *name, const char *map_name) {
    if (!rb || !rb->arena || !name || !map_name) return false;
    const gdp_e_t *term = gdp_e_get(rb->arena, map_name, gdp_e_var(rb->arena, "k"));
    return term && gdp_rb_add_sum(rb, name, "k", term, NULL);
}

bool gdp_rb_add_count(gdp_rule_builder_t *rb, const char *name, const char *j_var,
                      const char *key_var, const gdp_e_t *below, const gdp_e_t *body,
                      const char *lo_var, bool has_base, uint64_t base_val) {
    if (!rb || !rb->arena || !name || !j_var || !key_var || !below || !body) return false;
    if (rb->n_counts == rb->cap_counts) {
        size_t nc = rb->cap_counts ? rb->cap_counts * 2u : 8u;
        gdp_rb_count_t *na = (gdp_rb_count_t *)gdp_arena_alloc(
            rb->arena, nc * sizeof(gdp_rb_count_t), sizeof(void *));
        if (!na) return false;
        if (rb->n_counts > 0) memcpy(na, rb->counts, rb->n_counts * sizeof(gdp_rb_count_t));
        rb->counts = na;
        rb->cap_counts = nc;
    }
    gdp_rb_count_t *c = &rb->counts[rb->n_counts++];
    c->name = gdp_arena_strdup(rb->arena, name);
    c->j_var = gdp_arena_strdup(rb->arena, j_var);
    c->key_var = gdp_arena_strdup(rb->arena, key_var);
    c->lo_var = lo_var ? gdp_arena_strdup(rb->arena, lo_var) : NULL;
    c->below = below;
    c->body = body;
    c->base_val = base_val;
    c->has_base = has_base ? 1u : 0u;
    c->_pad = 0u;
    return !rb->arena->oom;
}

/* Stateless function / decision builder wrappers */
void gdp_fb_init(gdp_fun_builder_t *fb, gdp_arena_t *arena, const char *name) {
    if (fb) gdp_rb_init(&fb->rb, arena, name);
}
bool gdp_fb_add_param(gdp_fun_builder_t *fb, const char *name) {
    return fb && gdp_rb_add_param(&fb->rb, name);
}
bool gdp_fb_add_upto_param(gdp_fun_builder_t *fb, const char *name, uint64_t max_val) {
    return fb && gdp_rb_add_upto_param(&fb->rb, name, max_val);
}
bool gdp_fb_add_bool_param(gdp_fun_builder_t *fb, const char *name) {
    return fb && gdp_rb_add_bool_param(&fb->rb, name);
}
bool gdp_fb_add_choice_param(gdp_fun_builder_t *fb, const char *name, uint64_t n_variants) {
    return fb && gdp_rb_add_choice_param(&fb->rb, name, n_variants);
}
bool gdp_fb_add_option_param(gdp_fun_builder_t *fb, const char *name) {
    return fb && gdp_rb_add_option_param(&fb->rb, name);
}
bool gdp_fb_add_input(gdp_fun_builder_t *fb, const char *name) {
    return fb && gdp_rb_add_input(&fb->rb, name);
}
bool gdp_fb_add_upto_input(gdp_fun_builder_t *fb, const char *name, uint64_t max_val) {
    return fb && gdp_rb_add_upto_input(&fb->rb, name, max_val);
}
bool gdp_fb_add_bool_input(gdp_fun_builder_t *fb, const char *name) {
    return fb && gdp_rb_add_bool_input(&fb->rb, name);
}
bool gdp_fb_add_choice_input(gdp_fun_builder_t *fb, const char *name, uint64_t n_variants) {
    return fb && gdp_rb_add_choice_input(&fb->rb, name, n_variants);
}
bool gdp_fb_add_option_input(gdp_fun_builder_t *fb, const char *name) {
    return fb && gdp_rb_add_option_input(&fb->rb, name);
}
bool gdp_fb_add_return(gdp_fun_builder_t *fb, const char *name, const gdp_e_t *expr) {
    if (!fb || !fb->rb.arena || !name || !expr) return false;
    return rb_push_e(fb->rb.arena, &fb->rb.init_state, &fb->rb.n_init_state, &fb->rb.cap_init_state, name, expr);
}
bool gdp_fb_add_flag(gdp_fun_builder_t *fb, const char *name, const gdp_c_t *cond) {
    return fb && gdp_rb_add_flag(&fb->rb, name, cond);
}
const gdp_e_t *gdp_fb_div(gdp_fun_builder_t *fb, const gdp_e_t *expr, uint64_t divisor) {
    return fb ? gdp_rb_div(&fb->rb, expr, divisor) : NULL;
}
const gdp_e_t *gdp_fb_mod(gdp_fun_builder_t *fb, const gdp_e_t *expr, uint64_t divisor) {
    return fb ? gdp_rb_mod(&fb->rb, expr, divisor) : NULL;
}
bool gdp_fb_conjoin_pre(gdp_fun_builder_t *fb, const gdp_c_t *cond) {
    return fb && gdp_rb_conjoin_pre(&fb->rb, cond);
}
bool gdp_fb_conjoin_assume(gdp_fun_builder_t *fb, const gdp_c_t *cond) {
    return fb && gdp_rb_conjoin_assume(&fb->rb, cond);
}
bool gdp_fb_add_law(gdp_fun_builder_t *fb, const char *name, const gdp_c_t *holds) {
    return fb && gdp_rb_add_law(&fb->rb, name, holds);
}

char *gdp_rb_to_prove_laws_json(const gdp_rule_builder_t *rb, size_t *out_len) {
    if (!rb || !rb->arena) return NULL;
    gdp_sb_t sb;
    sb_init(&sb);
    sb_puts(&sb, "{\"op\":\"prove_laws\",\"machine\":{\"name\":");
    sb_put_json_str(&sb, rb->name, strlen(rb->name));
    sb_puts(&sb, ",\"params\":[");
    for (size_t i = 0; i < rb->n_params; i++) {
        if (i > 0) sb_putc(&sb, ',');
        sb_put_json_str(&sb, rb->params[i], strlen(rb->params[i]));
    }
    sb_puts(&sb, "],\"inputs\":[");
    for (size_t i = 0; i < rb->n_inputs; i++) {
        if (i > 0) sb_putc(&sb, ',');
        sb_put_json_str(&sb, rb->inputs[i], strlen(rb->inputs[i]));
    }
    sb_puts(&sb, "],\"state\":{");
    for (size_t i = 0; i < rb->n_init_state; i++) {
        if (i > 0) sb_putc(&sb, ',');
        sb_put_json_str(&sb, rb->init_state[i].name, strlen(rb->init_state[i].name));
        sb_putc(&sb, ':');
        sb_enc_e_interchange(&sb, rb->init_state[i].expr);
    }
    sb_putc(&sb, '}');
    if (rb->n_maps > 0) {
        sb_puts(&sb, ",\"maps\":{");
        for (size_t i = 0; i < rb->n_maps; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_put_json_str(&sb, rb->maps[i].name, strlen(rb->maps[i].name));
            sb_putc(&sb, ':');
            sb_put_u64(&sb, rb->maps[i].default_val);
        }
        sb_putc(&sb, '}');
    }
    if (rb->n_input_maps > 0) {
        sb_puts(&sb, ",\"inputMaps\":[");
        for (size_t i = 0; i < rb->n_input_maps; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_put_json_str(&sb, rb->input_maps[i], strlen(rb->input_maps[i]));
        }
        sb_putc(&sb, ']');
    }
    sb_puts(&sb, ",\"step\":{");
    bool step_sep = false;
    if (rb->n_flags > 0) {
        sb_puts(&sb, "\"flags\":{");
        for (size_t i = 0; i < rb->n_flags; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_put_json_str(&sb, rb->flags[i].name, strlen(rb->flags[i].name));
            sb_putc(&sb, ':');
            sb_enc_c_interchange(&sb, rb->flags[i].cond);
        }
        sb_putc(&sb, '}');
        step_sep = true;
    }
    if (rb->n_step_state > 0) {
        if (step_sep) sb_putc(&sb, ',');
        sb_puts(&sb, "\"state\":{");
        for (size_t i = 0; i < rb->n_step_state; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_put_json_str(&sb, rb->step_state[i].name, strlen(rb->step_state[i].name));
            sb_putc(&sb, ':');
            sb_enc_e_interchange(&sb, rb->step_state[i].expr);
        }
        sb_putc(&sb, '}');
        step_sep = true;
    }
    if (rb->n_step_maps > 0) {
        if (step_sep) sb_putc(&sb, ',');
        sb_puts(&sb, "\"maps\":{");
        for (size_t i = 0; i < rb->n_step_maps; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_put_json_str(&sb, rb->step_maps[i].map_name, strlen(rb->step_maps[i].map_name));
            sb_putc(&sb, ':');
            if (rb->step_maps[i].each_var) {
                sb_puts(&sb, "{\"each\":");
                sb_put_json_str(&sb, rb->step_maps[i].each_var, strlen(rb->step_maps[i].each_var));
                sb_puts(&sb, ",\"value\":");
                sb_enc_e_interchange(&sb, rb->step_maps[i].value);
                sb_putc(&sb, '}');
            } else {
                sb_puts(&sb, "{\"key\":");
                sb_enc_e_interchange(&sb, rb->step_maps[i].key);
                sb_puts(&sb, ",\"value\":");
                sb_enc_e_interchange(&sb, rb->step_maps[i].value);
                sb_putc(&sb, '}');
            }
        }
        sb_putc(&sb, '}');
    }
    sb_putc(&sb, '}');
    if (rb->pre) {
        sb_puts(&sb, ",\"pre\":");
        sb_enc_c_interchange(&sb, rb->pre);
    }
    if (rb->assume) {
        sb_puts(&sb, ",\"assume\":");
        sb_enc_c_interchange(&sb, rb->assume);
    }
    if (rb->n_sums > 0) {
        sb_puts(&sb, ",\"sums\":{");
        for (size_t i = 0; i < rb->n_sums; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_put_json_str(&sb, rb->sums[i].name, strlen(rb->sums[i].name));
            sb_puts(&sb, ":{\"key\":");
            sb_put_json_str(&sb, rb->sums[i].key_var, strlen(rb->sums[i].key_var));
            sb_puts(&sb, ",\"term\":");
            sb_enc_e_interchange(&sb, rb->sums[i].term);
            if (rb->sums[i].reset) {
                sb_puts(&sb, ",\"reset\":");
                sb_enc_c_interchange(&sb, rb->sums[i].reset);
            }
            sb_putc(&sb, '}');
        }
        sb_putc(&sb, '}');
    }
    if (rb->n_counts > 0) {
        sb_puts(&sb, ",\"counts\":{");
        for (size_t i = 0; i < rb->n_counts; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_put_json_str(&sb, rb->counts[i].name, strlen(rb->counts[i].name));
            sb_puts(&sb, ":{\"j\":");
            sb_put_json_str(&sb, rb->counts[i].j_var, strlen(rb->counts[i].j_var));
            sb_puts(&sb, ",\"key\":");
            sb_put_json_str(&sb, rb->counts[i].key_var, strlen(rb->counts[i].key_var));
            sb_puts(&sb, ",\"below\":");
            sb_enc_e_interchange(&sb, rb->counts[i].below);
            sb_puts(&sb, ",\"body\":");
            sb_enc_e_interchange(&sb, rb->counts[i].body);
            if (rb->counts[i].lo_var) {
                sb_puts(&sb, ",\"lo\":");
                sb_put_json_str(&sb, rb->counts[i].lo_var, strlen(rb->counts[i].lo_var));
            }
            if (rb->counts[i].has_base) {
                sb_puts(&sb, ",\"base\":");
                sb_put_u64(&sb, rb->counts[i].base_val);
            }
            sb_putc(&sb, '}');
        }
        sb_putc(&sb, '}');
    }
    if (rb->n_fns > 0) {
        sb_puts(&sb, ",\"fns\":{");
        for (size_t i = 0; i < rb->n_fns; i++) {
            if (i > 0) sb_putc(&sb, ',');
            sb_put_json_str(&sb, rb->fns[i].name, strlen(rb->fns[i].name));
            char js_buf[64];
            if (rb->fns[i].kind == GDP_FN_DIV) {
                snprintf(js_buf, sizeof(js_buf), "(x) => Math.floor(x / %llu)", (unsigned long long)rb->fns[i].arg);
                sb_puts(&sb, ":{\"js\":");
                sb_put_json_str(&sb, js_buf, strlen(js_buf));
                sb_puts(&sb, ",\"arity\":1,\"direct\":{\"kind\":\"div\",\"divisor\":");
                sb_put_u64(&sb, rb->fns[i].arg);
                sb_puts(&sb, "}}");
            } else if (rb->fns[i].kind == GDP_FN_MOD) {
                snprintf(js_buf, sizeof(js_buf), "(x) => x %% %llu", (unsigned long long)rb->fns[i].arg);
                sb_puts(&sb, ":{\"js\":");
                sb_put_json_str(&sb, js_buf, strlen(js_buf));
                sb_puts(&sb, ",\"arity\":1,\"direct\":{\"kind\":\"mod\",\"divisor\":");
                sb_put_u64(&sb, rb->fns[i].arg);
                sb_puts(&sb, "}}");
            } else {
                snprintf(js_buf, sizeof(js_buf), "() => %llu", (unsigned long long)rb->fns[i].arg);
                sb_puts(&sb, ":{\"js\":");
                sb_put_json_str(&sb, js_buf, strlen(js_buf));
                sb_puts(&sb, ",\"arity\":1,\"direct\":{\"kind\":\"const\",\"value\":");
                sb_put_u64(&sb, rb->fns[i].arg);
                sb_puts(&sb, "}}");
            }
        }
        sb_putc(&sb, '}');
        /* Emit Euclidean division axioms in `facts` for each unique div/mod divisor */
        bool any_divmod = false;
        for (size_t i = 0; i < rb->n_fns; i++) {
            if (rb->fns[i].kind == GDP_FN_DIV || rb->fns[i].kind == GDP_FN_MOD) {
                any_divmod = true;
                break;
            }
        }
        if (any_divmod) {
            sb_puts(&sb, ",\"facts\":[");
            bool fsep = false;
            for (size_t i = 0; i < rb->n_fns; i++) {
                if (rb->fns[i].kind != GDP_FN_DIV) continue;
                uint64_t d = rb->fns[i].arg;
                bool dup = false;
                for (size_t j = 0; j < i; j++) {
                    if (rb->fns[j].kind == GDP_FN_DIV && rb->fns[j].arg == d) { dup = true; break; }
                }
                if (dup) continue;
                if (fsep) sb_putc(&sb, ',');
                char buf[512];
                snprintf(buf, sizeof(buf),
                    "{\"name\":\"mod$%llu: euclid\",\"forall\":\"x$m\",\"holds\":{"
                    "\"op\":\"=\",\"a\":{\"op\":\"var\",\"name\":\"x$m\"},"
                    "\"b\":{\"op\":\"add\",\"a\":{\"op\":\"mul\",\"k\":%llu,"
                    "\"a\":{\"op\":\"get\",\"map\":\"div$%llu\",\"key\":{\"op\":\"var\",\"name\":\"x$m\"}}},"
                    "\"b\":{\"op\":\"get\",\"map\":\"mod$%llu\",\"key\":{\"op\":\"var\",\"name\":\"x$m\"}}}}},"
                    "{\"name\":\"mod$%llu: bound\",\"forall\":\"x$m\",\"holds\":{"
                    "\"op\":\"<\",\"a\":{\"op\":\"get\",\"map\":\"mod$%llu\",\"key\":{\"op\":\"var\",\"name\":\"x$m\"}},"
                    "\"b\":{\"op\":\"const\",\"value\":%llu}}}",
                    (unsigned long long)d, (unsigned long long)d, (unsigned long long)d,
                    (unsigned long long)d, (unsigned long long)d, (unsigned long long)d,
                    (unsigned long long)d);
                sb_puts(&sb, buf);
                fsep = true;
            }
            sb_putc(&sb, ']');
        }
    }
    sb_puts(&sb, "},\"laws\":[");
    for (size_t i = 0; i < rb->n_laws; i++) {
        if (i > 0) sb_putc(&sb, ',');
        sb_puts(&sb, "{\"name\":");
        sb_put_json_str(&sb, rb->laws[i].name, strlen(rb->laws[i].name));
        sb_puts(&sb, ",\"holds\":");
        sb_enc_c_interchange(&sb, rb->laws[i].cond);
        sb_putc(&sb, '}');
    }
    sb_puts(&sb, "]}");
    return sb_finish_arena(&sb, rb->arena, out_len);
}
