/*
 * Independent ISO C11 exact-Q verifier for biruni-morse-exact-cert.
 *
 * Implements arbitrary-precision signed integers (base 10^9 limbs, fail-closed
 * overflow bounds), exact reduced rationals BigQ, exact Lagrange congruent
 * diagonalization over Q (with zero-diagonal hyperbolic lift), exact rational
 * Gaussian-elimination determinant over BigQ, exact rational interval
 * Sylvester-Gershgorin box checks, exact al-Biruni 1D/2D/3D stereographic &
 * SO(3) chart-switch checks, strict float-free JSON parsing with nesting-depth
 * guard, and FIPS 180-4 SHA-256 canonical transcript hashing.
 *
 * Zero floating-point arithmetic; zero external libraries.
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BIG_BASE 1000000000U
#define BIG_MAX_LIMBS 96
#define MAT_DIM 6
#define J_MAX_DEPTH 64

static void die(const char *msg) {
    fprintf(stderr, "VERIFY_FAIL: %s\n", msg);
    exit(1);
}

/* =========================================================================
 * FIPS 180-4 SHA-256
 * ========================================================================= */

typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} Sha256Ctx;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static void sha256_transform(Sha256Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)block[i * 4] << 24) |
               ((uint32_t)block[i * 4 + 1] << 16) |
               ((uint32_t)block[i * 4 + 2] << 8) |
               ((uint32_t)block[i * 4 + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = ctx->state[0], b = ctx->state[1], c = ctx->state[2], d = ctx->state[3];
    uint32_t e = ctx->state[4], f = ctx->state[5], g = ctx->state[6], h = ctx->state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + s1 + ch + SHA256_K[i] + w[i];
        uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->state[0] += a; ctx->state[1] += b; ctx->state[2] += c; ctx->state[3] += d;
    ctx->state[4] += e; ctx->state[5] += f; ctx->state[6] += g; ctx->state[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    ctx->datalen = 0;
    ctx->bitlen = 0;
    ctx->state[0] = 0x6a09e667U; ctx->state[1] = 0xbb67ae85U;
    ctx->state[2] = 0x3c6ef372U; ctx->state[3] = 0xa54ff53aU;
    ctx->state[4] = 0x510e527fU; ctx->state[5] = 0x9b05688cU;
    ctx->state[6] = 0x1f83d9abU; ctx->state[7] = 0x5be0cd19U;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->data[ctx->datalen++] = buf[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512;
            ctx->datalen = 0;
        }
    }
}

static void sha256_final_hex(Sha256Ctx *ctx, char out_hex[65]) {
    size_t i = ctx->datalen;
    ctx->bitlen += (uint64_t)ctx->datalen * 8ULL;
    ctx->data[i++] = 0x80;
    if (i > 56) {
        while (i < 64) ctx->data[i++] = 0x00;
        sha256_transform(ctx, ctx->data);
        i = 0;
    }
    while (i < 56) ctx->data[i++] = 0x00;
    for (int j = 0; j < 8; ++j) {
        ctx->data[56 + j] = (uint8_t)((ctx->bitlen >> (56 - 8 * j)) & 0xffU);
    }
    sha256_transform(ctx, ctx->data);
    static const char hex[] = "0123456789abcdef";
    for (int j = 0; j < 8; ++j) {
        uint32_t v = ctx->state[j];
        for (int k = 0; k < 8; ++k) {
            out_hex[j * 8 + k] = hex[(v >> (28 - 4 * k)) & 0xfU];
        }
    }
    out_hex[64] = '\0';
}

/* =========================================================================
 * Arbitrary-precision signed integer BigInt (base 10^9) & exact rational BigQ
 * ========================================================================= */

typedef struct {
    int sign; /* -1, 0, +1 */
    int len;
    uint32_t limbs[BIG_MAX_LIMBS];
} BigInt;

typedef struct {
    BigInt num;
    BigInt den; /* always strictly positive, gcd(|num|, den) == 1 */
} BigQ;

static void bi_zero(BigInt *a) {
    a->sign = 0;
    a->len = 0;
}

static void bi_trim(BigInt *a) {
    while (a->len > 0 && a->limbs[a->len - 1] == 0) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

static void bi_from_i64(BigInt *a, int64_t v) {
    bi_zero(a);
    if (v == 0) return;
    uint64_t mag;
    if (v < 0) {
        a->sign = -1;
        mag = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        a->sign = 1;
        mag = (uint64_t)v;
    }
    while (mag > 0) {
        if (a->len >= BIG_MAX_LIMBS) die("BigInt overflow in from_i64");
        a->limbs[a->len++] = (uint32_t)(mag % BIG_BASE);
        mag /= BIG_BASE;
    }
}

static void bi_mul_u32_add(BigInt *a, uint32_t mul, uint32_t add) {
    uint64_t carry = add;
    for (int i = 0; i < a->len; ++i) {
        uint64_t cur = (uint64_t)a->limbs[i] * (uint64_t)mul + carry;
        a->limbs[i] = (uint32_t)(cur % BIG_BASE);
        carry = cur / BIG_BASE;
    }
    while (carry > 0) {
        if (a->len >= BIG_MAX_LIMBS) die("BigInt overflow in mul_u32_add");
        a->limbs[a->len++] = (uint32_t)(carry % BIG_BASE);
        carry /= BIG_BASE;
    }
    if (a->len > 0 && a->sign == 0) a->sign = 1;
    bi_trim(a);
}

static void bi_from_str(BigInt *a, const char *s) {
    if (!s || !*s) die("empty integer string");
    bi_zero(a);
    int neg = 0;
    size_t pos = 0;
    if (s[pos] == '-') {
        neg = 1;
        pos++;
    } else if (s[pos] == '+') {
        pos++;
    }
    if (!isdigit((unsigned char)s[pos])) die("invalid integer literal");
    while (s[pos] != '\0') {
        if (!isdigit((unsigned char)s[pos])) die("non-digit in integer literal");
        bi_mul_u32_add(a, 10U, (uint32_t)(s[pos] - '0'));
        pos++;
    }
    if (a->len > 0) a->sign = neg ? -1 : 1;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = a->len - 1; i >= 0; --i) {
        if (a->limbs[i] != b->limbs[i]) {
            return (a->limbs[i] < b->limbs[i]) ? -1 : 1;
        }
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static void bi_add_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    int n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t av = (i < a->len) ? a->limbs[i] : 0U;
        uint64_t bv = (i < b->len) ? b->limbs[i] : 0U;
        uint64_t sum = av + bv + carry;
        if (sum >= BIG_BASE) {
            out->limbs[i] = (uint32_t)(sum - BIG_BASE);
            carry = 1;
        } else {
            out->limbs[i] = (uint32_t)sum;
            carry = 0;
        }
    }
    out->len = n;
    if (carry > 0) {
        if (out->len >= BIG_MAX_LIMBS) die("BigInt overflow in add_abs");
        out->limbs[out->len++] = (uint32_t)carry;
    }
    out->sign = (out->len > 0) ? 1 : 0;
}

/* Assumes |a| >= |b| */
static void bi_sub_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    int64_t borrow = 0;
    for (int i = 0; i < a->len; ++i) {
        int64_t av = (int64_t)a->limbs[i];
        int64_t bv = (i < b->len) ? (int64_t)b->limbs[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += (int64_t)BIG_BASE;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out->limbs[i] = (uint32_t)diff;
    }
    out->len = a->len;
    out->sign = 1;
    bi_trim(out);
}

static void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) { *out = *b; return; }
    if (b->sign == 0) { *out = *a; return; }
    BigInt tmp;
    if (a->sign == b->sign) {
        bi_add_abs(&tmp, a, b);
        tmp.sign = a->sign;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_zero(&tmp);
        } else if (c > 0) {
            bi_sub_abs(&tmp, a, b);
            tmp.sign = a->sign;
        } else {
            bi_sub_abs(&tmp, b, a);
            tmp.sign = b->sign;
        }
    }
    *out = tmp;
}

static void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_zero(out);
        return;
    }
    if (a->len + b->len > BIG_MAX_LIMBS) die("BigInt overflow in mul");
    BigInt res;
    memset(&res, 0, sizeof(res));
    res.len = a->len + b->len;
    for (int i = 0; i < a->len; ++i) {
        uint64_t carry = 0;
        uint64_t av = a->limbs[i];
        for (int j = 0; j < b->len; ++j) {
            uint64_t cur = (uint64_t)res.limbs[i + j] + av * (uint64_t)b->limbs[j] + carry;
            res.limbs[i + j] = (uint32_t)(cur % BIG_BASE);
            carry = cur / BIG_BASE;
        }
        int k = i + b->len;
        while (carry > 0) {
            if (k >= BIG_MAX_LIMBS) die("BigInt carry overflow in mul");
            uint64_t cur = (uint64_t)res.limbs[k] + carry;
            res.limbs[k] = (uint32_t)(cur % BIG_BASE);
            carry = cur / BIG_BASE;
            k++;
            if (k > res.len) res.len = k;
        }
    }
    res.sign = a->sign * b->sign;
    bi_trim(&res);
    *out = res;
}

static void bi_mul_u32(BigInt *out, const BigInt *a, uint32_t m) {
    if (a->sign == 0 || m == 0) {
        bi_zero(out);
        return;
    }
    BigInt res;
    res.len = a->len;
    uint64_t carry = 0;
    for (int i = 0; i < a->len; ++i) {
        uint64_t cur = (uint64_t)a->limbs[i] * (uint64_t)m + carry;
        res.limbs[i] = (uint32_t)(cur % BIG_BASE);
        carry = cur / BIG_BASE;
    }
    if (carry > 0) {
        if (res.len >= BIG_MAX_LIMBS) die("BigInt overflow in mul_u32");
        res.limbs[res.len++] = (uint32_t)carry;
    }
    res.sign = a->sign;
    bi_trim(&res);
    *out = res;
}

/* Unsigned division |a| / |b| -> quotient q, remainder r (b != 0). */
static void bi_divmod_abs(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    if (b->sign == 0) die("BigInt division by zero");
    BigInt q, r;
    bi_zero(&q);
    bi_zero(&r);
    if (bi_cmp_abs(a, b) < 0) {
        r = *a;
        if (r.len > 0) r.sign = 1;
        if (q_out) *q_out = q;
        if (r_out) *r_out = r;
        return;
    }
    BigInt b_pos = *b;
    b_pos.sign = 1;
    q.len = a->len;
    memset(q.limbs, 0, sizeof(q.limbs));
    for (int i = a->len - 1; i >= 0; --i) {
        /* r = r * BIG_BASE + a->limbs[i] */
        if (r.len > 0) {
            if (r.len >= BIG_MAX_LIMBS) die("BigInt overflow in divmod shift");
            for (int k = r.len; k > 0; --k) r.limbs[k] = r.limbs[k - 1];
            r.limbs[0] = a->limbs[i];
            r.len++;
        } else if (a->limbs[i] > 0) {
            r.limbs[0] = a->limbs[i];
            r.len = 1;
            r.sign = 1;
        }
        uint32_t lo = 0, hi = BIG_BASE - 1, best = 0;
        if (bi_cmp_abs(&r, &b_pos) >= 0) {
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod;
                bi_mul_u32(&prod, &b_pos, mid);
                int c = bi_cmp_abs(&prod, &r);
                if (c <= 0) {
                    best = mid;
                    if (c == 0) break;
                    lo = mid + 1;
                } else {
                    if (mid == 0) break;
                    hi = mid - 1;
                }
            }
            if (best > 0) {
                BigInt prod;
                bi_mul_u32(&prod, &b_pos, best);
                bi_sub_abs(&r, &r, &prod);
            }
        }
        q.limbs[i] = best;
    }
    q.sign = 1;
    bi_trim(&q);
    bi_trim(&r);
    if (q_out) *q_out = q;
    if (r_out) *r_out = r;
}

static void bi_gcd(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt x = *a, y = *b;
    if (x.len > 0) x.sign = 1;
    if (y.len > 0) y.sign = 1;
    while (y.sign != 0) {
        BigInt rem;
        bi_divmod_abs(&x, &y, NULL, &rem);
        x = y;
        y = rem;
    }
    *out = x;
}

static void bq_norm(BigQ *q) {
    if (q->den.sign == 0) die("BigQ zero denominator");
    if (q->den.sign < 0) {
        q->den.sign = 1;
        q->num.sign = -q->num.sign;
    }
    if (q->num.sign == 0) {
        bi_from_i64(&q->den, 1);
        return;
    }
    BigInt g;
    bi_gcd(&g, &q->num, &q->den);
    if (g.len > 1 || (g.len == 1 && g.limbs[0] > 1)) {
        int sgn = q->num.sign;
        BigInt qn, qd;
        bi_divmod_abs(&q->num, &g, &qn, NULL);
        bi_divmod_abs(&q->den, &g, &qd, NULL);
        qn.sign = sgn;
        qd.sign = 1;
        q->num = qn;
        q->den = qd;
    }
}

static void bq_from_i64(BigQ *q, int64_t num, int64_t den) {
    bi_from_i64(&q->num, num);
    bi_from_i64(&q->den, den);
    bq_norm(q);
}

static void bq_from_strs(BigQ *q, const char *num_s, const char *den_s) {
    bi_from_str(&q->num, num_s);
    bi_from_str(&q->den, den_s);
    if (q->den.sign <= 0) die("rational denominator must be strictly positive");
    bq_norm(q);
}

static void bq_add(BigQ *out, const BigQ *a, const BigQ *b) {
    BigInt t1, t2;
    BigQ res;
    bi_mul(&t1, &a->num, &b->den);
    bi_mul(&t2, &b->num, &a->den);
    bi_add(&res.num, &t1, &t2);
    bi_mul(&res.den, &a->den, &b->den);
    bq_norm(&res);
    *out = res;
}

static void bq_sub(BigQ *out, const BigQ *a, const BigQ *b) {
    BigQ nb = *b;
    nb.num.sign = -nb.num.sign;
    bq_add(out, a, &nb);
}

static void bq_mul(BigQ *out, const BigQ *a, const BigQ *b) {
    BigQ res;
    bi_mul(&res.num, &a->num, &b->num);
    bi_mul(&res.den, &a->den, &b->den);
    bq_norm(&res);
    *out = res;
}

static void bq_div(BigQ *out, const BigQ *a, const BigQ *b) {
    if (b->num.sign == 0) die("BigQ division by zero");
    BigQ res;
    bi_mul(&res.num, &a->num, &b->den);
    bi_mul(&res.den, &a->den, &b->num);
    bq_norm(&res);
    *out = res;
}

static void bq_neg(BigQ *out, const BigQ *a) {
    *out = *a;
    out->num.sign = -out->num.sign;
}

static int bq_cmp(const BigQ *a, const BigQ *b) {
    if (a->num.sign != b->num.sign) return (a->num.sign < b->num.sign) ? -1 : 1;
    if (a->num.sign == 0) return 0;
    BigInt lhs, rhs;
    bi_mul(&lhs, &a->num, &b->den);
    bi_mul(&rhs, &b->num, &a->den);
    return bi_cmp(&lhs, &rhs);
}

static int bq_eq(const BigQ *a, const BigQ *b) {
    return bi_cmp(&a->num, &b->num) == 0 && bi_cmp(&a->den, &b->den) == 0;
}

static int bq_is_zero(const BigQ *a) {
    return a->num.sign == 0;
}

static int bq_is_one(const BigQ *a) {
    return a->num.sign == 1 && a->num.len == 1 && a->num.limbs[0] == 1 &&
           a->den.sign == 1 && a->den.len == 1 && a->den.limbs[0] == 1;
}

static int bq_is_pm_one(const BigQ *a) {
    return (a->num.sign == 1 || a->num.sign == -1) &&
           a->num.len == 1 && a->num.limbs[0] == 1 &&
           a->den.sign == 1 && a->den.len == 1 && a->den.limbs[0] == 1;
}

/* =========================================================================
 * Strict float-free JSON DOM parser (memory-managed for zero-leak LSan)
 * ========================================================================= */

typedef enum {
    J_NULL,
    J_BOOL,
    J_INT,
    J_STR,
    J_ARR,
    J_OBJ
} JType;

typedef struct JVal JVal;

typedef struct {
    char *key;
    JVal *val;
} JMember;

struct JVal {
    JType type;
    int bool_val;
    int64_t int_val;
    char *str_val;
    JVal **items;
    size_t len;
    JMember *members;
};

typedef struct {
    const char *src;
    size_t pos;
    size_t len;
    size_t depth;
} JParser;

static void j_free(JVal *v) {
    if (!v) return;
    if (v->type == J_STR) {
        free(v->str_val);
    } else if (v->type == J_ARR) {
        for (size_t i = 0; i < v->len; ++i) j_free(v->items[i]);
        free(v->items);
    } else if (v->type == J_OBJ) {
        for (size_t i = 0; i < v->len; ++i) {
            free(v->members[i].key);
            j_free(v->members[i].val);
        }
        free(v->members);
    }
    free(v);
}

static void j_skip_ws(JParser *p) {
    while (p->pos < p->len) {
        char c = p->src[p->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') p->pos++;
        else break;
    }
}

static JVal *j_alloc(JType t) {
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    if (!v) die("out of memory");
    v->type = t;
    return v;
}

static char *j_parse_raw_string(JParser *p) {
    if (p->pos >= p->len || p->src[p->pos] != '"') die("expected '\"'");
    p->pos++;
    size_t cap = 64, n = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) die("out of memory");
    while (p->pos < p->len) {
        char c = p->src[p->pos++];
        if (c == '"') {
            buf[n] = '\0';
            return buf;
        }
        if (c == '\\') {
            if (p->pos >= p->len) die("unterminated escape");
            char e = p->src[p->pos++];
            switch (e) {
                case '"': c = '"'; break;
                case '\\': c = '\\'; break;
                case '/': c = '/'; break;
                case 'n': c = '\n'; break;
                case 'r': c = '\r'; break;
                case 't': c = '\t'; break;
                default: die("unsupported JSON escape");
            }
        }
        if (n + 2 > cap) {
            cap *= 2;
            char *nb = (char *)realloc(buf, cap);
            if (!nb) die("out of memory");
            buf = nb;
        }
        buf[n++] = c;
    }
    die("unterminated JSON string");
    return NULL;
}

static JVal *j_parse_val(JParser *p);

static JVal *j_parse_arr(JParser *p) {
    if (p->depth >= J_MAX_DEPTH) die("JSON nesting depth exceeded");
    p->depth++;
    p->pos++; /* '[' */
    JVal *arr = j_alloc(J_ARR);
    size_t cap = 0;
    j_skip_ws(p);
    if (p->pos < p->len && p->src[p->pos] == ']') {
        p->pos++;
        p->depth--;
        return arr;
    }
    for (;;) {
        j_skip_ws(p);
        JVal *item = j_parse_val(p);
        if (arr->len == cap) {
            cap = (cap == 0) ? 8 : cap * 2;
            JVal **ni = (JVal **)realloc(arr->items, cap * sizeof(JVal *));
            if (!ni) die("out of memory");
            arr->items = ni;
        }
        arr->items[arr->len++] = item;
        j_skip_ws(p);
        if (p->pos >= p->len) die("unterminated array");
        if (p->src[p->pos] == ',') {
            p->pos++;
        } else if (p->src[p->pos] == ']') {
            p->pos++;
            p->depth--;
            return arr;
        } else {
            die("expected ',' or ']' in array");
        }
    }
}

static JVal *j_parse_obj(JParser *p) {
    if (p->depth >= J_MAX_DEPTH) die("JSON nesting depth exceeded");
    p->depth++;
    p->pos++; /* '{' */
    JVal *obj = j_alloc(J_OBJ);
    size_t cap = 0;
    j_skip_ws(p);
    if (p->pos < p->len && p->src[p->pos] == '}') {
        p->pos++;
        p->depth--;
        return obj;
    }
    for (;;) {
        j_skip_ws(p);
        char *key = j_parse_raw_string(p);
        j_skip_ws(p);
        if (p->pos >= p->len || p->src[p->pos] != ':') die("expected ':' in object");
        p->pos++;
        j_skip_ws(p);
        JVal *val = j_parse_val(p);
        if (obj->len == cap) {
            cap = (cap == 0) ? 8 : cap * 2;
            JMember *nm = (JMember *)realloc(obj->members, cap * sizeof(JMember));
            if (!nm) die("out of memory");
            obj->members = nm;
        }
        obj->members[obj->len].key = key;
        obj->members[obj->len].val = val;
        obj->len++;
        j_skip_ws(p);
        if (p->pos >= p->len) die("unterminated object");
        if (p->src[p->pos] == ',') {
            p->pos++;
        } else if (p->src[p->pos] == '}') {
            p->pos++;
            p->depth--;
            return obj;
        } else {
            die("expected ',' or '}' in object");
        }
    }
}

static JVal *j_parse_int(JParser *p) {
    size_t start = p->pos;
    int neg = 0;
    if (p->src[p->pos] == '-') {
        neg = 1;
        p->pos++;
    }
    if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) die("invalid number");
    uint64_t acc = 0;
    while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) {
        uint64_t d = (uint64_t)(p->src[p->pos++] - '0');
        if (acc > (UINT64_MAX - d) / 10ULL) die("JSON integer overflow");
        acc = acc * 10ULL + d;
    }
    if (p->pos < p->len) {
        char nxt = p->src[p->pos];
        if (nxt == '.' || nxt == 'e' || nxt == 'E') {
            die("floating-point JSON literal rejected");
        }
    }
    if (p->pos == start) die("empty number");
    JVal *v = j_alloc(J_INT);
    if (neg) {
        if (acc > (uint64_t)INT64_MAX + 1ULL) die("JSON signed int underflow");
        v->int_val = (acc == (uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)acc;
    } else {
        if (acc > (uint64_t)INT64_MAX) die("JSON signed int overflow");
        v->int_val = (int64_t)acc;
    }
    return v;
}

static JVal *j_parse_val(JParser *p) {
    j_skip_ws(p);
    if (p->pos >= p->len) die("unexpected EOF in JSON");
    char c = p->src[p->pos];
    if (c == '"') {
        JVal *v = j_alloc(J_STR);
        v->str_val = j_parse_raw_string(p);
        return v;
    }
    if (c == '[') return j_parse_arr(p);
    if (c == '{') return j_parse_obj(p);
    if (c == '-' || isdigit((unsigned char)c)) return j_parse_int(p);
    if (p->len - p->pos >= 4 && memcmp(p->src + p->pos, "true", 4) == 0) {
        p->pos += 4;
        JVal *v = j_alloc(J_BOOL);
        v->bool_val = 1;
        return v;
    }
    if (p->len - p->pos >= 5 && memcmp(p->src + p->pos, "false", 5) == 0) {
        p->pos += 5;
        JVal *v = j_alloc(J_BOOL);
        v->bool_val = 0;
        return v;
    }
    if (p->len - p->pos >= 4 && memcmp(p->src + p->pos, "null", 4) == 0) {
        p->pos += 4;
        return j_alloc(J_NULL);
    }
    die("unexpected token in JSON");
    return NULL;
}

static const JVal *j_get(const JVal *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) die("expected JSON object");
    for (size_t i = 0; i < obj->len; ++i) {
        if (strcmp(obj->members[i].key, key) == 0) return obj->members[i].val;
    }
    die("missing required JSON key");
    return NULL;
}

static const char *j_as_str(const JVal *v) {
    if (!v || v->type != J_STR || v->str_val[0] == '\0') die("expected non-empty string");
    return v->str_val;
}

static int64_t j_as_int(const JVal *v) {
    if (!v || v->type != J_INT) die("expected integer");
    return v->int_val;
}

static void j_as_bq(const JVal *v, BigQ *out) {
    if (!v || v->type != J_ARR || v->len != 2) die("expected rational pair [num, den]");
    const JVal *vn = v->items[0];
    const JVal *vd = v->items[1];
    if (vn->type == J_STR && vd->type == J_STR) {
        bq_from_strs(out, vn->str_val, vd->str_val);
    } else if (vn->type == J_INT && vd->type == J_INT) {
        if (vd->int_val <= 0) die("denominator must be positive");
        bq_from_i64(out, vn->int_val, vd->int_val);
    } else {
        die("rational pair must contain two strings or two ints");
    }
}

typedef struct {
    BigQ e[MAT_DIM][MAT_DIM];
} Mat6;

static void j_as_mat6(const JVal *v, Mat6 *mat) {
    if (!v || v->type != J_ARR || v->len != MAT_DIM) die("expected 6x6 matrix");
    for (int i = 0; i < MAT_DIM; ++i) {
        const JVal *row = v->items[i];
        if (!row || row->type != J_ARR || row->len != MAT_DIM) die("expected row of length 6");
        for (int j = 0; j < MAT_DIM; ++j) {
            j_as_bq(row->items[j], &mat->e[i][j]);
        }
    }
}

static void j_as_inertia(const JVal *v, int out[3]) {
    if (!v || v->type != J_ARR || v->len != 3) die("expected inertia triple");
    for (int i = 0; i < 3; ++i) {
        int64_t x = j_as_int(v->items[i]);
        if (x < 0 || x > MAT_DIM) die("inertia entry out of range");
        out[i] = (int)x;
    }
}

/* =========================================================================
 * Exact-Q Linear Algebra: Bareiss Det, Lagrange Congruence, Interval Box
 * ========================================================================= */

typedef struct {
    BigQ lo;
    BigQ hi;
} BigInterval;

static void iv_zero(BigInterval *iv) {
    bq_from_i64(&iv->lo, 0, 1);
    bq_from_i64(&iv->hi, 0, 1);
}

static void iv_add(BigInterval *out, const BigInterval *a, const BigInterval *b) {
    BigInterval res;
    bq_add(&res.lo, &a->lo, &b->lo);
    bq_add(&res.hi, &a->hi, &b->hi);
    *out = res;
}

static void iv_scale(BigInterval *out, const BigInterval *a, const BigQ *c) {
    BigInterval res;
    if (c->num.sign >= 0) {
        bq_mul(&res.lo, &a->lo, c);
        bq_mul(&res.hi, &a->hi, c);
    } else {
        bq_mul(&res.lo, &a->hi, c);
        bq_mul(&res.hi, &a->lo, c);
    }
    *out = res;
}

static void iv_mag(BigQ *out, const BigInterval *a) {
    BigQ neg_lo;
    bq_neg(&neg_lo, &a->lo);
    *out = (bq_cmp(&a->hi, &neg_lo) >= 0) ? a->hi : neg_lo;
}

static void check_symmetric6(const Mat6 *h) {
    for (int i = 0; i < MAT_DIM; ++i) {
        for (int j = i + 1; j < MAT_DIM; ++j) {
            if (!bq_eq(&h->e[i][j], &h->e[j][i])) die("matrix is not symmetric");
        }
    }
}

/* Exact determinant via Gaussian elimination over BigQ. */
static void det6_exact(const Mat6 *m, BigQ *det_out) {
    Mat6 a = *m;
    BigQ det;
    bq_from_i64(&det, 1, 1);
    for (int col = 0; col < MAT_DIM; ++col) {
        int piv = -1;
        for (int r = col; r < MAT_DIM; ++r) {
            if (!bq_is_zero(&a.e[r][col])) { piv = r; break; }
        }
        if (piv == -1) {
            bq_from_i64(det_out, 0, 1);
            return;
        }
        if (piv != col) {
            for (int c = 0; c < MAT_DIM; ++c) {
                BigQ tmp = a.e[col][c];
                a.e[col][c] = a.e[piv][c];
                a.e[piv][c] = tmp;
            }
            bq_neg(&det, &det);
        }
        bq_mul(&det, &det, &a.e[col][col]);
        for (int r = col + 1; r < MAT_DIM; ++r) {
            if (bq_is_zero(&a.e[r][col])) continue;
            BigQ factor;
            bq_div(&factor, &a.e[r][col], &a.e[col][col]);
            for (int c = col + 1; c < MAT_DIM; ++c) {
                BigQ prod;
                bq_mul(&prod, &factor, &a.e[col][c]);
                bq_sub(&a.e[r][c], &a.e[r][c], &prod);
            }
            bq_from_i64(&a.e[r][col], 0, 1);
        }
    }
    *det_out = det;
}

static void congruence6(const Mat6 *h, const Mat6 *p, Mat6 *out) {
    Mat6 hp;
    for (int i = 0; i < MAT_DIM; ++i) {
        for (int j = 0; j < MAT_DIM; ++j) {
            bq_from_i64(&hp.e[i][j], 0, 1);
            for (int k = 0; k < MAT_DIM; ++k) {
                if (bq_is_zero(&h->e[i][k]) || bq_is_zero(&p->e[k][j])) continue;
                BigQ prod;
                bq_mul(&prod, &h->e[i][k], &p->e[k][j]);
                bq_add(&hp.e[i][j], &hp.e[i][j], &prod);
            }
        }
    }
    for (int i = 0; i < MAT_DIM; ++i) {
        for (int j = 0; j < MAT_DIM; ++j) {
            bq_from_i64(&out->e[i][j], 0, 1);
            for (int k = 0; k < MAT_DIM; ++k) {
                if (bq_is_zero(&p->e[k][i]) || bq_is_zero(&hp.e[k][j])) continue;
                BigQ prod;
                bq_mul(&prod, &p->e[k][i], &hp.e[k][j]);
                bq_add(&out->e[i][j], &out->e[i][j], &prod);
            }
        }
    }
}

static void swap_rc6(Mat6 *a, Mat6 *p, int u, int v) {
    if (u == v) return;
    for (int j = 0; j < MAT_DIM; ++j) {
        BigQ t = a->e[u][j]; a->e[u][j] = a->e[v][j]; a->e[v][j] = t;
    }
    for (int i = 0; i < MAT_DIM; ++i) {
        BigQ t = a->e[i][u]; a->e[i][u] = a->e[i][v]; a->e[i][v] = t;
        BigQ tp = p->e[i][u]; p->e[i][u] = p->e[i][v]; p->e[i][v] = tp;
    }
}

typedef struct {
    BigQ diag[MAT_DIM];
    Mat6 p_mat;
    BigQ det_h;
    int inertia[3];
} CongResult;

static void congruent_diagonalize6(const Mat6 *h, CongResult *res) {
    check_symmetric6(h);
    Mat6 a = *h;
    for (int i = 0; i < MAT_DIM; ++i) {
        for (int j = 0; j < MAT_DIM; ++j) {
            bq_from_i64(&res->p_mat.e[i][j], (i == j) ? 1 : 0, 1);
        }
    }

    int k = 0;
    while (k < MAT_DIM) {
        int piv = -1;
        for (int idx = k; idx < MAT_DIM; ++idx) {
            if (!bq_is_zero(&a.e[idx][idx])) { piv = idx; break; }
        }
        if (piv != -1) {
            swap_rc6(&a, &res->p_mat, k, piv);
        } else {
            int found_r = -1, found_c = -1;
            for (int r = k; r < MAT_DIM && found_r == -1; ++r) {
                for (int c = r + 1; c < MAT_DIM; ++c) {
                    if (!bq_is_zero(&a.e[r][c])) { found_r = r; found_c = c; break; }
                }
            }
            if (found_r == -1) break;
            swap_rc6(&a, &res->p_mat, k, found_r);
            swap_rc6(&a, &res->p_mat, k + 1, found_c);
            for (int i = 0; i < MAT_DIM; ++i) {
                bq_add(&res->p_mat.e[i][k], &res->p_mat.e[i][k], &res->p_mat.e[i][k + 1]);
                bq_add(&a.e[i][k], &a.e[i][k], &a.e[i][k + 1]);
            }
            for (int j = 0; j < MAT_DIM; ++j) {
                bq_add(&a.e[k][j], &a.e[k][j], &a.e[k + 1][j]);
            }
        }
        if (bq_is_zero(&a.e[k][k])) die("unexpected zero pivot");
        for (int i = k + 1; i < MAT_DIM; ++i) {
            if (bq_is_zero(&a.e[i][k])) continue;
            BigQ alpha, neg_aik;
            bq_neg(&neg_aik, &a.e[i][k]);
            bq_div(&alpha, &neg_aik, &a.e[k][k]);
            for (int r = 0; r < MAT_DIM; ++r) {
                BigQ prod;
                bq_mul(&prod, &alpha, &res->p_mat.e[r][k]);
                bq_add(&res->p_mat.e[r][i], &res->p_mat.e[r][i], &prod);
            }
            for (int j = k; j < MAT_DIM; ++j) {
                BigQ prod;
                bq_mul(&prod, &alpha, &a.e[k][j]);
                bq_add(&a.e[i][j], &a.e[i][j], &prod);
            }
            for (int j = k; j < MAT_DIM; ++j) {
                BigQ prod;
                bq_mul(&prod, &alpha, &a.e[j][k]);
                bq_add(&a.e[j][i], &a.e[j][i], &prod);
            }
        }
        k++;
    }

    for (int i = 0; i < MAT_DIM; ++i) res->diag[i] = a.e[i][i];

    /* Independent post-check: P^T H P == diag(d) and |det(P)| == 1 */
    Mat6 chk;
    congruence6(h, &res->p_mat, &chk);
    for (int i = 0; i < MAT_DIM; ++i) {
        for (int j = 0; j < MAT_DIM; ++j) {
            if (i == j) {
                if (!bq_eq(&chk.e[i][j], &res->diag[i])) die("congruence diagonal mismatch");
            } else {
                if (!bq_is_zero(&chk.e[i][j])) die("congruence off-diagonal nonzero");
            }
        }
    }

    BigQ det_p;
    det6_exact(&res->p_mat, &det_p);
    if (!bq_is_pm_one(&det_p)) die("congruence matrix P not unimodular");

    BigQ det_diag;
    bq_from_i64(&det_diag, 1, 1);
    res->inertia[0] = res->inertia[1] = res->inertia[2] = 0;
    for (int i = 0; i < MAT_DIM; ++i) {
        bq_mul(&det_diag, &det_diag, &res->diag[i]);
        if (res->diag[i].num.sign > 0) res->inertia[0]++;
        else if (res->diag[i].num.sign < 0) res->inertia[2]++;
        else res->inertia[1]++;
    }
    det6_exact(h, &res->det_h);
    if (!bq_eq(&res->det_h, &det_diag)) die("det(H) != prod(diag)");
}

static int certify_morse_box6(const Mat6 *h_mid, const BigQ *rad, int inertia_out[3]) {
    if (rad->num.sign <= 0) die("box radius must be > 0");
    CongResult mid;
    congruent_diagonalize6(h_mid, &mid);

    BigInterval iv[MAT_DIM][MAT_DIM];
    for (int i = 0; i < MAT_DIM; ++i) {
        for (int j = 0; j < MAT_DIM; ++j) {
            bq_sub(&iv[i][j].lo, &h_mid->e[i][j], rad);
            bq_add(&iv[i][j].hi, &h_mid->e[i][j], rad);
        }
    }

    BigInterval b_iv[MAT_DIM][MAT_DIM];
    for (int i = 0; i < MAT_DIM; ++i) {
        for (int j = 0; j < MAT_DIM; ++j) {
            iv_zero(&b_iv[i][j]);
            for (int r = 0; r < MAT_DIM; ++r) {
                if (bq_is_zero(&mid.p_mat.e[r][i])) continue;
                for (int c = 0; c < MAT_DIM; ++c) {
                    if (bq_is_zero(&mid.p_mat.e[c][j])) continue;
                    BigQ coeff;
                    BigInterval term;
                    bq_mul(&coeff, &mid.p_mat.e[r][i], &mid.p_mat.e[c][j]);
                    iv_scale(&term, &iv[r][c], &coeff);
                    iv_add(&b_iv[i][j], &b_iv[i][j], &term);
                }
            }
        }
    }

    int n_pos = 0, n_neg = 0;
    for (int i = 0; i < MAT_DIM; ++i) {
        BigQ rsum;
        bq_from_i64(&rsum, 0, 1);
        for (int j = 0; j < MAT_DIM; ++j) {
            if (j == i) continue;
            BigQ m;
            iv_mag(&m, &b_iv[i][j]);
            bq_add(&rsum, &rsum, &m);
        }
        BigQ d_lo, d_hi;
        bq_sub(&d_lo, &b_iv[i][i].lo, &rsum);
        bq_add(&d_hi, &b_iv[i][i].hi, &rsum);
        if (d_hi.num.sign < 0) {
            n_neg++;
        } else if (d_lo.num.sign > 0) {
            n_pos++;
        } else {
            return 0; /* UNDECIDED */
        }
    }
    inertia_out[0] = n_pos;
    inertia_out[1] = 0;
    inertia_out[2] = n_neg;
    return 1; /* CERTIFIED */
}

/* =========================================================================
 * Exact-Q Al-Biruni & Stereographic Helpers
 * ========================================================================= */

static void stereo_normal(const BigQ *u, const BigQ *v, const BigQ *h, BigQ n[3]) {
    BigQ u2, v2, r, h2, denom, two, tmp;
    bq_from_i64(&two, 2, 1);
    bq_mul(&u2, u, u);
    bq_mul(&v2, v, v);
    bq_add(&r, &u2, &v2);
    bq_mul(&h2, h, h);
    bq_add(&denom, &h2, &r);
    if (denom.num.sign <= 0) die("non-positive stereographic denominator");

    bq_mul(&tmp, &two, h);
    bq_mul(&n[0], &tmp, u);
    bq_div(&n[0], &n[0], &denom);

    bq_mul(&n[1], &tmp, v);
    bq_div(&n[1], &n[1], &denom);

    bq_sub(&n[2], &h2, &r);
    bq_div(&n[2], &n[2], &denom);
}

static void poses_frame3(int chart, const BigQ u[3], BigQ rot[3][3], BigQ quat[4]) {
    BigQ r, one, two, denom, k, s, one_m_r, half;
    bq_from_i64(&one, 1, 1);
    bq_from_i64(&two, 2, 1);
    bq_from_i64(&half, 1, 2);
    bq_from_i64(&r, 0, 1);
    for (int i = 0; i < 3; ++i) {
        BigQ sq;
        bq_mul(&sq, &u[i], &u[i]);
        bq_add(&r, &r, &sq);
    }
    bq_add(&denom, &one, &r);
    bq_div(&k, &two, &denom);
    bq_sub(&one_m_r, &one, &r);
    bq_mul(&s, &one_m_r, &k);
    bq_mul(&s, &s, &half);
    if (chart == 1) bq_neg(&s, &s);

    BigQ x, y, z;
    bq_mul(&x, &k, &u[0]);
    bq_mul(&y, &k, &u[1]);
    bq_mul(&z, &k, &u[2]);
    quat[0] = s; quat[1] = x; quat[2] = y; quat[3] = z;

    BigQ xx, yy, zz, xy, xz, yz, sx, sy, sz, t1, t2;
    bq_mul(&xx, &x, &x); bq_mul(&yy, &y, &y); bq_mul(&zz, &z, &z);
    bq_mul(&xy, &x, &y); bq_mul(&xz, &x, &z); bq_mul(&yz, &y, &z);
    bq_mul(&sx, &s, &x); bq_mul(&sy, &s, &y); bq_mul(&sz, &s, &z);

    bq_add(&t1, &yy, &zz); bq_mul(&t2, &two, &t1); bq_sub(&rot[0][0], &one, &t2);
    bq_sub(&t1, &xy, &sz); bq_mul(&rot[0][1], &two, &t1);
    bq_add(&t1, &xz, &sy); bq_mul(&rot[0][2], &two, &t1);

    bq_add(&t1, &xy, &sz); bq_mul(&rot[1][0], &two, &t1);
    bq_add(&t1, &xx, &zz); bq_mul(&t2, &two, &t1); bq_sub(&rot[1][1], &one, &t2);
    bq_sub(&t1, &yz, &sx); bq_mul(&rot[1][2], &two, &t1);

    bq_sub(&t1, &xz, &sy); bq_mul(&rot[2][0], &two, &t1);
    bq_add(&t1, &yz, &sx); bq_mul(&rot[2][1], &two, &t1);
    bq_add(&t1, &xx, &yy); bq_mul(&t2, &two, &t1); bq_sub(&rot[2][2], &one, &t2);
}

static void emit_line(Sha256Ctx *sha, const char *line) {
    size_t n = strlen(line);
    fwrite(line, 1, n, stdout);
    fputc('\n', stdout);
    sha256_update(sha, (const uint8_t *)line, n);
    uint8_t nl = '\n';
    sha256_update(sha, &nl, 1);
}

static char sign_char(const BigQ *q) {
    if (q->num.sign > 0) return '+';
    if (q->num.sign < 0) return '-';
    return '0';
}

/* =========================================================================
 * Main Verification Driver
 * ========================================================================= */

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: biruni_morse_cert <certificate.json>\n");
        return 2;
    }
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) die("cannot open certificate file");
    if (fseek(fp, 0, SEEK_END) != 0) die("fseek failed");
    long fsize = ftell(fp);
    if (fsize <= 0) die("empty certificate file");
    if (fseek(fp, 0, SEEK_SET) != 0) die("fseek rewind failed");
    char *buf = (char *)malloc((size_t)fsize + 1);
    if (!buf) die("out of memory");
    if (fread(buf, 1, (size_t)fsize, fp) != (size_t)fsize) die("fread failed");
    fclose(fp);
    buf[fsize] = '\0';

    JParser parser = { buf, 0, (size_t)fsize, 0 };
    JVal *root = j_parse_val(&parser);
    j_skip_ws(&parser);
    if (parser.pos != parser.len) die("trailing garbage after JSON root");

    if (strcmp(j_as_str(j_get(root, "schema_version")), "biruni-morse-exact-cert-v1") != 0) {
        die("unexpected schema_version");
    }
    if (j_as_int(j_get(root, "matrix_dim")) != MAT_DIM) {
        die("matrix_dim must be 6");
    }

    Sha256Ctx sha;
    sha256_init(&sha);
    char line[512];
    emit_line(&sha, "SCHEMA biruni-morse-exact-cert-v1 DIM 6");

    /* 1. Pose cases */
    const JVal *poses = j_get(root, "pose_cases");
    if (poses->type != J_ARR || poses->len < 15) die("pose_cases must have >= 15 entries");
    for (size_t idx = 0; idx < poses->len; ++idx) {
        const JVal *item = poses->items[idx];
        const char *name = j_as_str(j_get(item, "name"));
        for (size_t prev = 0; prev < idx; ++prev) {
            if (strcmp(j_as_str(j_get(poses->items[prev], "name")), name) == 0) {
                die("duplicate pose name");
            }
        }
        Mat6 h_mat, q_cong;
        BigQ claimed_det;
        int claimed_in[3];
        j_as_mat6(j_get(item, "H"), &h_mat);
        j_as_mat6(j_get(item, "Q_cong"), &q_cong);
        j_as_inertia(j_get(item, "inertia"), claimed_in);
        int64_t claimed_morse = j_as_int(j_get(item, "morse_index"));
        j_as_bq(j_get(item, "det_H"), &claimed_det);
        if (claimed_in[0] + claimed_in[1] + claimed_in[2] != MAT_DIM || claimed_in[2] != claimed_morse) {
            die("inconsistent claimed pose inertia");
        }
        BigQ det_q;
        det6_exact(&q_cong, &det_q);
        if (!bq_is_pm_one(&det_q)) die("pose Q_cong not unimodular");

        CongResult r1, r2;
        congruent_diagonalize6(&h_mat, &r1);
        if (r1.inertia[0] != claimed_in[0] || r1.inertia[1] != claimed_in[1] || r1.inertia[2] != claimed_in[2]) {
            die("pose inertia mismatch");
        }
        if (!bq_eq(&r1.det_h, &claimed_det)) die("pose det_H mismatch");

        Mat6 h_cong;
        congruence6(&h_mat, &q_cong, &h_cong);
        congruent_diagonalize6(&h_cong, &r2);
        if (r2.inertia[0] != claimed_in[0] || r2.inertia[1] != claimed_in[1] || r2.inertia[2] != claimed_in[2]) {
            die("pose Sylvester congruence invariance failed");
        }
        if (!bq_eq(&r2.det_h, &claimed_det)) die("pose congruence determinant invariance failed");

        snprintf(line, sizeof(line),
                 "POSE %s INERTIA %d,%d,%d MORSE %d DET_SGN %c CONG_OK 1",
                 name, r1.inertia[0], r1.inertia[1], r1.inertia[2], r1.inertia[2], sign_char(&r1.det_h));
        emit_line(&sha, line);
    }

    /* 2. Box cases */
    const JVal *boxes = j_get(root, "box_cases");
    if (boxes->type != J_ARR || boxes->len < 5) die("box_cases must have >= 5 entries");
    for (size_t idx = 0; idx < boxes->len; ++idx) {
        const JVal *item = boxes->items[idx];
        const char *name = j_as_str(j_get(item, "name"));
        const char *claimed_status = j_as_str(j_get(item, "status"));
        Mat6 h_mid;
        BigQ rad;
        j_as_mat6(j_get(item, "H_mid"), &h_mid);
        j_as_bq(j_get(item, "rad"), &rad);
        int box_in[3];
        int cert = certify_morse_box6(&h_mid, &rad, box_in);
        if (strcmp(claimed_status, "CERTIFIED") == 0) {
            if (!cert) die("expected CERTIFIED box, got UNDECIDED");
            int claimed_in[3];
            j_as_inertia(j_get(item, "inertia"), claimed_in);
            int64_t claimed_morse = j_as_int(j_get(item, "morse_index"));
            if (box_in[0] != claimed_in[0] || box_in[1] != claimed_in[1] ||
                box_in[2] != claimed_in[2] || box_in[2] != claimed_morse) {
                die("box inertia mismatch");
            }
            snprintf(line, sizeof(line), "BOX %s STATUS CERTIFIED INERTIA %d,%d,%d MORSE %d",
                     name, box_in[0], box_in[1], box_in[2], box_in[2]);
        } else if (strcmp(claimed_status, "UNDECIDED") == 0) {
            if (cert) die("expected UNDECIDED box, got CERTIFIED");
            if (j_get(item, "inertia")->type != J_NULL || j_get(item, "morse_index")->type != J_NULL) {
                die("UNDECIDED box must have null inertia and morse_index");
            }
            snprintf(line, sizeof(line), "BOX %s STATUS UNDECIDED INERTIA NONE MORSE NONE", name);
        } else {
            die("invalid box status");
        }
        emit_line(&sha, line);
    }

    /* 3. Matched random symmetric-matrix null */
    const JVal *nulls = j_get(root, "null_cases");
    if (nulls->type != J_ARR || nulls->len < 60) die("null_cases must have >= 60 entries");
    int sum_pos = 0, sum_zero = 0, sum_neg = 0;
    for (size_t idx = 0; idx < nulls->len; ++idx) {
        const JVal *item = nulls->items[idx];
        (void)j_as_str(j_get(item, "name"));
        Mat6 h_mat, q_cong;
        int claimed_in[3];
        j_as_mat6(j_get(item, "H"), &h_mat);
        j_as_mat6(j_get(item, "Q_cong"), &q_cong);
        j_as_inertia(j_get(item, "inertia"), claimed_in);
        int64_t claimed_morse = j_as_int(j_get(item, "morse_index"));
        if (claimed_in[0] + claimed_in[1] + claimed_in[2] != MAT_DIM || claimed_in[2] != claimed_morse) {
            die("inconsistent null inertia");
        }
        BigQ det_q;
        det6_exact(&q_cong, &det_q);
        if (!bq_is_pm_one(&det_q)) die("null Q_cong not unimodular");

        CongResult r1, r2;
        congruent_diagonalize6(&h_mat, &r1);
        if (r1.inertia[0] != claimed_in[0] || r1.inertia[1] != claimed_in[1] || r1.inertia[2] != claimed_in[2]) {
            die("null inertia mismatch");
        }
        Mat6 h_cong;
        congruence6(&h_mat, &q_cong, &h_cong);
        congruent_diagonalize6(&h_cong, &r2);
        if (r2.inertia[0] != claimed_in[0] || r2.inertia[1] != claimed_in[1] ||
            r2.inertia[2] != claimed_in[2] || !bq_eq(&r2.det_h, &r1.det_h)) {
            die("null Sylvester invariance failed");
        }
        sum_pos += r1.inertia[0];
        sum_zero += r1.inertia[1];
        sum_neg += r1.inertia[2];
    }
    snprintf(line, sizeof(line), "NULL_SUMMARY COUNT %zu SUM_INERTIA %d,%d,%d SYLVESTER_OK %zu",
             nulls->len, sum_pos, sum_zero, sum_neg, nulls->len);
    emit_line(&sha, line);

    /* 4. Al-Biruni 1D shadow involution */
    const JVal *b1 = j_get(root, "biruni_1d");
    if (b1->type != J_ARR || b1->len < 100) die("biruni_1d must have >= 100 entries");
    int b1_fixed = 0, b1_short = 0, b1_long = 0;
    for (size_t idx = 0; idx < b1->len; ++idx) {
        const JVal *item = b1->items[idx];
        BigQ s, h, claimed_dual, h2, dual, prod, back;
        j_as_bq(j_get(item, "s"), &s);
        j_as_bq(j_get(item, "h"), &h);
        j_as_bq(j_get(item, "s_dual"), &claimed_dual);
        if (s.num.sign <= 0 || h.num.sign <= 0) die("biruni_1d s and h must be > 0");
        bq_mul(&h2, &h, &h);
        bq_div(&dual, &h2, &s);
        if (!bq_eq(&dual, &claimed_dual)) die("biruni_1d dual mismatch");
        bq_mul(&prod, &s, &dual);
        if (!bq_eq(&prod, &h2)) die("biruni_1d s*s' != h^2");
        bq_div(&back, &h2, &dual);
        if (!bq_eq(&back, &s)) die("biruni_1d double involution failed");
        int c = bq_cmp(&s, &h);
        if (c == 0) {
            if (!bq_eq(&dual, &h)) die("biruni_1d fixed point violated");
            b1_fixed++;
        } else if (c < 0) {
            if (bq_cmp(&dual, &h) <= 0) die("biruni_1d order reversal violated");
            b1_short++;
        } else {
            if (bq_cmp(&dual, &h) >= 0) die("biruni_1d order reversal violated");
            b1_long++;
        }
    }
    snprintf(line, sizeof(line), "BIRUNI_1D COUNT %zu FIXED %d SHORT %d LONG %d",
             b1->len, b1_fixed, b1_short, b1_long);
    emit_line(&sha, line);

    /* 5. Al-Biruni 2D stereographic pole flip */
    const JVal *b2 = j_get(root, "biruni_2d");
    if (b2->type != J_ARR || b2->len < 100) die("biruni_2d must have >= 100 entries");
    int n_north = 0, n_eq = 0, n_south = 0;
    for (size_t idx = 0; idx < b2->len; ++idx) {
        const JVal *item = b2->items[idx];
        BigQ u, v, h, u2, v2, r, h2, h4, u_inv, v_inv, r_inv, rr, u_back, v_back;
        j_as_bq(j_get(item, "u"), &u);
        j_as_bq(j_get(item, "v"), &v);
        j_as_bq(j_get(item, "h"), &h);
        const char *claimed_reg = j_as_str(j_get(item, "regime"));
        if (h.num.sign <= 0) die("biruni_2d h must be > 0");
        bq_mul(&u2, &u, &u); bq_mul(&v2, &v, &v); bq_add(&r, &u2, &v2);
        if (r.num.sign <= 0) die("biruni_2d origin pole rejected");
        bq_mul(&h2, &h, &h);
        bq_mul(&h4, &h2, &h2);
        bq_mul(&u_inv, &h2, &u); bq_div(&u_inv, &u_inv, &r);
        bq_mul(&v_inv, &h2, &v); bq_div(&v_inv, &v_inv, &r);
        BigQ ui2, vi2;
        bq_mul(&ui2, &u_inv, &u_inv); bq_mul(&vi2, &v_inv, &v_inv);
        bq_add(&r_inv, &ui2, &vi2);
        bq_mul(&rr, &r, &r_inv);
        if (!bq_eq(&rr, &h4)) die("biruni_2d R*R' != h^4");
        bq_mul(&u_back, &h2, &u_inv); bq_div(&u_back, &u_back, &r_inv);
        bq_mul(&v_back, &h2, &v_inv); bq_div(&v_back, &v_back, &r_inv);
        if (!bq_eq(&u_back, &u) || !bq_eq(&v_back, &v)) die("biruni_2d double involution failed");

        BigQ n1[3], n2[3], norm1, norm2, neg_nz;
        stereo_normal(&u, &v, &h, n1);
        stereo_normal(&u_inv, &v_inv, &h, n2);
        bq_from_i64(&norm1, 0, 1); bq_from_i64(&norm2, 0, 1);
        for (int c = 0; c < 3; ++c) {
            BigQ s1, s2;
            bq_mul(&s1, &n1[c], &n1[c]); bq_add(&norm1, &norm1, &s1);
            bq_mul(&s2, &n2[c], &n2[c]); bq_add(&norm2, &norm2, &s2);
        }
        if (!bq_is_one(&norm1) || !bq_is_one(&norm2)) die("unit sphere norm violated");
        bq_neg(&neg_nz, &n1[2]);
        if (!bq_eq(&n2[0], &n1[0]) || !bq_eq(&n2[1], &n1[1]) || !bq_eq(&n2[2], &neg_nz)) {
            die("pole-flip equivariance violated");
        }

        const char *reg;
        if (bq_eq(&r, &h2)) {
            if (!bq_is_zero(&n1[2]) || !bq_eq(&u_inv, &u) || !bq_eq(&v_inv, &v)) {
                die("equator invariant violated");
            }
            reg = "equator";
            n_eq++;
        } else {
            BigQ zprod;
            bq_mul(&zprod, &n1[2], &n2[2]);
            if (zprod.num.sign >= 0) die("hemisphere sign flip violated");
            if (n1[2].num.sign > 0) {
                reg = "north";
                n_north++;
            } else {
                reg = "south";
                n_south++;
            }
        }
        if (strcmp(reg, claimed_reg) != 0) die("biruni_2d regime mismatch");
    }
    /* Pole check at (0, 0): normal must be (0, 0, 1) and r == 0 guards inversion */
    {
        BigQ z0, one, np[3];
        bq_from_i64(&z0, 0, 1);
        bq_from_i64(&one, 1, 1);
        stereo_normal(&z0, &z0, &one, np);
        if (!bq_is_zero(&np[0]) || !bq_is_zero(&np[1]) || !bq_is_one(&np[2])) {
            die("north pole normal mismatch");
        }
    }
    snprintf(line, sizeof(line), "BIRUNI_2D COUNT %zu NORTH %d EQUATOR %d SOUTH %d POLE_GUARD 1",
             b2->len, n_north, n_eq, n_south);
    emit_line(&sha, line);

    /* 6. 3D SO(3) chart switch */
    const JVal *b3 = j_get(root, "biruni_3d");
    if (b3->type != J_ARR || b3->len < 40) die("biruni_3d must have >= 40 entries");
    for (size_t idx = 0; idx < b3->len; ++idx) {
        const JVal *u_arr = j_get(b3->items[idx], "u");
        if (u_arr->type != J_ARR || u_arr->len != 3) die("biruni_3d u must have len 3");
        BigQ u3[3], u3_inv[3], r;
        bq_from_i64(&r, 0, 1);
        for (int c = 0; c < 3; ++c) {
            j_as_bq(u_arr->items[c], &u3[c]);
            BigQ sq;
            bq_mul(&sq, &u3[c], &u3[c]);
            bq_add(&r, &r, &sq);
        }
        if (r.num.sign <= 0) die("biruni_3d zero vector rejected");
        for (int c = 0; c < 3; ++c) bq_div(&u3_inv[c], &u3[c], &r);

        BigQ rot0[3][3], rot1[3][3], q0[4], q1[4], qnorm;
        poses_frame3(0, u3, rot0, q0);
        poses_frame3(1, u3_inv, rot1, q1);
        bq_from_i64(&qnorm, 0, 1);
        for (int c = 0; c < 4; ++c) {
            BigQ sq;
            bq_mul(&sq, &q0[c], &q0[c]);
            bq_add(&qnorm, &qnorm, &sq);
            if (!bq_eq(&q0[c], &q1[c])) die("3D quaternion chart-switch mismatch");
        }
        if (!bq_is_one(&qnorm)) die("3D quaternion norm != 1");
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                if (!bq_eq(&rot0[i][j], &rot1[i][j])) die("3D SO(3) rotation mismatch");
            }
        }
    }
    snprintf(line, sizeof(line), "BIRUNI_3D COUNT %zu CHART_SWITCH_OK %zu", b3->len, b3->len);
    emit_line(&sha, line);

    /* 7. Optics two-mirror cavity symmetry-breaking check */
    const JVal *osb = j_get(root, "optics_symmetry_break");
    BigQ u_n, u_s, prod_us, one, two, three, four, six, t_opt, h_opt, tmp, r_n, x_n, z0;
    j_as_bq(j_get(osb, "u_north"), &u_n);
    j_as_bq(j_get(osb, "u_south"), &u_s);
    bq_mul(&prod_us, &u_n, &u_s);
    if (u_n.num.sign <= 0 || !bq_is_one(&prod_us)) die("optics u_north * u_south != 1");

    bq_from_i64(&z0, 0, 1);
    bq_from_i64(&one, 1, 1);
    bq_from_i64(&two, 2, 1);
    bq_from_i64(&three, 3, 1);
    bq_from_i64(&four, 4, 1);
    bq_from_i64(&six, 6, 1);
    {
        BigQ t0, eps;
        bq_from_i64(&t0, 125, 2197);
        bq_from_i64(&eps, 1, 1000000);
        bq_sub(&t_opt, &t0, &eps);
        bq_from_i64(&h_opt, 1314, 2197);
    }
    bq_mul(&r_n, &u_n, &u_n);
    bq_add(&tmp, &one, &r_n);
    bq_mul(&x_n, &two, &u_n);
    bq_div(&x_n, &x_n, &tmp);

    /* Compute exact incidence and focused[2] for both u_n and u_s */
    BigQ us_pair[2] = { u_n, u_s };
    BigQ inc_calc[2][2];
    BigQ res2_calc[2];
    for (int side = 0; side < 2; ++side) {
        BigQ u_cur = us_pair[side];
        BigQ n[3], pz, qz, dp0, dp2, dt0, dt2, i1, i2, p1, p2;
        stereo_normal(&u_cur, &z0, &one, n);
        bq_mul(&pz, &x_n, &x_n); bq_div(&pz, &pz, &four);
        bq_add(&qz, &three, &n[2]);
        bq_sub(&dp0, &x_n, &n[0]);
        bq_sub(&dp2, &pz, &qz);
        bq_mul(&p1, &n[0], &dp0); bq_neg(&p1, &p1);
        bq_mul(&p2, &n[2], &dp2); bq_neg(&p2, &p2);
        bq_add(&i1, &p1, &p2);

        BigQ zt;
        bq_add(&zt, &three, &h_opt);
        bq_sub(&dt0, &t_opt, &n[0]);
        bq_sub(&dt2, &zt, &qz);
        bq_mul(&p1, &n[0], &dt0); bq_neg(&p1, &p1);
        bq_mul(&p2, &n[2], &dt2); bq_neg(&p2, &p2);
        bq_add(&i2, &p1, &p2);
        inc_calc[side][0] = i1;
        inc_calc[side][1] = i2;

        /* res2 = t*(-1 + 6*r - r^2) + u*(4*h - 2 - (4*h + 2)*r) */
        BigQ r_c, r2_c, poly, four_h, a_p, a_m, a_c, term1, term2;
        bq_mul(&r_c, &u_cur, &u_cur);
        bq_mul(&r2_c, &r_c, &r_c);
        bq_mul(&poly, &six, &r_c);
        bq_sub(&poly, &poly, &one);
        bq_sub(&poly, &poly, &r2_c);
        bq_mul(&term1, &t_opt, &poly);

        bq_mul(&four_h, &four, &h_opt);
        bq_sub(&a_m, &four_h, &two);
        bq_add(&a_p, &four_h, &two);
        bq_mul(&a_c, &a_p, &r_c);
        bq_sub(&a_c, &a_m, &a_c);
        bq_mul(&term2, &u_cur, &a_c);
        bq_add(&res2_calc[side], &term1, &term2);
    }

    const JVal *cin = j_get(osb, "inc_north");
    const JVal *cis = j_get(osb, "inc_south");
    if (cin->type != J_ARR || cin->len != 2 || cis->type != J_ARR || cis->len != 2) {
        die("invalid optics incidence arrays");
    }
    BigQ cl_in[2], cl_is[2], cl_rn2, cl_rs2;
    j_as_bq(cin->items[0], &cl_in[0]); j_as_bq(cin->items[1], &cl_in[1]);
    j_as_bq(cis->items[0], &cl_is[0]); j_as_bq(cis->items[1], &cl_is[1]);
    j_as_bq(j_get(osb, "res_north_2"), &cl_rn2);
    j_as_bq(j_get(osb, "res_south_2"), &cl_rs2);

    if (!bq_eq(&inc_calc[0][0], &cl_in[0]) || !bq_eq(&inc_calc[0][1], &cl_in[1]) ||
        !bq_eq(&inc_calc[1][0], &cl_is[0]) || !bq_eq(&inc_calc[1][1], &cl_is[1]) ||
        !bq_eq(&res2_calc[0], &cl_rn2) || !bq_eq(&res2_calc[1], &cl_rs2)) {
        die("optics cavity values mismatch");
    }
    const JVal *cbf = j_get(osb, "cavity_breaks_flip");
    int breaks = (inc_calc[0][0].num.sign > 0 && inc_calc[0][1].num.sign > 0) &&
                 (inc_calc[1][0].num.sign <= 0 || inc_calc[1][1].num.sign <= 0) &&
                 !bq_eq(&res2_calc[0], &res2_calc[1]);
    if (cbf->type != J_BOOL || !cbf->bool_val || !breaks) {
        die("optics cavity symmetry-breaking check failed");
    }
    emit_line(&sha, "OPTICS_CAVITY_BREAK 1");

    char digest[65];
    sha256_final_hex(&sha, digest);
    printf("VERIFICATION_SHA256 %s\n", digest);

    j_free(root);
    free(buf);
    return 0;
}
