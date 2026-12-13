/*
 * Independent ISO C11 verifier and throughput benchmark for the
 * athermalized tolerance stackup certificate.
 *
 * Zero external dependencies beyond the C11 standard library and -lm.
 * Verifies canonical payload SHA-256, schema and integer-type integrity,
 * all five theorem families (worst-case box corners, optical-bench
 * athermalization, spindle RSS under-certification and Cauchy-Schwarz,
 * serial Minkowski additivity/cancellation, CNC fillet/slot clearance,
 * fixed-point scaling, and IEEE-754 binary64 sign flip), and emits
 * byte-identical summary output to python/verify_athermal_tolerance.py.
 */

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---------------- Overflow-checked int64 arithmetic ---------------- */

static bool add_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        return false;
    }
    *out = a + b;
    return true;
}

static bool sub_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        return false;
    }
    *out = a - b;
    return true;
}

static bool neg_i64(int64_t a, int64_t *out) {
    if (a == INT64_MIN) {
        return false;
    }
    *out = -a;
    return true;
}

static bool mul_i64(int64_t a, int64_t b, int64_t *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return true;
    }
    if (a == -1 && b == INT64_MIN) {
        return false;
    }
    if (b == -1 && a == INT64_MIN) {
        return false;
    }
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) return false;
        } else {
            if (b < INT64_MIN / a) return false;
        }
    } else {
        if (b > 0) {
            if (a < INT64_MIN / b) return false;
        } else {
            if (a < INT64_MAX / b) return false;
        }
    }
    *out = a * b;
    return true;
}

static bool abs_i64(int64_t a, int64_t *out) {
    if (a >= 0) {
        *out = a;
        return true;
    }
    return neg_i64(a, out);
}

/* ---------------- Self-contained FIPS 180-4 SHA-256 ---------------- */

typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} Sha256Ctx;

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t rotr32(uint32_t x, unsigned int n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_transform(Sha256Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (size_t i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)block[i * 4] << 24) |
               ((uint32_t)block[i * 4 + 1] << 16) |
               ((uint32_t)block[i * 4 + 2] << 8) |
               ((uint32_t)block[i * 4 + 3]);
    }
    for (size_t i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7u) ^ rotr32(w[i - 15], 18u) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17u) ^ rotr32(w[i - 2], 19u) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = ctx->state[0];
    uint32_t b = ctx->state[1];
    uint32_t c = ctx->state[2];
    uint32_t d = ctx->state[3];
    uint32_t e = ctx->state[4];
    uint32_t f = ctx->state[5];
    uint32_t g = ctx->state[6];
    uint32_t h = ctx->state[7];

    for (size_t i = 0; i < 64; ++i) {
        uint32_t s1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + s1 + ch + SHA256_K[i] + w[i];
        uint32_t s0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = s0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    ctx->state[0] += a;
    ctx->state[1] += b;
    ctx->state[2] += c;
    ctx->state[3] += d;
    ctx->state[4] += e;
    ctx->state[5] += f;
    ctx->state[6] += g;
    ctx->state[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    ctx->datalen = 0;
    ctx->bitlen = 0;
    ctx->state[0] = 0x6a09e667u;
    ctx->state[1] = 0xbb67ae85u;
    ctx->state[2] = 0x3c6ef372u;
    ctx->state[3] = 0xa54ff53au;
    ctx->state[4] = 0x510e527fu;
    ctx->state[5] = 0x9b05688cu;
    ctx->state[6] = 0x1f83d9abu;
    ctx->state[7] = 0x5be0cd19u;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->data[ctx->datalen++] = data[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512u;
            ctx->datalen = 0;
        }
    }
}

static void sha256_final_hex(Sha256Ctx *ctx, char hex_out[65]) {
    size_t i = ctx->datalen;
    ctx->bitlen += (uint64_t)ctx->datalen * 8u;
    ctx->data[i++] = 0x80u;
    if (i > 56) {
        while (i < 64) ctx->data[i++] = 0u;
        sha256_transform(ctx, ctx->data);
        i = 0;
    }
    while (i < 56) ctx->data[i++] = 0u;
    for (size_t j = 0; j < 8; ++j) {
        ctx->data[56 + j] = (uint8_t)((ctx->bitlen >> ((7u - j) * 8u)) & 0xffu);
    }
    sha256_transform(ctx, ctx->data);

    static const char HEX[] = "0123456789abcdef";
    for (size_t w = 0; w < 8; ++w) {
        uint32_t v = ctx->state[w];
        for (size_t b = 0; b < 4; ++b) {
            uint8_t byte = (uint8_t)((v >> ((3u - b) * 8u)) & 0xffu);
            hex_out[w * 8 + b * 2] = HEX[byte >> 4];
            hex_out[w * 8 + b * 2 + 1] = HEX[byte & 0x0fu];
        }
    }
    hex_out[64] = '\0';
}

/* ---------------- Strict Minimal JSON DOM & Canonical Serializer ---------------- */

typedef enum {
    JSON_INT,
    JSON_STRING,
    JSON_ARRAY,
    JSON_OBJECT
} JsonType;

typedef struct JsonVal JsonVal;

typedef struct {
    char *key;
    JsonVal *val;
} JsonEntry;

struct JsonVal {
    JsonType type;
    int64_t int_val;
    char *str_val;
    JsonVal **items;
    size_t item_count;
    JsonEntry *entries;
    size_t entry_count;
};

static void json_free(JsonVal *v) {
    if (!v) return;
    if (v->type == JSON_STRING) {
        free(v->str_val);
    } else if (v->type == JSON_ARRAY) {
        for (size_t i = 0; i < v->item_count; ++i) {
            json_free(v->items[i]);
        }
        free(v->items);
    } else if (v->type == JSON_OBJECT) {
        for (size_t i = 0; i < v->entry_count; ++i) {
            free(v->entries[i].key);
            json_free(v->entries[i].val);
        }
        free(v->entries);
    }
    free(v);
}

typedef struct {
    const char *src;
    size_t len;
    size_t pos;
    int depth;
} JsonParser;

static void skip_ws(JsonParser *p) {
    while (p->pos < p->len) {
        char c = p->src[p->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
            p->pos++;
        } else {
            break;
        }
    }
}

static char *parse_string_raw(JsonParser *p) {
    if (p->pos >= p->len || p->src[p->pos] != '"') return NULL;
    p->pos++;
    size_t cap = 32;
    size_t out_len = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) return NULL;

    while (p->pos < p->len) {
        unsigned char ch = (unsigned char)p->src[p->pos++];
        if (ch == '"') {
            buf[out_len] = '\0';
            return buf;
        }
        if (ch < 0x20u || ch >= 0x80u) {
            free(buf);
            return NULL;
        }
        if (ch == '\\') {
            if (p->pos >= p->len) {
                free(buf);
                return NULL;
            }
            char esc = p->src[p->pos++];
            switch (esc) {
                case '"': ch = '"'; break;
                case '\\': ch = '\\'; break;
                case '/': ch = '/'; break;
                case 'n': ch = '\n'; break;
                case 'r': ch = '\r'; break;
                case 't': ch = '\t'; break;
                default:
                    free(buf);
                    return NULL;
            }
        }
        if (out_len + 2 > cap) {
            cap *= 2;
            char *nbuf = (char *)realloc(buf, cap);
            if (!nbuf) {
                free(buf);
                return NULL;
            }
            buf = nbuf;
        }
        buf[out_len++] = (char)ch;
    }
    free(buf);
    return NULL;
}

static JsonVal *parse_value(JsonParser *p);

static JsonVal *parse_int(JsonParser *p) {
    size_t start = p->pos;
    bool neg = false;
    if (p->pos < p->len && p->src[p->pos] == '-') {
        neg = true;
        p->pos++;
    }
    if (p->pos >= p->len || !isdigit((unsigned char)p->src[p->pos])) {
        return NULL;
    }
    if (p->src[p->pos] == '0' && p->pos + 1 < p->len && isdigit((unsigned char)p->src[p->pos + 1])) {
        return NULL;
    }
    uint64_t acc = 0;
    uint64_t limit = neg ? ((uint64_t)INT64_MAX + 1u) : (uint64_t)INT64_MAX;
    while (p->pos < p->len && isdigit((unsigned char)p->src[p->pos])) {
        uint64_t digit = (uint64_t)(p->src[p->pos] - '0');
        if (acc > (limit - digit) / 10u) {
            return NULL;
        }
        acc = acc * 10u + digit;
        p->pos++;
    }
    /* Reject floats / exponents strictly */
    if (p->pos < p->len) {
        char next = p->src[p->pos];
        if (next == '.' || next == 'e' || next == 'E') {
            return NULL;
        }
    }
    if (p->pos == start) return NULL;

    JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
    if (!v) return NULL;
    v->type = JSON_INT;
    if (neg) {
        if (acc == (uint64_t)INT64_MAX + 1u) {
            v->int_val = INT64_MIN;
        } else {
            v->int_val = -(int64_t)acc;
        }
    } else {
        v->int_val = (int64_t)acc;
    }
    return v;
}

static JsonVal *parse_array(JsonParser *p) {
    p->pos++; /* skip '[' */
    skip_ws(p);
    JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
    if (!v) return NULL;
    v->type = JSON_ARRAY;
    if (p->pos < p->len && p->src[p->pos] == ']') {
        p->pos++;
        return v;
    }
    size_t cap = 8;
    v->items = (JsonVal **)malloc(cap * sizeof(JsonVal *));
    if (!v->items) {
        json_free(v);
        return NULL;
    }
    for (;;) {
        skip_ws(p);
        JsonVal *elem = parse_value(p);
        if (!elem) {
            json_free(v);
            return NULL;
        }
        if (v->item_count == cap) {
            cap *= 2;
            JsonVal **nitems = (JsonVal **)realloc(v->items, cap * sizeof(JsonVal *));
            if (!nitems) {
                json_free(elem);
                json_free(v);
                return NULL;
            }
            v->items = nitems;
        }
        v->items[v->item_count++] = elem;
        skip_ws(p);
        if (p->pos < p->len && p->src[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->pos < p->len && p->src[p->pos] == ']') {
            p->pos++;
            return v;
        }
        json_free(v);
        return NULL;
    }
}

static JsonVal *parse_object(JsonParser *p) {
    p->pos++; /* skip '{' */
    skip_ws(p);
    JsonVal *v = (JsonVal *)calloc(1, sizeof(JsonVal));
    if (!v) return NULL;
    v->type = JSON_OBJECT;
    if (p->pos < p->len && p->src[p->pos] == '}') {
        p->pos++;
        return v;
    }
    size_t cap = 8;
    v->entries = (JsonEntry *)malloc(cap * sizeof(JsonEntry));
    if (!v->entries) {
        json_free(v);
        return NULL;
    }
    for (;;) {
        skip_ws(p);
        char *key = parse_string_raw(p);
        if (!key) {
            json_free(v);
            return NULL;
        }
        /* Reject duplicate keys */
        for (size_t i = 0; i < v->entry_count; ++i) {
            if (strcmp(v->entries[i].key, key) == 0) {
                free(key);
                json_free(v);
                return NULL;
            }
        }
        skip_ws(p);
        if (p->pos >= p->len || p->src[p->pos] != ':') {
            free(key);
            json_free(v);
            return NULL;
        }
        p->pos++;
        skip_ws(p);
        JsonVal *val = parse_value(p);
        if (!val) {
            free(key);
            json_free(v);
            return NULL;
        }
        if (v->entry_count == cap) {
            cap *= 2;
            JsonEntry *nent = (JsonEntry *)realloc(v->entries, cap * sizeof(JsonEntry));
            if (!nent) {
                free(key);
                json_free(val);
                json_free(v);
                return NULL;
            }
            v->entries = nent;
        }
        v->entries[v->entry_count].key = key;
        v->entries[v->entry_count].val = val;
        v->entry_count++;

        skip_ws(p);
        if (p->pos < p->len && p->src[p->pos] == ',') {
            p->pos++;
            continue;
        }
        if (p->pos < p->len && p->src[p->pos] == '}') {
            p->pos++;
            return v;
        }
        json_free(v);
        return NULL;
    }
}

static JsonVal *parse_value(JsonParser *p) {
    if (p->depth > 32) return NULL;
    skip_ws(p);
    if (p->pos >= p->len) return NULL;
    char c = p->src[p->pos];
    p->depth++;
    JsonVal *res = NULL;
    if (c == '{') {
        res = parse_object(p);
    } else if (c == '[') {
        res = parse_array(p);
    } else if (c == '"') {
        char *s = parse_string_raw(p);
        if (s) {
            res = (JsonVal *)calloc(1, sizeof(JsonVal));
            if (!res) {
                free(s);
            } else {
                res->type = JSON_STRING;
                res->str_val = s;
            }
        }
    } else if (c == '-' || isdigit((unsigned char)c)) {
        res = parse_int(p);
    }
    p->depth--;
    return res;
}

static int cmp_entry_ptr(const void *a, const void *b) {
    const JsonEntry *ea = *(const JsonEntry *const *)a;
    const JsonEntry *eb = *(const JsonEntry *const *)b;
    return strcmp(ea->key, eb->key);
}

static void sha256_update_str(Sha256Ctx *ctx, const char *s) {
    sha256_update(ctx, (const uint8_t *)s, strlen(s));
}

static void sha256_update_json_string(Sha256Ctx *ctx, const char *s) {
    uint8_t q = '"';
    sha256_update(ctx, &q, 1);
    for (const char *p = s; *p != '\0'; ++p) {
        if (*p == '"' || *p == '\\') {
            uint8_t bs = '\\';
            sha256_update(ctx, &bs, 1);
        }
        sha256_update(ctx, (const uint8_t *)p, 1);
    }
    sha256_update(ctx, &q, 1);
}

static bool sha256_update_canonical_json(Sha256Ctx *ctx, const JsonVal *v) {
    if (v->type == JSON_INT) {
        char buf[32];
        int n = snprintf(buf, sizeof(buf), "%" PRId64, v->int_val);
        if (n <= 0 || (size_t)n >= sizeof(buf)) return false;
        sha256_update(ctx, (const uint8_t *)buf, (size_t)n);
        return true;
    }
    if (v->type == JSON_STRING) {
        sha256_update_json_string(ctx, v->str_val);
        return true;
    }
    if (v->type == JSON_ARRAY) {
        sha256_update_str(ctx, "[");
        for (size_t i = 0; i < v->item_count; ++i) {
            if (i > 0) sha256_update_str(ctx, ",");
            if (!sha256_update_canonical_json(ctx, v->items[i])) return false;
        }
        sha256_update_str(ctx, "]");
        return true;
    }
    if (v->type == JSON_OBJECT) {
        sha256_update_str(ctx, "{");
        if (v->entry_count > 0) {
            const JsonEntry **sorted = (const JsonEntry **)malloc(v->entry_count * sizeof(const JsonEntry *));
            if (!sorted) return false;
            for (size_t i = 0; i < v->entry_count; ++i) {
                sorted[i] = &v->entries[i];
            }
            qsort(sorted, v->entry_count, sizeof(const JsonEntry *), cmp_entry_ptr);
            for (size_t i = 0; i < v->entry_count; ++i) {
                if (i > 0) sha256_update_str(ctx, ",");
                sha256_update_json_string(ctx, sorted[i]->key);
                sha256_update_str(ctx, ":");
                if (!sha256_update_canonical_json(ctx, sorted[i]->val)) {
                    free(sorted);
                    return false;
                }
            }
            free(sorted);
        }
        sha256_update_str(ctx, "}");
        return true;
    }
    return false;
}

/* ---------------- JSON Access Helpers ---------------- */

static const JsonVal *obj_get(const JsonVal *obj, const char *key) {
    if (!obj || obj->type != JSON_OBJECT) return NULL;
    for (size_t i = 0; i < obj->entry_count; ++i) {
        if (strcmp(obj->entries[i].key, key) == 0) {
            return obj->entries[i].val;
        }
    }
    return NULL;
}

static bool obj_has_exact_keys(const JsonVal *obj, const char *const *keys, size_t nkeys) {
    if (!obj || obj->type != JSON_OBJECT || obj->entry_count != nkeys) return false;
    for (size_t i = 0; i < nkeys; ++i) {
        if (!obj_get(obj, keys[i])) return false;
    }
    return true;
}

static bool obj_get_i64(const JsonVal *obj, const char *key, int64_t *out) {
    const JsonVal *v = obj_get(obj, key);
    if (!v || v->type != JSON_INT) return false;
    *out = v->int_val;
    return true;
}

static bool obj_get_str(const JsonVal *obj, const char *key, const char **out) {
    const JsonVal *v = obj_get(obj, key);
    if (!v || v->type != JSON_STRING) return false;
    *out = v->str_val;
    return true;
}

/* ---------------- Domain Structures & Exact Operators ---------------- */

#define MAX_COMPONENTS 16

typedef struct {
    int64_t sign;
    int64_t len;
    int64_t alpha;
    int64_t half_tol;
} Component;

typedef struct {
    Component c[MAX_COMPONENTS];
    size_t n;
} Assembly;

static bool parse_assembly(const JsonVal *arr, Assembly *out) {
    if (!arr || arr->type != JSON_ARRAY || arr->item_count == 0 || arr->item_count > MAX_COMPONENTS) {
        return false;
    }
    static const char *const COMP_KEYS[] = {"sign", "len", "alpha", "half_tol"};
    out->n = arr->item_count;
    for (size_t i = 0; i < arr->item_count; ++i) {
        const JsonVal *it = arr->items[i];
        if (!obj_has_exact_keys(it, COMP_KEYS, 4)) return false;
        Component *c = &out->c[i];
        if (!obj_get_i64(it, "sign", &c->sign)) return false;
        if (!obj_get_i64(it, "len", &c->len)) return false;
        if (!obj_get_i64(it, "alpha", &c->alpha)) return false;
        if (!obj_get_i64(it, "half_tol", &c->half_tol)) return false;
        if (c->sign != 1 && c->sign != -1) return false;
        if (c->len <= 0 || c->alpha < 0 || c->half_tol < 0) return false;
    }
    return true;
}

static bool parse_i64_array(const JsonVal *arr, int64_t *out, size_t max_n, size_t *n_out) {
    if (!arr || arr->type != JSON_ARRAY || arr->item_count > max_n) return false;
    for (size_t i = 0; i < arr->item_count; ++i) {
        if (arr->items[i]->type != JSON_INT) return false;
        out[i] = arr->items[i]->int_val;
    }
    *n_out = arr->item_count;
    return true;
}

static bool compute_sth(const Assembly *a, int64_t *out) {
    int64_t acc = 0;
    for (size_t i = 0; i < a->n; ++i) {
        int64_t t1 = 0, t2 = 0;
        if (!mul_i64(a->c[i].sign, a->c[i].len, &t1)) return false;
        if (!mul_i64(t1, a->c[i].alpha, &t2)) return false;
        if (!add_i64(acc, t2, &acc)) return false;
    }
    *out = acc;
    return true;
}

static bool compute_pos_neg_thermal(const Assembly *a, int64_t *pos_out, int64_t *neg_out) {
    int64_t pos = 0, neg = 0;
    for (size_t i = 0; i < a->n; ++i) {
        int64_t la = 0;
        if (!mul_i64(a->c[i].len, a->c[i].alpha, &la)) return false;
        if (a->c[i].sign == 1) {
            if (!add_i64(pos, la, &pos)) return false;
        } else {
            if (!add_i64(neg, la, &neg)) return false;
        }
    }
    *pos_out = pos;
    *neg_out = neg;
    return true;
}

static bool compute_tol_half_width(const Assembly *a, int64_t *out) {
    int64_t acc = 0;
    for (size_t i = 0; i < a->n; ++i) {
        if (!add_i64(acc, a->c[i].half_tol, &acc)) return false;
    }
    *out = acc;
    return true;
}

static bool compute_worst_case_bounds(
    int64_t c0, const Assembly *a, int64_t dT_min, int64_t dT_max,
    int64_t *min_out, int64_t *max_out
) {
    int64_t s_th = 0, tol_w = 0, th_min = 0, th_max = 0, t = 0;
    if (!compute_sth(a, &s_th) || !compute_tol_half_width(a, &tol_w)) return false;
    if (!mul_i64(s_th, s_th >= 0 ? dT_min : dT_max, &th_min)) return false;
    if (!mul_i64(s_th, s_th >= 0 ? dT_max : dT_min, &th_max)) return false;
    if (!add_i64(c0, th_min, &t) || !sub_i64(t, tol_w, min_out)) return false;
    if (!add_i64(c0, th_max, &t) || !add_i64(t, tol_w, max_out)) return false;
    return true;
}

static bool within_tol(const Assembly *a, const int64_t *deltas, size_t nd) {
    if (nd != a->n) return false;
    for (size_t i = 0; i < a->n; ++i) {
        int64_t neg_t = 0;
        if (!neg_i64(a->c[i].half_tol, &neg_t)) return false;
        if (deltas[i] < neg_t || deltas[i] > a->c[i].half_tol) return false;
    }
    return true;
}

static bool compute_clearance(
    int64_t c0, const Assembly *a, int64_t dT, const int64_t *deltas, int64_t *out
) {
    int64_t s_th = 0, th = 0, dev = 0, tmp = 0;
    if (!compute_sth(a, &s_th) || !mul_i64(s_th, dT, &th)) return false;
    for (size_t i = 0; i < a->n; ++i) {
        int64_t term = 0;
        if (!mul_i64(a->c[i].sign, deltas[i], &term)) return false;
        if (!add_i64(dev, term, &dev)) return false;
    }
    if (!add_i64(c0, th, &tmp) || !add_i64(tmp, dev, out)) return false;
    return true;
}

static bool verify_exhaustive_corners(
    int64_t c0, const Assembly *a, int64_t dT_min, int64_t dT_max,
    int64_t exp_min, int64_t exp_max
) {
    if (dT_min > dT_max || a->n == 0 || a->n > 12) return false;
    uint32_t masks = 1u << a->n;
    int64_t dTs[2] = {dT_min, dT_max};
    bool init = false;
    int64_t min_seen = 0, max_seen = 0;
    int64_t deltas[MAX_COMPONENTS];

    for (size_t ti = 0; ti < 2; ++ti) {
        for (uint32_t m = 0; m < masks; ++m) {
            for (size_t i = 0; i < a->n; ++i) {
                int64_t t = a->c[i].half_tol;
                if ((m >> i) & 1u) {
                    deltas[i] = t;
                } else {
                    if (!neg_i64(t, &deltas[i])) return false;
                }
            }
            int64_t val = 0;
            if (!compute_clearance(c0, a, dTs[ti], deltas, &val)) return false;
            if (!init) {
                min_seen = val;
                max_seen = val;
                init = true;
            } else {
                if (val < min_seen) min_seen = val;
                if (val > max_seen) max_seen = val;
            }
        }
    }
    return init && min_seen == exp_min && max_seen == exp_max;
}

static bool scale_assembly(int64_t k, const Assembly *in, Assembly *out) {
    out->n = in->n;
    for (size_t i = 0; i < in->n; ++i) {
        out->c[i].sign = in->c[i].sign;
        out->c[i].alpha = in->c[i].alpha;
        if (!mul_i64(k, in->c[i].len, &out->c[i].len)) return false;
        if (!mul_i64(k, in->c[i].half_tol, &out->c[i].half_tol)) return false;
    }
    return true;
}

static bool concat_assemblies(const Assembly *a, const Assembly *b, Assembly *out) {
    if (a->n + b->n > MAX_COMPONENTS) return false;
    out->n = a->n + b->n;
    for (size_t i = 0; i < a->n; ++i) out->c[i] = a->c[i];
    for (size_t i = 0; i < b->n; ++i) out->c[a->n + i] = b->c[i];
    return true;
}

static bool compute_eff_radius(
    int64_t r_tool, int64_t e_runout, int64_t e_defl, int64_t r_tool_alpha, int64_t dT, int64_t *out
) {
    int64_t t1 = 0, t2 = 0, th = 0;
    if (!add_i64(r_tool, e_runout, &t1)) return false;
    if (!add_i64(t1, e_defl, &t2)) return false;
    if (!mul_i64(r_tool_alpha, dT, &th)) return false;
    return add_i64(t2, th, out);
}

/* ---------------- Full Certificate Verification ---------------- */

static int verify_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open %s\n", path);
        return 1;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        fprintf(stderr, "ERROR: fseek failed\n");
        return 1;
    }
    long fsize = ftell(fp);
    if (fsize <= 0 || fsize > 4 * 1024 * 1024) {
        fclose(fp);
        fprintf(stderr, "ERROR: invalid file size\n");
        return 1;
    }
    rewind(fp);
    char *raw = (char *)malloc((size_t)fsize + 1);
    if (!raw) {
        fclose(fp);
        return 1;
    }
    if (fread(raw, 1, (size_t)fsize, fp) != (size_t)fsize) {
        free(raw);
        fclose(fp);
        fprintf(stderr, "ERROR: fread failed\n");
        return 1;
    }
    fclose(fp);
    raw[fsize] = '\0';

    JsonParser parser = {raw, (size_t)fsize, 0, 0};
    JsonVal *root = parse_value(&parser);
    skip_ws(&parser);
    if (!root || parser.pos != parser.len) {
        json_free(root);
        free(raw);
        fprintf(stderr, "ERROR: JSON parse failed\n");
        return 1;
    }
    free(raw);

    int rc = 1;
    static const char *const ROOT_KEYS[] = {"payload", "payload_sha256"};
    static const char *const PAYLOAD_KEYS[] = {"schema_version", "unit_convention", "scenarios"};
    static const char *const UNIT_KEYS[] = {"length", "cte", "sensitivity", "tolerance_and_clearance", "temperature"};
    static const char *const SCEN_KEYS[] = {
        "optical_bench_athermal", "spindle_rss_failure", "serial_minkowski", "cnc_fillet", "fixed_point_scaling"
    };

    if (!obj_has_exact_keys(root, ROOT_KEYS, 2)) {
        fprintf(stderr, "ERROR: root keys mismatch\n");
        goto cleanup;
    }
    const JsonVal *payload = obj_get(root, "payload");
    const char *digest_str = NULL;
    if (!obj_get_str(root, "payload_sha256", &digest_str) || strlen(digest_str) != 64) {
        fprintf(stderr, "ERROR: invalid payload_sha256\n");
        goto cleanup;
    }

    Sha256Ctx sha;
    sha256_init(&sha);
    if (!sha256_update_canonical_json(&sha, payload)) {
        fprintf(stderr, "ERROR: canonical JSON serialization failed\n");
        goto cleanup;
    }
    char computed_hex[65];
    sha256_final_hex(&sha, computed_hex);
    if (strcmp(computed_hex, digest_str) != 0) {
        fprintf(stderr, "ERROR: payload_sha256 mismatch\n");
        goto cleanup;
    }

    if (!obj_has_exact_keys(payload, PAYLOAD_KEYS, 3)) {
        fprintf(stderr, "ERROR: payload keys mismatch\n");
        goto cleanup;
    }
    const char *schema_ver = NULL;
    if (!obj_get_str(payload, "schema_version", &schema_ver) || strcmp(schema_ver, "1.0.0") != 0) {
        fprintf(stderr, "ERROR: schema_version mismatch\n");
        goto cleanup;
    }
    const JsonVal *units = obj_get(payload, "unit_convention");
    const char *u_len = NULL, *u_cte = NULL, *u_sens = NULL, *u_tol = NULL, *u_temp = NULL;
    if (!obj_has_exact_keys(units, UNIT_KEYS, 5) ||
        !obj_get_str(units, "length", &u_len) || strcmp(u_len, "cm") != 0 ||
        !obj_get_str(units, "cte", &u_cte) || strcmp(u_cte, "0.1_ppm_per_K") != 0 ||
        !obj_get_str(units, "sensitivity", &u_sens) || strcmp(u_sens, "nm_per_K") != 0 ||
        !obj_get_str(units, "tolerance_and_clearance", &u_tol) || strcmp(u_tol, "nm") != 0 ||
        !obj_get_str(units, "temperature", &u_temp) || strcmp(u_temp, "K") != 0) {
        fprintf(stderr, "ERROR: unit_convention mismatch\n");
        goto cleanup;
    }

    const JsonVal *scenarios = obj_get(payload, "scenarios");
    if (!obj_has_exact_keys(scenarios, SCEN_KEYS, 5)) {
        fprintf(stderr, "ERROR: scenarios keys mismatch\n");
        goto cleanup;
    }

    /* ---- 1. Optical bench athermalization ---- */
    static const char *const OPT_KEYS[] = {"c0", "components", "dT_min", "dT_max", "expected"};
    static const char *const OPT_EXP_KEYS[] = {
        "S_th", "pos_thermal_sum", "neg_thermal_sum", "tol_half_width",
        "worst_case_min", "worst_case_max", "box_width",
        "min_corner_dT", "min_corner_deltas", "max_corner_dT", "max_corner_deltas"
    };
    const JsonVal *opt = obj_get(scenarios, "optical_bench_athermal");
    if (!obj_has_exact_keys(opt, OPT_KEYS, 5)) {
        fprintf(stderr, "ERROR: optical_bench_athermal keys mismatch\n");
        goto cleanup;
    }
    int64_t opt_c0 = 0, opt_dT_min = 0, opt_dT_max = 0;
    Assembly opt_a;
    if (!obj_get_i64(opt, "c0", &opt_c0) ||
        !obj_get_i64(opt, "dT_min", &opt_dT_min) ||
        !obj_get_i64(opt, "dT_max", &opt_dT_max) ||
        opt_dT_min >= opt_dT_max ||
        !parse_assembly(obj_get(opt, "components"), &opt_a)) {
        fprintf(stderr, "ERROR: optical_bench_athermal invalid fields\n");
        goto cleanup;
    }
    const JsonVal *opt_exp = obj_get(opt, "expected");
    if (!obj_has_exact_keys(opt_exp, OPT_EXP_KEYS, 11)) {
        fprintf(stderr, "ERROR: optical expected keys mismatch\n");
        goto cleanup;
    }
    int64_t opt_sth = 0, opt_pos = 0, opt_neg = 0, opt_tol = 0, opt_min = 0, opt_max = 0, opt_width = 0;
    int64_t abs_opt_sth = 0, dt_span = 0, th_span = 0, two_tol = 0, width_formula = 0;
    if (!compute_sth(&opt_a, &opt_sth) ||
        !compute_pos_neg_thermal(&opt_a, &opt_pos, &opt_neg) ||
        !compute_tol_half_width(&opt_a, &opt_tol) ||
        !compute_worst_case_bounds(opt_c0, &opt_a, opt_dT_min, opt_dT_max, &opt_min, &opt_max) ||
        !sub_i64(opt_max, opt_min, &opt_width) ||
        !abs_i64(opt_sth, &abs_opt_sth) ||
        !sub_i64(opt_dT_max, opt_dT_min, &dt_span) ||
        !mul_i64(abs_opt_sth, dt_span, &th_span) ||
        !mul_i64(2, opt_tol, &two_tol) ||
        !add_i64(th_span, two_tol, &width_formula)) {
        fprintf(stderr, "ERROR: optical arithmetic overflow\n");
        goto cleanup;
    }
    int64_t e_sth = 0, e_pos = 0, e_neg = 0, e_tol = 0, e_min = 0, e_max = 0, e_bw = 0;
    int64_t e_min_dT = 0, e_max_dT = 0;
    int64_t min_d[MAX_COMPONENTS], max_d[MAX_COMPONENTS];
    size_t n_min_d = 0, n_max_d = 0;
    if (!obj_get_i64(opt_exp, "S_th", &e_sth) || e_sth != opt_sth || opt_sth != 0 ||
        !obj_get_i64(opt_exp, "pos_thermal_sum", &e_pos) || e_pos != opt_pos ||
        !obj_get_i64(opt_exp, "neg_thermal_sum", &e_neg) || e_neg != opt_neg ||
        opt_pos != opt_neg || opt_pos <= 0 ||
        !obj_get_i64(opt_exp, "tol_half_width", &e_tol) || e_tol != opt_tol ||
        !obj_get_i64(opt_exp, "worst_case_min", &e_min) || e_min != opt_min || opt_min <= 0 ||
        !obj_get_i64(opt_exp, "worst_case_max", &e_max) || e_max != opt_max ||
        !obj_get_i64(opt_exp, "box_width", &e_bw) || e_bw != opt_width || opt_width != width_formula ||
        !obj_get_i64(opt_exp, "min_corner_dT", &e_min_dT) ||
        !obj_get_i64(opt_exp, "max_corner_dT", &e_max_dT) ||
        e_min_dT < opt_dT_min || e_min_dT > opt_dT_max ||
        e_max_dT < opt_dT_min || e_max_dT > opt_dT_max ||
        !parse_i64_array(obj_get(opt_exp, "min_corner_deltas"), min_d, MAX_COMPONENTS, &n_min_d) ||
        !parse_i64_array(obj_get(opt_exp, "max_corner_deltas"), max_d, MAX_COMPONENTS, &n_max_d) ||
        !within_tol(&opt_a, min_d, n_min_d) || !within_tol(&opt_a, max_d, n_max_d)) {
        fprintf(stderr, "ERROR: optical verification failed\n");
        goto cleanup;
    }
    int64_t opt_c_min_w = 0, opt_c_max_w = 0;
    if (!compute_clearance(opt_c0, &opt_a, e_min_dT, min_d, &opt_c_min_w) || opt_c_min_w != opt_min ||
        !compute_clearance(opt_c0, &opt_a, e_max_dT, max_d, &opt_c_max_w) || opt_c_max_w != opt_max) {
        fprintf(stderr, "ERROR: optical corner witness mismatch\n");
        goto cleanup;
    }
    int64_t probes[5] = {-500, opt_dT_min, 0, opt_dT_max, 500};
    for (size_t pi = 0; pi < 5; ++pi) {
        int64_t pval = 0;
        if (!compute_clearance(opt_c0, &opt_a, probes[pi], min_d, &pval) || pval != opt_min) {
            fprintf(stderr, "ERROR: optical temperature invariance failed\n");
            goto cleanup;
        }
    }
    if (!verify_exhaustive_corners(opt_c0, &opt_a, opt_dT_min, opt_dT_max, opt_min, opt_max)) {
        fprintf(stderr, "ERROR: optical exhaustive corners failed\n");
        goto cleanup;
    }

    /* ---- 2. Spindle RSS under-certification & Cauchy-Schwarz ---- */
    static const char *const SP_KEYS[] = {
        "c0", "components", "dT_min", "dT_max", "dT_eval", "witness_deltas", "expected"
    };
    static const char *const SP_EXP_KEYS[] = {
        "S_th", "thermal_shift_eval", "tol_half_width", "tol_l2_sq", "thermal_l2_sq",
        "rss_margin_sq", "c0_sq", "hybrid_nominal_clearance", "hybrid_nominal_sq",
        "worst_case_loss", "worst_case_min_at_eval", "worst_case_min_box", "worst_case_max_box",
        "cauchy_schwarz_lhs", "cauchy_schwarz_rhs"
    };
    const JsonVal *sp = obj_get(scenarios, "spindle_rss_failure");
    if (!obj_has_exact_keys(sp, SP_KEYS, 7)) {
        fprintf(stderr, "ERROR: spindle keys mismatch\n");
        goto cleanup;
    }
    int64_t sp_c0 = 0, sp_dT_min = 0, sp_dT_max = 0, sp_dT_eval = 0;
    Assembly sp_a;
    int64_t sp_wit[MAX_COMPONENTS];
    size_t n_sp_wit = 0;
    if (!obj_get_i64(sp, "c0", &sp_c0) || sp_c0 <= 0 ||
        !obj_get_i64(sp, "dT_min", &sp_dT_min) ||
        !obj_get_i64(sp, "dT_max", &sp_dT_max) ||
        !obj_get_i64(sp, "dT_eval", &sp_dT_eval) ||
        sp_dT_eval < sp_dT_min || sp_dT_eval > sp_dT_max ||
        !parse_assembly(obj_get(sp, "components"), &sp_a) ||
        !parse_i64_array(obj_get(sp, "witness_deltas"), sp_wit, MAX_COMPONENTS, &n_sp_wit) ||
        !within_tol(&sp_a, sp_wit, n_sp_wit)) {
        fprintf(stderr, "ERROR: spindle invalid inputs\n");
        goto cleanup;
    }
    const JsonVal *sp_exp = obj_get(sp, "expected");
    if (!obj_has_exact_keys(sp_exp, SP_EXP_KEYS, 15)) {
        fprintf(stderr, "ERROR: spindle expected keys mismatch\n");
        goto cleanup;
    }
    int64_t sp_sth = 0, sp_shift = 0, sp_tol_w = 0, sp_tol_l2 = 0, sp_th_l2 = 0, sp_rss_sq = 0;
    int64_t sp_c0_sq = 0, sp_hybrid_nom = 0, sp_hybrid_sq = 0, sp_wc_loss = 0;
    int64_t sp_wit_val = 0, sp_min_box = 0, sp_max_box = 0, sp_cs_lhs = 0, sp_cs_rhs = 0;
    int64_t sp_shift_sum = 0;
    if (!compute_sth(&sp_a, &sp_sth) ||
        !mul_i64(sp_sth, sp_dT_eval, &sp_shift) ||
        !compute_tol_half_width(&sp_a, &sp_tol_w) ||
        !mul_i64(sp_c0, sp_c0, &sp_c0_sq) ||
        !add_i64(sp_c0, sp_shift, &sp_hybrid_nom) ||
        !mul_i64(sp_hybrid_nom, sp_hybrid_nom, &sp_hybrid_sq) ||
        !sub_i64(sp_tol_w, sp_shift, &sp_wc_loss) ||
        !compute_clearance(sp_c0, &sp_a, sp_dT_eval, sp_wit, &sp_wit_val) ||
        !compute_worst_case_bounds(sp_c0, &sp_a, sp_dT_min, sp_dT_max, &sp_min_box, &sp_max_box)) {
        fprintf(stderr, "ERROR: spindle arithmetic overflow\n");
        goto cleanup;
    }
    for (size_t i = 0; i < sp_a.n; ++i) {
        int64_t t_sq = 0, u1 = 0, u2 = 0, u3 = 0, u_sq = 0;
        if (!mul_i64(sp_a.c[i].half_tol, sp_a.c[i].half_tol, &t_sq) ||
            !add_i64(sp_tol_l2, t_sq, &sp_tol_l2) ||
            !mul_i64(sp_a.c[i].sign, sp_a.c[i].len, &u1) ||
            !mul_i64(u1, sp_a.c[i].alpha, &u2) ||
            !mul_i64(u2, sp_dT_eval, &u3) ||
            !add_i64(sp_shift_sum, u3, &sp_shift_sum) ||
            !mul_i64(u3, u3, &u_sq) ||
            !add_i64(sp_th_l2, u_sq, &sp_th_l2)) {
            fprintf(stderr, "ERROR: spindle norm overflow\n");
            goto cleanup;
        }
    }
    if (!add_i64(sp_tol_l2, sp_th_l2, &sp_rss_sq) ||
        !mul_i64(sp_tol_w, sp_tol_w, &sp_cs_lhs) ||
        !mul_i64((int64_t)sp_a.n, sp_tol_l2, &sp_cs_rhs)) {
        fprintf(stderr, "ERROR: spindle CS overflow\n");
        goto cleanup;
    }
    int64_t v_chk = 0;
    if (!obj_get_i64(sp_exp, "S_th", &v_chk) || v_chk != sp_sth ||
        !obj_get_i64(sp_exp, "thermal_shift_eval", &v_chk) || v_chk != sp_shift ||
        !obj_get_i64(sp_exp, "tol_half_width", &v_chk) || v_chk != sp_tol_w ||
        !obj_get_i64(sp_exp, "tol_l2_sq", &v_chk) || v_chk != sp_tol_l2 ||
        !obj_get_i64(sp_exp, "thermal_l2_sq", &v_chk) || v_chk != sp_th_l2 ||
        !obj_get_i64(sp_exp, "rss_margin_sq", &v_chk) || v_chk != sp_rss_sq ||
        !obj_get_i64(sp_exp, "c0_sq", &v_chk) || v_chk != sp_c0_sq ||
        !obj_get_i64(sp_exp, "hybrid_nominal_clearance", &v_chk) || v_chk != sp_hybrid_nom ||
        !obj_get_i64(sp_exp, "hybrid_nominal_sq", &v_chk) || v_chk != sp_hybrid_sq ||
        !obj_get_i64(sp_exp, "worst_case_loss", &v_chk) || v_chk != sp_wc_loss ||
        !obj_get_i64(sp_exp, "worst_case_min_at_eval", &v_chk) || v_chk != sp_wit_val ||
        !obj_get_i64(sp_exp, "worst_case_min_box", &v_chk) || v_chk != sp_min_box ||
        !obj_get_i64(sp_exp, "worst_case_max_box", &v_chk) || v_chk != sp_max_box ||
        !obj_get_i64(sp_exp, "cauchy_schwarz_lhs", &v_chk) || v_chk != sp_cs_lhs ||
        !obj_get_i64(sp_exp, "cauchy_schwarz_rhs", &v_chk) || v_chk != sp_cs_rhs) {
        fprintf(stderr, "ERROR: spindle expected value mismatch\n");
        goto cleanup;
    }
    int64_t expected_diff = 0;
    if (!sub_i64(sp_c0, sp_wc_loss, &expected_diff) ||
        !(sp_tol_l2 < sp_cs_lhs && sp_cs_lhs <= sp_cs_rhs) ||
        sp_shift_sum != sp_shift ||
        !(sp_rss_sq < sp_c0_sq) ||
        !(sp_hybrid_nom > 0 && sp_tol_l2 < sp_hybrid_sq) ||
        !(sp_c0 < sp_wc_loss) ||
        sp_wit_val != expected_diff || sp_wit_val >= 0 ||
        !verify_exhaustive_corners(sp_c0, &sp_a, sp_dT_min, sp_dT_max, sp_min_box, sp_max_box)) {
        fprintf(stderr, "ERROR: spindle RSS failure predicates failed\n");
        goto cleanup;
    }

    /* Uniform Cauchy-Schwarz sharpness for n = 1..8 */
    for (int64_t n = 1; n <= 8; ++n) {
        int64_t t_val = 750;
        int64_t u_l1 = n * t_val;
        int64_t u_l2_sq = n * t_val * t_val;
        if (u_l1 * u_l1 != n * u_l2_sq || (n >= 2 && !(u_l2_sq < u_l1 * u_l1))) {
            fprintf(stderr, "ERROR: uniform Cauchy-Schwarz failed\n");
            goto cleanup;
        }
    }

    /* ---- 3. Serial Minkowski additivity & cancellation ---- */
    static const char *const SER_KEYS[] = {"dT_min", "dT_max", "bracket", "rib", "strut", "expected"};
    static const char *const SUB_KEYS[] = {"c0", "components"};
    static const char *const SER_EXP_KEYS[] = {
        "same_sign_coupled_min", "same_sign_decoupled_min",
        "same_sign_coupled_max", "same_sign_decoupled_max",
        "opposing_coupled_min", "opposing_decoupled_min",
        "opposing_coupled_max", "opposing_decoupled_max",
        "opposing_tightening_gain"
    };
    const JsonVal *ser = obj_get(scenarios, "serial_minkowski");
    if (!obj_has_exact_keys(ser, SER_KEYS, 6)) {
        fprintf(stderr, "ERROR: serial_minkowski keys mismatch\n");
        goto cleanup;
    }
    int64_t ser_dT_min = 0, ser_dT_max = 0;
    if (!obj_get_i64(ser, "dT_min", &ser_dT_min) ||
        !obj_get_i64(ser, "dT_max", &ser_dT_max) ||
        ser_dT_min >= ser_dT_max) {
        fprintf(stderr, "ERROR: serial temperature range invalid\n");
        goto cleanup;
    }
    const JsonVal *br_obj = obj_get(ser, "bracket");
    const JsonVal *rib_obj = obj_get(ser, "rib");
    const JsonVal *st_obj = obj_get(ser, "strut");
    int64_t br_c0 = 0, rib_c0 = 0, st_c0 = 0;
    Assembly br_a, rib_a, st_a, same_a, opp_a;
    if (!obj_has_exact_keys(br_obj, SUB_KEYS, 2) ||
        !obj_has_exact_keys(rib_obj, SUB_KEYS, 2) ||
        !obj_has_exact_keys(st_obj, SUB_KEYS, 2) ||
        !obj_get_i64(br_obj, "c0", &br_c0) || !parse_assembly(obj_get(br_obj, "components"), &br_a) ||
        !obj_get_i64(rib_obj, "c0", &rib_c0) || !parse_assembly(obj_get(rib_obj, "components"), &rib_a) ||
        !obj_get_i64(st_obj, "c0", &st_c0) || !parse_assembly(obj_get(st_obj, "components"), &st_a) ||
        !concat_assemblies(&br_a, &rib_a, &same_a) ||
        !concat_assemblies(&br_a, &st_a, &opp_a)) {
        fprintf(stderr, "ERROR: serial sub-assemblies invalid\n");
        goto cleanup;
    }
    int64_t br_sth = 0, rib_sth = 0, st_sth = 0, prod_same = 0, prod_opp = 0;
    if (!compute_sth(&br_a, &br_sth) || !compute_sth(&rib_a, &rib_sth) || !compute_sth(&st_a, &st_sth) ||
        !mul_i64(br_sth, rib_sth, &prod_same) || !mul_i64(br_sth, st_sth, &prod_opp) ||
        prod_same < 0 || prod_opp >= 0) {
        fprintf(stderr, "ERROR: serial sign preconditions failed\n");
        goto cleanup;
    }
    int64_t br_min = 0, br_max = 0, rib_min = 0, rib_max = 0, st_min = 0, st_max = 0;
    int64_t same_c0 = 0, opp_c0 = 0;
    int64_t same_c_min = 0, same_c_max = 0, same_d_min = 0, same_d_max = 0;
    int64_t opp_c_min = 0, opp_c_max = 0, opp_d_min = 0, opp_d_max = 0, opp_gain = 0;
    if (!add_i64(br_c0, rib_c0, &same_c0) || !add_i64(br_c0, st_c0, &opp_c0) ||
        !compute_worst_case_bounds(br_c0, &br_a, ser_dT_min, ser_dT_max, &br_min, &br_max) ||
        !compute_worst_case_bounds(rib_c0, &rib_a, ser_dT_min, ser_dT_max, &rib_min, &rib_max) ||
        !compute_worst_case_bounds(st_c0, &st_a, ser_dT_min, ser_dT_max, &st_min, &st_max) ||
        !compute_worst_case_bounds(same_c0, &same_a, ser_dT_min, ser_dT_max, &same_c_min, &same_c_max) ||
        !compute_worst_case_bounds(opp_c0, &opp_a, ser_dT_min, ser_dT_max, &opp_c_min, &opp_c_max) ||
        !add_i64(br_min, rib_min, &same_d_min) || !add_i64(br_max, rib_max, &same_d_max) ||
        !add_i64(br_min, st_min, &opp_d_min) || !add_i64(br_max, st_max, &opp_d_max) ||
        !sub_i64(opp_c_min, opp_d_min, &opp_gain)) {
        fprintf(stderr, "ERROR: serial bounds overflow\n");
        goto cleanup;
    }
    const JsonVal *ser_exp = obj_get(ser, "expected");
    if (!obj_has_exact_keys(ser_exp, SER_EXP_KEYS, 9) ||
        same_c_min != same_d_min || same_c_max != same_d_max ||
        !(opp_d_min < 0 && 0 < opp_c_min) || !(opp_c_max < opp_d_max) ||
        !obj_get_i64(ser_exp, "same_sign_coupled_min", &v_chk) || v_chk != same_c_min ||
        !obj_get_i64(ser_exp, "same_sign_decoupled_min", &v_chk) || v_chk != same_d_min ||
        !obj_get_i64(ser_exp, "same_sign_coupled_max", &v_chk) || v_chk != same_c_max ||
        !obj_get_i64(ser_exp, "same_sign_decoupled_max", &v_chk) || v_chk != same_d_max ||
        !obj_get_i64(ser_exp, "opposing_coupled_min", &v_chk) || v_chk != opp_c_min ||
        !obj_get_i64(ser_exp, "opposing_decoupled_min", &v_chk) || v_chk != opp_d_min ||
        !obj_get_i64(ser_exp, "opposing_coupled_max", &v_chk) || v_chk != opp_c_max ||
        !obj_get_i64(ser_exp, "opposing_decoupled_max", &v_chk) || v_chk != opp_d_max ||
        !obj_get_i64(ser_exp, "opposing_tightening_gain", &v_chk) || v_chk != opp_gain ||
        !verify_exhaustive_corners(same_c0, &same_a, ser_dT_min, ser_dT_max, same_c_min, same_c_max) ||
        !verify_exhaustive_corners(opp_c0, &opp_a, ser_dT_min, ser_dT_max, opp_c_min, opp_c_max)) {
        fprintf(stderr, "ERROR: serial Minkowski verification failed\n");
        goto cleanup;
    }

    /* ---- 4. CNC corner-fillet & slot clearance ---- */
    static const char *const CNC_KEYS[] = {"pass_case", "overcut_case"};
    static const char *const CNC_PASS_KEYS[] = {
        "r_tool", "e_runout", "e_defl", "r_tool_alpha", "dT_min", "dT_max",
        "r_fillet", "slot_width", "expected_eff_radius_max", "expected_fillet_margin", "expected_slot_margin"
    };
    static const char *const CNC_OVER_KEYS[] = {
        "r_tool", "e_runout", "e_defl", "r_tool_alpha", "dT_min", "dT_max",
        "r_fillet", "expected_eff_radius_max", "expected_overcut_depth"
    };
    const JsonVal *cnc = obj_get(scenarios, "cnc_fillet");
    if (!obj_has_exact_keys(cnc, CNC_KEYS, 2)) {
        fprintf(stderr, "ERROR: cnc_fillet keys mismatch\n");
        goto cleanup;
    }
    const JsonVal *pc = obj_get(cnc, "pass_case");
    const JsonVal *oc = obj_get(cnc, "overcut_case");
    int64_t p_rt = 0, p_ro = 0, p_df = 0, p_al = 0, p_tmin = 0, p_tmax = 0, p_rf = 0, p_sw = 0;
    int64_t p_eff_min = 0, p_eff_max = 0, p_two_eff = 0, p_f_margin = 0, p_s_margin = 0;
    if (!obj_has_exact_keys(pc, CNC_PASS_KEYS, 11) ||
        !obj_get_i64(pc, "r_tool", &p_rt) || !obj_get_i64(pc, "e_runout", &p_ro) ||
        !obj_get_i64(pc, "e_defl", &p_df) || !obj_get_i64(pc, "r_tool_alpha", &p_al) ||
        !obj_get_i64(pc, "dT_min", &p_tmin) || !obj_get_i64(pc, "dT_max", &p_tmax) ||
        !obj_get_i64(pc, "r_fillet", &p_rf) || !obj_get_i64(pc, "slot_width", &p_sw) ||
        p_rt <= 0 || p_ro < 0 || p_df < 0 || p_al < 0 || p_tmin > p_tmax ||
        !compute_eff_radius(p_rt, p_ro, p_df, p_al, p_tmin, &p_eff_min) ||
        !compute_eff_radius(p_rt, p_ro, p_df, p_al, p_tmax, &p_eff_max) ||
        !(p_eff_min <= p_eff_max && p_eff_max <= p_rf) ||
        !mul_i64(2, p_eff_max, &p_two_eff) || p_two_eff > p_sw ||
        !sub_i64(p_rf, p_eff_max, &p_f_margin) ||
        !sub_i64(p_sw, p_two_eff, &p_s_margin) ||
        !obj_get_i64(pc, "expected_eff_radius_max", &v_chk) || v_chk != p_eff_max ||
        !obj_get_i64(pc, "expected_fillet_margin", &v_chk) || v_chk != p_f_margin ||
        !obj_get_i64(pc, "expected_slot_margin", &v_chk) || v_chk != p_s_margin) {
        fprintf(stderr, "ERROR: cnc pass_case verification failed\n");
        goto cleanup;
    }

    int64_t o_rt = 0, o_ro = 0, o_df = 0, o_al = 0, o_tmin = 0, o_tmax = 0, o_rf = 0;
    int64_t o_eff_max = 0, o_depth = 0;
    if (!obj_has_exact_keys(oc, CNC_OVER_KEYS, 9) ||
        !obj_get_i64(oc, "r_tool", &o_rt) || !obj_get_i64(oc, "e_runout", &o_ro) ||
        !obj_get_i64(oc, "e_defl", &o_df) || !obj_get_i64(oc, "r_tool_alpha", &o_al) ||
        !obj_get_i64(oc, "dT_min", &o_tmin) || !obj_get_i64(oc, "dT_max", &o_tmax) ||
        !obj_get_i64(oc, "r_fillet", &o_rf) ||
        o_rt <= 0 || o_ro < 0 || o_df < 0 || o_al < 0 || o_tmin > o_tmax ||
        !compute_eff_radius(o_rt, o_ro, o_df, o_al, o_tmax, &o_eff_max) ||
        !(o_eff_max > o_rf) ||
        !sub_i64(o_eff_max, o_rf, &o_depth) ||
        !obj_get_i64(oc, "expected_eff_radius_max", &v_chk) || v_chk != o_eff_max ||
        !obj_get_i64(oc, "expected_overcut_depth", &v_chk) || v_chk != o_depth) {
        fprintf(stderr, "ERROR: cnc overcut_case verification failed\n");
        goto cleanup;
    }

    /* ---- 5. Fixed-point scaling & IEEE-754 binary64 sign flip ---- */
    static const char *const FPS_KEYS[] = {"scale_factors", "binary64_boundary"};
    static const char *const B64_KEYS[] = {
        "denom_exp", "fl_01_num", "fl_02_num", "fl_01_plus_02_num", "fl_03_num",
        "exact_num_over_10_pow2_55", "float_num_over_pow2_55"
    };
    const JsonVal *fps = obj_get(scenarios, "fixed_point_scaling");
    if (!obj_has_exact_keys(fps, FPS_KEYS, 2)) {
        fprintf(stderr, "ERROR: fixed_point_scaling keys mismatch\n");
        goto cleanup;
    }
    int64_t scales[16];
    size_t n_scales = 0;
    if (!parse_i64_array(obj_get(fps, "scale_factors"), scales, 16, &n_scales) || n_scales == 0) {
        fprintf(stderr, "ERROR: invalid scale_factors\n");
        goto cleanup;
    }
    for (size_t si = 0; si < n_scales; ++si) {
        int64_t k = scales[si];
        if (k <= 0) {
            fprintf(stderr, "ERROR: scale factor must be positive\n");
            goto cleanup;
        }
        Assembly opt_k, sp_k;
        int64_t k_opt_c0 = 0, k_opt_sth = 0, k_opt_min = 0, k_opt_max = 0, exp_k = 0;
        int64_t k_sp_c0 = 0, k_sp_sth = 0, k_sp_min = 0, k_sp_max = 0, k_sp_wit_val = 0;
        int64_t k_sp_wit[MAX_COMPONENTS];
        if (!scale_assembly(k, &opt_a, &opt_k) || !mul_i64(k, opt_c0, &k_opt_c0) ||
            !compute_sth(&opt_k, &k_opt_sth) || k_opt_sth != 0 ||
            !compute_worst_case_bounds(k_opt_c0, &opt_k, opt_dT_min, opt_dT_max, &k_opt_min, &k_opt_max) ||
            !mul_i64(k, opt_min, &exp_k) || k_opt_min != exp_k ||
            !mul_i64(k, opt_max, &exp_k) || k_opt_max != exp_k) {
            fprintf(stderr, "ERROR: optical scale invariance failed\n");
            goto cleanup;
        }
        for (size_t i = 0; i < sp_a.n; ++i) {
            if (!mul_i64(k, sp_wit[i], &k_sp_wit[i])) {
                fprintf(stderr, "ERROR: spindle witness scale overflow\n");
                goto cleanup;
            }
        }
        if (!scale_assembly(k, &sp_a, &sp_k) || !mul_i64(k, sp_c0, &k_sp_c0) ||
            !compute_sth(&sp_k, &k_sp_sth) || !mul_i64(k, sp_sth, &exp_k) || k_sp_sth != exp_k ||
            !compute_worst_case_bounds(k_sp_c0, &sp_k, sp_dT_min, sp_dT_max, &k_sp_min, &k_sp_max) ||
            !mul_i64(k, sp_min_box, &exp_k) || k_sp_min != exp_k ||
            !mul_i64(k, sp_max_box, &exp_k) || k_sp_max != exp_k ||
            !compute_clearance(k_sp_c0, &sp_k, sp_dT_eval, k_sp_wit, &k_sp_wit_val) ||
            !mul_i64(k, sp_wit_val, &exp_k) || k_sp_wit_val != exp_k) {
            fprintf(stderr, "ERROR: spindle scale invariance failed\n");
            goto cleanup;
        }
    }

    const JsonVal *b64 = obj_get(fps, "binary64_boundary");
    int64_t denom_exp = 0, fl01 = 0, fl02 = 0, fl01_02 = 0, fl03 = 0, exact_num = 0, float_num = 0;
    if (!obj_has_exact_keys(b64, B64_KEYS, 7) ||
        !obj_get_i64(b64, "denom_exp", &denom_exp) || denom_exp != 55 ||
        !obj_get_i64(b64, "fl_01_num", &fl01) ||
        !obj_get_i64(b64, "fl_02_num", &fl02) ||
        !obj_get_i64(b64, "fl_01_plus_02_num", &fl01_02) ||
        !obj_get_i64(b64, "fl_03_num", &fl03) ||
        !obj_get_i64(b64, "exact_num_over_10_pow2_55", &exact_num) ||
        !obj_get_i64(b64, "float_num_over_pow2_55", &float_num)) {
        fprintf(stderr, "ERROR: binary64_boundary invalid\n");
        goto cleanup;
    }

    int64_t pow2_55 = INT64_C(1) << 55;
    int64_t cross_exact = (1 + 2 - 3) * pow2_55 - 10;
    int64_t sum_carry = 0, diff_b64 = 0;
    if (!add_i64(fl01, fl02, &sum_carry) || !add_i64(sum_carry, 1, &sum_carry) ||
        sum_carry != fl01_02 ||
        !sub_i64(fl01_02, fl03, &diff_b64) || !sub_i64(diff_b64, 1, &diff_b64) ||
        cross_exact != exact_num || exact_num != -10 ||
        diff_b64 != float_num || float_num != 1) {
        fprintf(stderr, "ERROR: binary64 integer identities failed\n");
        goto cleanup;
    }

    /* Live IEEE-754 binary64 evaluation preventing constant folding */
    volatile double vd01 = 0.1;
    volatile double vd02 = 0.2;
    volatile double vd03 = 0.3;
    volatile double veps = ldexp(1.0, -55);
    volatile double vsum = vd01 + vd02;
    volatile double vres = (vsum - vd03) - veps;
    if ((int64_t)ldexp(vd01, 55) != fl01 ||
        (int64_t)ldexp(vd02, 55) != fl02 ||
        (int64_t)ldexp(vsum, 55) != fl01_02 ||
        (int64_t)ldexp(vd03, 55) != fl03 ||
        (int64_t)ldexp(vres, 55) != float_num ||
        !(vres > 0.0)) {
        fprintf(stderr, "ERROR: live IEEE-754 binary64 sign flip mismatch\n");
        goto cleanup;
    }

    printf("schema_version=%s\n", schema_ver);
    printf("payload_sha256=%s\n", computed_hex);
    printf("optical_S_th_nm_per_K=%" PRId64 "\n", opt_sth);
    printf("optical_worst_case_min_nm=%" PRId64 "\n", opt_min);
    printf("optical_worst_case_max_nm=%" PRId64 "\n", opt_max);
    printf("optical_box_width_nm=%" PRId64 "\n", opt_width);
    printf("spindle_S_th_nm_per_K=%" PRId64 "\n", sp_sth);
    printf("spindle_rss_margin_sq=%" PRId64 "\n", sp_rss_sq);
    printf("spindle_c0_sq=%" PRId64 "\n", sp_c0_sq);
    printf("spindle_hybrid_nominal_nm=%" PRId64 "\n", sp_hybrid_nom);
    printf("spindle_tol_l2_sq=%" PRId64 "\n", sp_tol_l2);
    printf("spindle_witness_clearance_nm=%" PRId64 "\n", sp_wit_val);
    printf("spindle_cauchy_schwarz_lhs=%" PRId64 "\n", sp_cs_lhs);
    printf("spindle_cauchy_schwarz_rhs=%" PRId64 "\n", sp_cs_rhs);
    printf("serial_same_sign_min_nm=%" PRId64 "\n", same_c_min);
    printf("serial_same_sign_max_nm=%" PRId64 "\n", same_c_max);
    printf("serial_opposing_decoupled_min_nm=%" PRId64 "\n", opp_d_min);
    printf("serial_opposing_coupled_min_nm=%" PRId64 "\n", opp_c_min);
    printf("serial_opposing_tightening_gain_nm=%" PRId64 "\n", opp_gain);
    printf("cnc_pass_eff_radius_nm=%" PRId64 "\n", p_eff_max);
    printf("cnc_pass_fillet_margin_nm=%" PRId64 "\n", p_f_margin);
    printf("cnc_pass_slot_margin_nm=%" PRId64 "\n", p_s_margin);
    printf("cnc_overcut_eff_radius_nm=%" PRId64 "\n", o_eff_max);
    printf("cnc_overcut_depth_nm=%" PRId64 "\n", o_depth);
    printf("scaling_factors_verified=%zu\n", n_scales);
    printf("binary64_exact_num=%" PRId64 "\n", exact_num);
    printf("binary64_float_num=%" PRId64 "\n", float_num);
    printf("status=VERIFIED\n");
    rc = 0;

cleanup:
    json_free(root);
    return rc;
}

/* ---------------- Throughput Benchmark (--bench) ---------------- */

static int run_benchmark(uint64_t iterations) {
    /* Realistic 5-component spindle + 3-component optical bench + CNC fillet kernel */
    Assembly sp = {
        {
            {-1, 5, 120, 1500},
            {-1, 3, 236, 2000},
            {-1, 2, 190, 1000},
            { 1, 4, 120, 1200},
            {-1, 1, 236,  800}
        },
        5
    };
    Assembly opt = {
        {
            { 1, 10, 236, 1200},
            {-1, 50,  12, 1500},
            {-1, 20,  88, 1300}
        },
        3
    };

    struct timespec t0, t1;
    if (timespec_get(&t0, TIME_UTC) == 0) {
        fprintf(stderr, "ERROR: timespec_get failed\n");
        return 1;
    }

    uint64_t rng = UINT64_C(0x9e3779b97f4a7c15);
    uint64_t checksum = 0;

    for (uint64_t it = 0; it < iterations; ++it) {
        /* Perturb tolerance & temperature bounds deterministically with data dependency */
        rng = rng * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407) + (checksum & 0xffu);
        int64_t jitter_t = (int64_t)(rng & 0x1fu);
        int64_t jitter_tol = (int64_t)((rng >> 8) & 0xffu);

        int64_t dT_min = -10 - jitter_t;
        int64_t dT_max = 40 + jitter_t;
        sp.c[0].half_tol = 1500 + jitter_tol;
        opt.c[1].half_tol = 1500 + (jitter_tol >> 1);

        int64_t sp_min = 0, sp_max = 0, opt_min = 0, opt_max = 0, eff_r = 0;
        if (!compute_worst_case_bounds(62000, &sp, dT_min, dT_max, &sp_min, &sp_max) ||
            !compute_worst_case_bounds(10000, &opt, -60 - jitter_t, 65 + jitter_t, &opt_min, &opt_max) ||
            !compute_eff_radius(3000000, 2000 + jitter_tol, 3000, 18, dT_max, &eff_r)) {
            fprintf(stderr, "ERROR: benchmark overflow\n");
            return 1;
        }
        checksum ^= (uint64_t)(sp_min ^ sp_max ^ opt_min ^ opt_max ^ eff_r);
        checksum = (checksum << 7) | (checksum >> 57);
    }

    if (timespec_get(&t1, TIME_UTC) == 0) {
        fprintf(stderr, "ERROR: timespec_get failed\n");
        return 1;
    }
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + (double)(t1.tv_nsec - t0.tv_nsec) * 1e-9;
    if (elapsed <= 0.0) elapsed = 1e-9;
    double rate = (double)iterations / elapsed;

    printf("c_benchmark_evaluations=%" PRIu64 "\n", iterations);
    printf("c_benchmark_elapsed_sec=%.6f\n", elapsed);
    printf("c_benchmark_evaluations_per_second=%.0f\n", rate);
    printf("c_benchmark_checksum=%016" PRIx64 "\n", checksum);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--bench") == 0) {
        return run_benchmark(UINT64_C(2000000));
    }
    if (argc == 3 && strcmp(argv[1], "--bench") == 0) {
        errno = 0;
        char *end = NULL;
        unsigned long long n = strtoull(argv[2], &end, 10);
        if (errno != 0 || !end || *end != '\0' || n == 0) {
            fprintf(stderr, "ERROR: invalid iteration count\n");
            return 1;
        }
        return run_benchmark((uint64_t)n);
    }
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <certificate.json> | --bench [iterations]\n", argv[0]);
        return 1;
    }
    return verify_file(argv[1]);
}
