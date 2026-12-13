#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stddef.h>

__extension__ typedef __int128 i128;

typedef enum { J_NULL, J_BOOL, J_INT, J_STRING, J_ARRAY, J_OBJECT } JType;

typedef struct JValue JValue;
typedef struct {
    char *key;
    JValue *value;
} JPair;

struct JValue {
    JType type;
    long long integer;
    int boolean;
    char *string;
    JValue **items;
    JPair *pairs;
    size_t len;
};

static void *xmalloc(size_t n) {
    void *p = malloc(n == 0 ? 1 : n);
    if (p == NULL) {
        fprintf(stderr, "allocation failure\n");
        exit(2);
    }
    return p;
}

static void *xcalloc(size_t n, size_t size) {
    void *p = calloc(n == 0 ? 1 : n, size);
    if (p == NULL) {
        fprintf(stderr, "allocation failure\n");
        exit(2);
    }
    return p;
}

static char *xstrdup_len(const char *s, size_t n) {
    char *out = xmalloc(n + 1);
    memcpy(out, s, n);
    out[n] = '\0';
    return out;
}

static JValue *jnew(JType type) {
    JValue *v = xcalloc(1, sizeof(*v));
    v->type = type;
    return v;
}

static void jfree(JValue *v) {
    size_t i;
    if (v == NULL) {
        return;
    }
    if (v->type == J_STRING) {
        free(v->string);
    } else if (v->type == J_ARRAY) {
        for (i = 0; i < v->len; i++) {
            jfree(v->items[i]);
        }
        free(v->items);
    } else if (v->type == J_OBJECT) {
        for (i = 0; i < v->len; i++) {
            free(v->pairs[i].key);
            jfree(v->pairs[i].value);
        }
        free(v->pairs);
    }
    free(v);
}

static JValue *jclone(const JValue *v) {
    size_t i;
    JValue *out = jnew(v->type);
    out->integer = v->integer;
    out->boolean = v->boolean;
    if (v->type == J_STRING) {
        out->string = xstrdup_len(v->string, strlen(v->string));
    } else if (v->type == J_ARRAY) {
        out->len = v->len;
        out->items = xcalloc(out->len, sizeof(*out->items));
        for (i = 0; i < out->len; i++) {
            out->items[i] = jclone(v->items[i]);
        }
    } else if (v->type == J_OBJECT) {
        out->len = v->len;
        out->pairs = xcalloc(out->len, sizeof(*out->pairs));
        for (i = 0; i < out->len; i++) {
            out->pairs[i].key = xstrdup_len(v->pairs[i].key, strlen(v->pairs[i].key));
            out->pairs[i].value = jclone(v->pairs[i].value);
        }
    }
    return out;
}

typedef struct {
    const char *s;
    size_t pos;
    size_t len;
} Parser;

static void skip_ws(Parser *p) {
    while (p->pos < p->len) {
        char c = p->s[p->pos];
        if (c != ' ' && c != '\t' && c != '\n' && c != '\r') {
            break;
        }
        p->pos++;
    }
}

static bool parse_hex4(Parser *p, unsigned *out) {
    unsigned value = 0;
    int i;
    if (p->pos + 4 > p->len) {
        return false;
    }
    for (i = 0; i < 4; i++) {
        char c = p->s[p->pos + i];
        unsigned d;
        if (c >= '0' && c <= '9') {
            d = (unsigned)(c - '0');
        } else if (c >= 'a' && c <= 'f') {
            d = (unsigned)(c - 'a' + 10);
        } else if (c >= 'A' && c <= 'F') {
            d = (unsigned)(c - 'A' + 10);
        } else {
            return false;
        }
        value = value * 16u + d;
    }
    p->pos += 4;
    *out = value;
    return true;
}

static bool utf8_encode(unsigned cp, char out[4], size_t *n) {
    if (cp <= 0x7fu) {
        out[0] = (char)cp;
        *n = 1;
    } else if (cp <= 0x7ffu) {
        out[0] = (char)(0xc0u | (cp >> 6));
        out[1] = (char)(0x80u | (cp & 0x3fu));
        *n = 2;
    } else {
        if (cp >= 0xd800u && cp <= 0xdfffu) {
            return false;
        }
        out[0] = (char)(0xe0u | (cp >> 12));
        out[1] = (char)(0x80u | ((cp >> 6) & 0x3fu));
        out[2] = (char)(0x80u | (cp & 0x3fu));
        *n = 3;
    }
    return true;
}

static char *parse_string_raw(Parser *p) {
    size_t cap = 32;
    size_t n = 0;
    char *out;
    if (p->pos >= p->len || p->s[p->pos] != '"') {
        return NULL;
    }
    p->pos++;
    out = xmalloc(cap);
    while (p->pos < p->len) {
        unsigned char c = (unsigned char)p->s[p->pos++];
        if (c == '"') {
            out[n] = '\0';
            return out;
        }
        if (c < 0x20u) {
            free(out);
            return NULL;
        }
        if (c == '\\') {
            char esc;
            if (p->pos >= p->len) {
                free(out);
                return NULL;
            }
            esc = p->s[p->pos++];
            if (esc == '"' || esc == '\\' || esc == '/') {
                c = (unsigned char)esc;
            } else if (esc == 'b') {
                c = '\b';
            } else if (esc == 'f') {
                c = '\f';
            } else if (esc == 'n') {
                c = '\n';
            } else if (esc == 'r') {
                c = '\r';
            } else if (esc == 't') {
                c = '\t';
            } else if (esc == 'u') {
                unsigned cp;
                char enc[4];
                size_t en = 0;
                if (!parse_hex4(p, &cp) || !utf8_encode(cp, enc, &en)) {
                    free(out);
                    return NULL;
                }
                if (n + en + 1 > cap) {
                    cap = (cap + en) * 2;
                    out = realloc(out, cap);
                    if (out == NULL) {
                        fprintf(stderr, "allocation failure\n");
                        exit(2);
                    }
                }
                memcpy(out + n, enc, en);
                n += en;
                continue;
            } else {
                free(out);
                return NULL;
            }
        }
        if (n + 2 > cap) {
            cap *= 2;
            out = realloc(out, cap);
            if (out == NULL) {
                fprintf(stderr, "allocation failure\n");
                exit(2);
            }
        }
        out[n++] = (char)c;
    }
    free(out);
    return NULL;
}

static bool consume_literal(Parser *p, const char *lit) {
    size_t n = strlen(lit);
    if (p->pos + n > p->len || memcmp(p->s + p->pos, lit, n) != 0) {
        return false;
    }
    p->pos += n;
    return true;
}

static JValue *parse_value(Parser *p, unsigned depth);

static JValue *parse_number(Parser *p) {
    bool neg = false;
    unsigned long long value = 0;
    bool any = false;
    JValue *out;
    if (p->pos < p->len && p->s[p->pos] == '-') {
        neg = true;
        p->pos++;
    }
    while (p->pos < p->len && p->s[p->pos] >= '0' && p->s[p->pos] <= '9') {
        unsigned digit = (unsigned)(p->s[p->pos] - '0');
        any = true;
        if (value > (UINT64_MAX - digit) / 10u) {
            return NULL;
        }
        value = value * 10u + digit;
        p->pos++;
    }
    if (!any || (p->pos < p->len && (p->s[p->pos] == '.' || p->s[p->pos] == 'e' || p->s[p->pos] == 'E'))) {
        return NULL;
    }
    if ((!neg && value > 9223372036854775807ull) || (neg && value > 9223372036854775808ull)) {
        return NULL;
    }
    out = jnew(J_INT);
    if (neg) {
        if (value == 9223372036854775808ull) {
            out->integer = INT64_MIN;
        } else {
            out->integer = -(long long)value;
        }
    } else {
        out->integer = (long long)value;
    }
    return out;
}

static JValue *parse_array(Parser *p, unsigned depth) {
    JValue *arr = jnew(J_ARRAY);
    size_t cap = 0;
    p->pos++;
    skip_ws(p);
    if (p->pos < p->len && p->s[p->pos] == ']') {
        p->pos++;
        return arr;
    }
    for (;;) {
        JValue *item = parse_value(p, depth + 1);
        if (item == NULL) {
            jfree(arr);
            return NULL;
        }
        if (arr->len == cap) {
            cap = cap == 0 ? 8 : cap * 2;
            arr->items = realloc(arr->items, cap * sizeof(*arr->items));
            if (arr->items == NULL) {
                fprintf(stderr, "allocation failure\n");
                exit(2);
            }
        }
        arr->items[arr->len++] = item;
        skip_ws(p);
        if (p->pos >= p->len) {
            jfree(arr);
            return NULL;
        }
        if (p->s[p->pos] == ']') {
            p->pos++;
            return arr;
        }
        if (p->s[p->pos] != ',') {
            jfree(arr);
            return NULL;
        }
        p->pos++;
        skip_ws(p);
    }
}

static JValue *parse_object(Parser *p, unsigned depth) {
    JValue *obj = jnew(J_OBJECT);
    size_t cap = 0;
    p->pos++;
    skip_ws(p);
    if (p->pos < p->len && p->s[p->pos] == '}') {
        p->pos++;
        return obj;
    }
    for (;;) {
        char *key;
        JValue *value;
        size_t i;
        skip_ws(p);
        key = parse_string_raw(p);
        if (key == NULL) {
            jfree(obj);
            return NULL;
        }
        for (i = 0; i < obj->len; i++) {
            if (strcmp(obj->pairs[i].key, key) == 0) {
                free(key);
                jfree(obj);
                return NULL;
            }
        }
        skip_ws(p);
        if (p->pos >= p->len || p->s[p->pos] != ':') {
            free(key);
            jfree(obj);
            return NULL;
        }
        p->pos++;
        skip_ws(p);
        value = parse_value(p, depth + 1);
        if (value == NULL) {
            free(key);
            jfree(obj);
            return NULL;
        }
        if (obj->len == cap) {
            cap = cap == 0 ? 8 : cap * 2;
            obj->pairs = realloc(obj->pairs, cap * sizeof(*obj->pairs));
            if (obj->pairs == NULL) {
                fprintf(stderr, "allocation failure\n");
                exit(2);
            }
        }
        obj->pairs[obj->len].key = key;
        obj->pairs[obj->len].value = value;
        obj->len++;
        skip_ws(p);
        if (p->pos >= p->len) {
            jfree(obj);
            return NULL;
        }
        if (p->s[p->pos] == '}') {
            p->pos++;
            return obj;
        }
        if (p->s[p->pos] != ',') {
            jfree(obj);
            return NULL;
        }
        p->pos++;
    }
}

static JValue *parse_value(Parser *p, unsigned depth) {
    if (depth > 64) {
        return NULL;
    }
    skip_ws(p);
    if (p->pos >= p->len) {
        return NULL;
    }
    if (p->s[p->pos] == '{') {
        return parse_object(p, depth);
    }
    if (p->s[p->pos] == '[') {
        return parse_array(p, depth);
    }
    if (p->s[p->pos] == '"') {
        char *s = parse_string_raw(p);
        JValue *out;
        if (s == NULL) {
            return NULL;
        }
        out = jnew(J_STRING);
        out->string = s;
        return out;
    }
    if (p->s[p->pos] == '-' || (p->s[p->pos] >= '0' && p->s[p->pos] <= '9')) {
        return parse_number(p);
    }
    if (consume_literal(p, "true")) {
        JValue *out = jnew(J_BOOL);
        out->boolean = 1;
        return out;
    }
    if (consume_literal(p, "false")) {
        return jnew(J_BOOL);
    }
    if (consume_literal(p, "null")) {
        return jnew(J_NULL);
    }
    return NULL;
}

static JValue *parse_json(const char *text, size_t len) {
    Parser p;
    JValue *root;
    p.s = text;
    p.pos = 0;
    p.len = len;
    root = parse_value(&p, 0);
    if (root == NULL) {
        return NULL;
    }
    skip_ws(&p);
    if (p.pos != p.len) {
        jfree(root);
        return NULL;
    }
    return root;
}

static JValue *jobj_get(JValue *obj, const char *key) {
    size_t i;
    if (obj == NULL || obj->type != J_OBJECT) {
        return NULL;
    }
    for (i = 0; i < obj->len; i++) {
        if (strcmp(obj->pairs[i].key, key) == 0) {
            return obj->pairs[i].value;
        }
    }
    return NULL;
}

static bool obj_exact_keys(JValue *obj, const char *const *keys, size_t n) {
    size_t i;
    if (obj == NULL || obj->type != J_OBJECT || obj->len != n) {
        return false;
    }
    for (i = 0; i < n; i++) {
        if (jobj_get(obj, keys[i]) == NULL) {
            return false;
        }
    }
    return true;
}

static bool jint_at(JValue *arr, size_t idx, long long *out) {
    if (arr == NULL || arr->type != J_ARRAY || idx >= arr->len || arr->items[idx]->type != J_INT) {
        return false;
    }
    *out = arr->items[idx]->integer;
    return true;
}

static bool jint_value(JValue *v, long long *out) {
    if (v == NULL || v->type != J_INT) {
        return false;
    }
    *out = v->integer;
    return true;
}

typedef struct {
    char *data;
    size_t len;
    size_t cap;
} SBuf;

static void sb_putn(SBuf *b, const char *s, size_t n) {
    if (b->len + n + 1 > b->cap) {
        size_t nc = b->cap == 0 ? 128 : b->cap;
        while (b->len + n + 1 > nc) {
            nc *= 2;
        }
        b->data = realloc(b->data, nc);
        if (b->data == NULL) {
            fprintf(stderr, "allocation failure\n");
            exit(2);
        }
        b->cap = nc;
    }
    memcpy(b->data + b->len, s, n);
    b->len += n;
    b->data[b->len] = '\0';
}

static void sb_puts(SBuf *b, const char *s) {
    sb_putn(b, s, strlen(s));
}

static void sb_json_string(SBuf *b, const char *s) {
    const unsigned char *p = (const unsigned char *)s;
    sb_putn(b, "\"", 1);
    while (*p != 0) {
        unsigned char c = *p++;
        char esc[8];
        if (c == '"' || c == '\\') {
            esc[0] = '\\';
            esc[1] = (char)c;
            sb_putn(b, esc, 2);
        } else if (c == '\b') {
            sb_putn(b, "\\b", 2);
        } else if (c == '\f') {
            sb_putn(b, "\\f", 2);
        } else if (c == '\n') {
            sb_putn(b, "\\n", 2);
        } else if (c == '\r') {
            sb_putn(b, "\\r", 2);
        } else if (c == '\t') {
            sb_putn(b, "\\t", 2);
        } else if (c < 0x20u) {
            (void)snprintf(esc, sizeof(esc), "\\u%04x", (unsigned)c);
            sb_puts(b, esc);
        } else {
            sb_putn(b, (const char *)&c, 1);
        }
    }
    sb_putn(b, "\"", 1);
}

static void sb_json(SBuf *b, const JValue *v);

static int keycmp(const void *a, const void *b) {
    const char *const *sa = a;
    const char *const *sb = b;
    return strcmp(*sa, *sb);
}

static void sb_json_object(SBuf *b, const JValue *v) {
    size_t i;
    const char **keys = xcalloc(v->len, sizeof(*keys));
    sb_putn(b, "{", 1);
    for (i = 0; i < v->len; i++) {
        keys[i] = v->pairs[i].key;
    }
    qsort(keys, v->len, sizeof(*keys), keycmp);
    for (i = 0; i < v->len; i++) {
        size_t j;
        if (i != 0) {
            sb_putn(b, ",", 1);
        }
        sb_json_string(b, keys[i]);
        sb_putn(b, ":", 1);
        for (j = 0; j < v->len; j++) {
            if (strcmp(v->pairs[j].key, keys[i]) == 0) {
                sb_json(b, v->pairs[j].value);
                break;
            }
        }
    }
    free(keys);
    sb_putn(b, "}", 1);
}

static void sb_json(SBuf *b, const JValue *v) {
    char num[64];
    size_t i;
    switch (v->type) {
    case J_NULL:
        sb_putn(b, "null", 4);
        break;
    case J_BOOL:
        sb_puts(b, v->boolean ? "true" : "false");
        break;
    case J_INT:
        (void)snprintf(num, sizeof(num), "%lld", v->integer);
        sb_puts(b, num);
        break;
    case J_STRING:
        sb_json_string(b, v->string);
        break;
    case J_ARRAY:
        sb_putn(b, "[", 1);
        for (i = 0; i < v->len; i++) {
            if (i != 0) {
                sb_putn(b, ",", 1);
            }
            sb_json(b, v->items[i]);
        }
        sb_putn(b, "]", 1);
        break;
    case J_OBJECT:
        sb_json_object(b, v);
        break;
    }
}

typedef struct {
    uint32_t h[8];
    uint64_t len;
    unsigned char buf[64];
    size_t used;
} Sha256;

static uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_init(Sha256 *s) {
    static const uint32_t init[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    memcpy(s->h, init, sizeof(init));
    s->len = 0;
    s->used = 0;
}

static void sha256_block(Sha256 *s, const unsigned char block[64]) {
    static const uint32_t k[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    uint32_t w[64];
    uint32_t a,b,c,d,e,f,g,h;
    int i;
    for (i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[i*4] << 24) | ((uint32_t)block[i*4+1] << 16) |
               ((uint32_t)block[i*4+2] << 8) | (uint32_t)block[i*4+3];
    }
    for (i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15],7) ^ rotr32(w[i-15],18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2],17) ^ rotr32(w[i-2],19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    a=s->h[0]; b=s->h[1]; c=s->h[2]; d=s->h[3]; e=s->h[4]; f=s->h[5]; g=s->h[6]; h=s->h[7];
    for (i = 0; i < 64; i++) {
        uint32_t s1 = rotr32(e,6) ^ rotr32(e,11) ^ rotr32(e,25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + s1 + ch + k[i] + w[i];
        uint32_t s0 = rotr32(a,2) ^ rotr32(a,13) ^ rotr32(a,22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    s->h[0]+=a; s->h[1]+=b; s->h[2]+=c; s->h[3]+=d; s->h[4]+=e; s->h[5]+=f; s->h[6]+=g; s->h[7]+=h;
}

static void sha256_update(Sha256 *s, const unsigned char *data, size_t n) {
    s->len += (uint64_t)n;
    while (n != 0) {
        size_t take = 64 - s->used;
        if (take > n) {
            take = n;
        }
        memcpy(s->buf + s->used, data, take);
        s->used += take;
        data += take;
        n -= take;
        if (s->used == 64) {
            sha256_block(s, s->buf);
            s->used = 0;
        }
    }
}

static void sha256_final(Sha256 *s, unsigned char out[32]) {
    uint64_t bits = s->len * 8u;
    unsigned char pad = 0x80;
    unsigned char zero = 0;
    unsigned char lenbuf[8];
    int i;
    sha256_update(s, &pad, 1);
    while (s->used != 56) {
        sha256_update(s, &zero, 1);
    }
    for (i = 0; i < 8; i++) {
        lenbuf[i] = (unsigned char)(bits >> (56 - i * 8));
    }
    sha256_update(s, lenbuf, 8);
    for (i = 0; i < 8; i++) {
        out[i*4] = (unsigned char)(s->h[i] >> 24);
        out[i*4+1] = (unsigned char)(s->h[i] >> 16);
        out[i*4+2] = (unsigned char)(s->h[i] >> 8);
        out[i*4+3] = (unsigned char)s->h[i];
    }
}

static void sha256_hex(const unsigned char *data, size_t n, char out[65]) {
    static const char hex[] = "0123456789abcdef";
    unsigned char digest[32];
    Sha256 s;
    int i;
    sha256_init(&s);
    sha256_update(&s, data, n);
    sha256_final(&s, digest);
    for (i = 0; i < 32; i++) {
        out[i*2] = hex[digest[i] >> 4];
        out[i*2+1] = hex[digest[i] & 15];
    }
    out[64] = '\0';
}

static bool add128(i128 a, i128 b, i128 *out) {
    return !__builtin_add_overflow(a, b, out);
}

static bool sub128(i128 a, i128 b, i128 *out) {
    return !__builtin_sub_overflow(a, b, out);
}

static bool mul128(i128 a, i128 b, i128 *out) {
    return !__builtin_mul_overflow(a, b, out);
}

typedef struct {
    long long v[4];
} Quat;

typedef struct {
    i128 a[3][3];
} Mat3;

static bool ck_qnorm(Quat q, i128 *out) {
    i128 acc = 0;
    int i;
    for (i = 0; i < 4; i++) {
        i128 x, next;
        if (!mul128((i128)q.v[i], (i128)q.v[i], &x) || !add128(acc, x, &next)) {
            return false;
        }
        acc = next;
    }
    *out = acc;
    return true;
}

static bool q_in_envelope(Quat q) {
    int i;
    for (i = 0; i < 4; i++) {
        if (q.v[i] > 1000000 || q.v[i] < -1000000) {
            return false;
        }
    }
    return true;
}

static bool qmul(Quat a, Quat b, Quat *out) {
    i128 r[4];
    i128 t[16];
    int i;
    const i128 aw=a.v[0], ax=a.v[1], ay=a.v[2], az=a.v[3];
    const i128 bw=b.v[0], bx=b.v[1], by=b.v[2], bz=b.v[3];
    if (!mul128(aw,bw,&t[0]) || !mul128(ax,bx,&t[1]) || !mul128(ay,by,&t[2]) || !mul128(az,bz,&t[3]) ||
        !sub128(t[0],t[1],&r[0]) || !sub128(r[0],t[2],&r[0]) || !sub128(r[0],t[3],&r[0]) ||
        !mul128(aw,bx,&t[4]) || !mul128(ax,bw,&t[5]) || !mul128(ay,bz,&t[6]) || !mul128(az,by,&t[7]) ||
        !add128(t[4],t[5],&r[1]) || !add128(r[1],t[6],&r[1]) || !sub128(r[1],t[7],&r[1]) ||
        !mul128(aw,by,&t[8]) || !mul128(ax,bz,&t[9]) || !mul128(ay,bw,&t[10]) || !mul128(az,bx,&t[11]) ||
        !sub128(t[8],t[9],&r[2]) || !add128(r[2],t[10],&r[2]) || !add128(r[2],t[11],&r[2]) ||
        !mul128(aw,bz,&t[12]) || !mul128(ax,by,&t[13]) || !mul128(ay,bx,&t[14]) || !mul128(az,bw,&t[15]) ||
        !add128(t[12],t[13],&r[3]) || !sub128(r[3],t[14],&r[3]) || !add128(r[3],t[15],&r[3])) {
        return false;
    }
    for (i = 0; i < 4; i++) {
        if (r[i] > INT64_MAX || r[i] < INT64_MIN) {
            return false;
        }
        out->v[i] = (long long)r[i];
    }
    return q_in_envelope(*out);
}

static bool rot_num(Quat q, Mat3 *m) {
    i128 w=q.v[0], x=q.v[1], y=q.v[2], z=q.v[3];
    i128 w2,x2,y2,z2,xy,xz,yz,wz,wx,wy,t;
    if (!mul128(w,w,&w2) || !mul128(x,x,&x2) || !mul128(y,y,&y2) || !mul128(z,z,&z2) ||
        !mul128(x,y,&xy) || !mul128(x,z,&xz) || !mul128(y,z,&yz) ||
        !mul128(w,z,&wz) || !mul128(w,x,&wx) || !mul128(w,y,&wy)) {
        return false;
    }
#define SETCELL(rr,cc,expr) do { if (!(expr)) return false; } while (0)
    SETCELL(0,0, add128(w2,x2,&t) && sub128(t,y2,&t) && sub128(t,z2,&m->a[0][0]));
    SETCELL(0,1, sub128(xy,wz,&t) && mul128((i128)2,t,&m->a[0][1]));
    SETCELL(0,2, add128(xz,wy,&t) && mul128((i128)2,t,&m->a[0][2]));
    SETCELL(1,0, add128(xy,wz,&t) && mul128((i128)2,t,&m->a[1][0]));
    SETCELL(1,1, sub128(w2,x2,&t) && add128(t,y2,&t) && sub128(t,z2,&m->a[1][1]));
    SETCELL(1,2, sub128(yz,wx,&t) && mul128((i128)2,t,&m->a[1][2]));
    SETCELL(2,0, sub128(xz,wy,&t) && mul128((i128)2,t,&m->a[2][0]));
    SETCELL(2,1, add128(yz,wx,&t) && mul128((i128)2,t,&m->a[2][1]));
    SETCELL(2,2, sub128(w2,x2,&t) && sub128(t,y2,&t) && add128(t,z2,&m->a[2][2]));
#undef SETCELL
    return true;
}

static bool mat_mul(const Mat3 *a, const Mat3 *b, Mat3 *out) {
    int i,j,k;
    for (i=0;i<3;i++) {
        for (j=0;j<3;j++) {
            i128 acc=0;
            for (k=0;k<3;k++) {
                i128 prod,next;
                if (!mul128(a->a[i][k],b->a[k][j],&prod) || !add128(acc,prod,&next)) {
                    return false;
                }
                acc=next;
            }
            out->a[i][j]=acc;
        }
    }
    return true;
}

static void mat_transpose(const Mat3 *a, Mat3 *out) {
    int i,j;
    for (i=0;i<3;i++) {
        for (j=0;j<3;j++) {
            out->a[i][j]=a->a[j][i];
        }
    }
}

static bool det3(const Mat3 *m, i128 *out) {
    i128 a,b,c,d,e,f,t1,t2,t3,acc;
    if (!mul128(m->a[1][1],m->a[2][2],&a) || !mul128(m->a[1][2],m->a[2][1],&b) || !sub128(a,b,&a) ||
        !mul128(m->a[0][0],a,&t1) ||
        !mul128(m->a[1][0],m->a[2][2],&c) || !mul128(m->a[1][2],m->a[2][0],&d) || !sub128(c,d,&c) ||
        !mul128(m->a[0][1],c,&t2) ||
        !mul128(m->a[1][0],m->a[2][1],&e) || !mul128(m->a[1][1],m->a[2][0],&f) || !sub128(e,f,&e) ||
        !mul128(m->a[0][2],e,&t3) ||
        !sub128(t1,t2,&acc) || !add128(acc,t3,out)) {
        return false;
    }
    return true;
}

static bool cayley_num(i128 a, i128 x, i128 y, i128 z, Mat3 *m) {
    i128 a2,x2,y2,z2,s,base,xy,xz,yz,az,ax,ay,t;
    if (!mul128(a,a,&a2) || !mul128(x,x,&x2) || !mul128(y,y,&y2) || !mul128(z,z,&z2) ||
        !add128(x2,y2,&s) || !add128(s,z2,&s) || !sub128(a2,s,&base) ||
        !mul128(x,y,&xy) || !mul128(x,z,&xz) || !mul128(y,z,&yz) ||
        !mul128(a,z,&az) || !mul128(a,x,&ax) || !mul128(a,y,&ay)) {
        return false;
    }
#define CELL(rr,cc,expr) do { if (!(expr)) return false; } while (0)
    CELL(0,0, add128(base,x2,&t) && add128(t,x2,&m->a[0][0]));
    CELL(0,1, sub128(xy,az,&t) && mul128((i128)2,t,&m->a[0][1]));
    CELL(0,2, add128(xz,ay,&t) && mul128((i128)2,t,&m->a[0][2]));
    CELL(1,0, add128(xy,az,&t) && mul128((i128)2,t,&m->a[1][0]));
    CELL(1,1, add128(base,y2,&t) && add128(t,y2,&m->a[1][1]));
    CELL(1,2, sub128(yz,ax,&t) && mul128((i128)2,t,&m->a[1][2]));
    CELL(2,0, sub128(xz,ay,&t) && mul128((i128)2,t,&m->a[2][0]));
    CELL(2,1, add128(yz,ax,&t) && mul128((i128)2,t,&m->a[2][1]));
    CELL(2,2, add128(base,z2,&t) && add128(t,z2,&m->a[2][2]));
#undef CELL
    return true;
}

static void cayley_minus_mat(Quat q, Mat3 *m) {
    m->a[0][0] = q.v[0];  m->a[0][1] = q.v[3];  m->a[0][2] = -q.v[2];
    m->a[1][0] = -q.v[3]; m->a[1][1] = q.v[0];  m->a[1][2] = q.v[1];
    m->a[2][0] = q.v[2];  m->a[2][1] = -q.v[1]; m->a[2][2] = q.v[0];
}

static void cayley_plus_mat(Quat q, Mat3 *m) {
    m->a[0][0] = q.v[0];  m->a[0][1] = -q.v[3]; m->a[0][2] = q.v[2];
    m->a[1][0] = q.v[3];  m->a[1][1] = q.v[0];  m->a[1][2] = -q.v[1];
    m->a[2][0] = -q.v[2]; m->a[2][1] = q.v[1];  m->a[2][2] = q.v[0];
}

static bool mat_equal(const Mat3 *a, const Mat3 *b) {
    int i,j;
    for (i=0;i<3;i++) {
        for (j=0;j<3;j++) {
            if (a->a[i][j] != b->a[i][j]) {
                return false;
            }
        }
    }
    return true;
}

static Quat hinge(Quat q) {
    Quat out;
    out.v[0] = -q.v[1];
    out.v[1] = q.v[0];
    out.v[2] = -q.v[3];
    out.v[3] = q.v[2];
    return out;
}

static Quat hinge_y(Quat q) {
    Quat out;
    out.v[0] = -q.v[2];
    out.v[1] = q.v[3];
    out.v[2] = q.v[0];
    out.v[3] = -q.v[1];
    return out;
}

static Quat hinge_z(Quat q) {
    Quat out;
    out.v[0] = -q.v[3];
    out.v[1] = -q.v[2];
    out.v[2] = q.v[1];
    out.v[3] = q.v[0];
    return out;
}

static void hinge_correct(Mat3 *m) {
    int j;
    for (j=0;j<3;j++) {
        m->a[1][j] = -m->a[1][j];
        m->a[2][j] = -m->a[2][j];
    }
}

static void hinge_correct_y(Mat3 *m) {
    int j;
    for (j=0;j<3;j++) {
        m->a[0][j] = -m->a[0][j];
        m->a[2][j] = -m->a[2][j];
    }
}

static void hinge_correct_z(Mat3 *m) {
    int j;
    for (j=0;j<3;j++) {
        m->a[0][j] = -m->a[0][j];
        m->a[1][j] = -m->a[1][j];
    }
}

static i128 gcd128(i128 a, i128 b) {
    if (a < 0) {
        a = -a;
    }
    if (b < 0) {
        b = -b;
    }
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

typedef struct {
    Quat *quats;
    size_t nquats;
    Quat (*pairs)[2];
    size_t npairs;
    long long kmin, kmax, volatile_k;
    Quat *traj;
    size_t ntraj;
} Inputs;

static void free_inputs(Inputs *in) {
    free(in->quats);
    free(in->pairs);
    free(in->traj);
    memset(in,0,sizeof(*in));
}

static bool parse_quat_array(JValue *arr, size_t expect, Quat **out, const char *name) {
    size_t i,j;
    Quat *qs;
    (void)name;
    if (arr == NULL || arr->type != J_ARRAY || arr->len != expect) {
        return false;
    }
    qs = xcalloc(expect, sizeof(*qs));
    for (i=0;i<expect;i++) {
        JValue *row = arr->items[i];
        i128 n;
        if (row->type != J_ARRAY || row->len != 4) {
            free(qs);
            return false;
        }
        for (j=0;j<4;j++) {
            if (!jint_at(row,j,&qs[i].v[j])) {
                free(qs);
                return false;
            }
        }
        if (!q_in_envelope(qs[i]) || !ck_qnorm(qs[i], &n) || n <= 0) {
            free(qs);
            return false;
        }
    }
    *out = qs;
    return true;
}

static bool parse_inputs(JValue *root, Inputs *in, char digest[65]) {
    static const char *const root_keys[] = {"inputs","mutations","results","schema_version"};
    static const char *const input_keys[] = {"blowup","composition_pairs","quaternions","trajectory"};
    static const char *const blow_keys[] = {"k_max","k_min","volatile_k"};
    JValue *inp,*qarr,*parr,*blow,*trarr;
    JValue *v;
    size_t i,j,side;
    SBuf canon;
    if (!obj_exact_keys(root,root_keys,4)) {
        return false;
    }
    v=jobj_get(root,"schema_version");
    if (v == NULL || v->type != J_STRING || strcmp(v->string,"cayley_atlas.v1") != 0) {
        return false;
    }
    inp=jobj_get(root,"inputs");
    if (!obj_exact_keys(inp,input_keys,4)) {
        return false;
    }
    qarr=jobj_get(inp,"quaternions");
    if (!parse_quat_array(qarr,8,&in->quats,"quaternions")) {
        return false;
    }
    in->nquats=8;
    parr=jobj_get(inp,"composition_pairs");
    if (parr == NULL || parr->type != J_ARRAY || parr->len != 6) {
        free_inputs(in);
        return false;
    }
    in->pairs=xcalloc(6,sizeof(*in->pairs));
    in->npairs=6;
    for (i=0;i<6;i++) {
        JValue *pair=parr->items[i];
        if (pair->type != J_ARRAY || pair->len != 2) {
            free_inputs(in);
            return false;
        }
        for (side=0;side<2;side++) {
            JValue *row=pair->items[side];
            i128 n;
            if (row->type != J_ARRAY || row->len != 4) {
                free_inputs(in);
                return false;
            }
            for (j=0;j<4;j++) {
                if (!jint_at(row,j,&in->pairs[i][side].v[j])) {
                    free_inputs(in);
                    return false;
                }
            }
            if (!q_in_envelope(in->pairs[i][side]) || !ck_qnorm(in->pairs[i][side], &n) || n <= 0) {
                free_inputs(in);
                return false;
            }
        }
    }
    blow=jobj_get(inp,"blowup");
    if (!obj_exact_keys(blow,blow_keys,3) ||
        !jint_value(jobj_get(blow,"k_min"),&in->kmin) ||
        !jint_value(jobj_get(blow,"k_max"),&in->kmax) ||
        !jint_value(jobj_get(blow,"volatile_k"),&in->volatile_k)) {
        free_inputs(in);
        return false;
    }
    if (in->kmin != 1 || in->kmax != 16 || in->volatile_k != 28) {
        free_inputs(in);
        return false;
    }
    trarr=jobj_get(inp,"trajectory");
    if (!parse_quat_array(trarr,256,&in->traj,"trajectory")) {
        free_inputs(in);
        return false;
    }
    in->ntraj=256;
    memset(&canon,0,sizeof(canon));
    sb_json(&canon,inp);
    sha256_hex((const unsigned char *)canon.data,canon.len,digest);
    free(canon.data);
    return true;
}

typedef struct {
    char inputs_sha256[65];
    long long quaternion_cases;
    long long orthogonality_entry_checks;
    long long determinant_checks;
    long long cayley_equation_entry_checks;
    long long composition_pairs;
    long long composition_entry_checks;
    long long pigeonhole_cases;
    long long antipodal_cases;
    long long antipodal_exact_zero_defects;
    long long hinged_norm_bound_violations;
    long long binary64_scalar_loss_num;
    long long binary64_scalar_loss_den;
    long long binary64_volatile_k;
    long long trajectory_steps;
    long long chart0_steps;
    long long chart1_steps;
    long long active_chart_matrix_checks;
    long long max_active_rodrigues_sq_num;
    long long max_active_rodrigues_sq_den;
    long long handoffs;
    long long continuity_checks;
    long long chatter_events;
    long long singular_steps;
} Results;

static bool check_quat_math(const Inputs *in, Results *r) {
    size_t i,pair;
    int rr,cc;
    memset(r,0,sizeof(*r));
    r->max_active_rodrigues_sq_den = 1;
    for (i=0;i<in->nquats;i++) {
        Quat q=in->quats[i];
        Quat qx=hinge(q), qy=hinge_y(q), qz=hinge_z(q);
        i128 n,want,n2,n3,det,maxsq;
        Mat3 m,c0,cx,cy,cz,cmin,cpls,clhs,mt,gram;
        if (!ck_qnorm(q,&n) || n <= 0 || !rot_num(q,&m) ||
            !cayley_num((i128)q.v[0],(i128)q.v[1],(i128)q.v[2],(i128)q.v[3],&c0) ||
            !cayley_num((i128)qx.v[0],(i128)qx.v[1],(i128)qx.v[2],(i128)qx.v[3],&cx) ||
            !cayley_num((i128)qy.v[0],(i128)qy.v[1],(i128)qy.v[2],(i128)qy.v[3],&cy) ||
            !cayley_num((i128)qz.v[0],(i128)qz.v[1],(i128)qz.v[2],(i128)qz.v[3],&cz)) {
            return false;
        }
        hinge_correct(&cx);
        hinge_correct_y(&cy);
        hinge_correct_z(&cz);
        if (!mat_equal(&c0,&m) || !mat_equal(&cx,&m) || !mat_equal(&cy,&m) || !mat_equal(&cz,&m)) {
            return false;
        }
        cayley_minus_mat(q,&cmin);
        cayley_plus_mat(q,&cpls);
        if (!mat_mul(&cmin,&m,&clhs)) {
            return false;
        }
        for (rr=0;rr<3;rr++) {
            for (cc=0;cc<3;cc++) {
                i128 rhs;
                if (!mul128(n,cpls.a[rr][cc],&rhs) || clhs.a[rr][cc] != rhs) {
                    return false;
                }
                r->cayley_equation_entry_checks++;
            }
        }
        mat_transpose(&m,&mt);
        if (!mat_mul(&m,&mt,&gram) || !mul128(n,n,&n2) || !mul128(n2,n,&n3)) {
            return false;
        }
        for (rr=0;rr<3;rr++) {
            for (cc=0;cc<3;cc++) {
                want = rr == cc ? n2 : 0;
                if (gram.a[rr][cc] != want) {
                    return false;
                }
                r->orthogonality_entry_checks++;
            }
        }
        if (!det3(&m,&det) || det != n3) {
            return false;
        }
        r->determinant_checks++;
        maxsq = (i128)q.v[0] * (i128)q.v[0];
        for (cc=1;cc<4;cc++) {
            i128 sq = (i128)q.v[cc] * (i128)q.v[cc];
            if (sq > maxsq) {
                maxsq = sq;
            }
        }
        if (maxsq <= 0 || (i128)4 * maxsq < n || (n - maxsq) > (i128)3 * maxsq) {
            return false;
        }
        r->pigeonhole_cases++;
    }
    r->quaternion_cases=(long long)in->nquats;
    for (pair=0;pair<in->npairs;pair++) {
        Quat qp;
        Mat3 left,ma,mb,right;
        if (!qmul(in->pairs[pair][0],in->pairs[pair][1],&qp) || !rot_num(qp,&left) ||
            !rot_num(in->pairs[pair][0],&ma) || !rot_num(in->pairs[pair][1],&mb) || !mat_mul(&ma,&mb,&right)) {
            return false;
        }
        for (rr=0;rr<3;rr++) {
            for (cc=0;cc<3;cc++) {
                if (left.a[rr][cc] != right.a[rr][cc]) {
                    return false;
                }
                r->composition_entry_checks++;
            }
        }
    }
    r->composition_pairs=(long long)in->npairs;
    return true;
}

static bool pow4_minus(long long k, i128 *inv_num, i128 *inv_den) {
    i128 den=1;
    long long i;
    for (i=0;i<2*k;i++) {
        if (!mul128(den,(i128)2,&den)) {
            return false;
        }
    }
    *inv_num=1;
    *inv_den=den;
    return true;
}

static bool check_blowup(const Inputs *in, Results *r) {
    long long k;
    for (k=in->kmin;k<=in->kmax;k++) {
        Quat q,qh;
        i128 n,nh,n2,hn,hd,en,ed;
        Mat3 m,mh,gram,mt;
        bool exact_zero=true;
        int rr,cc;
        q.v[0]=1;
        if (k >= 62) {
            return false;
        }
        q.v[1]=1LL<<k;
        q.v[2]=0;
        q.v[3]=0;
        if (!ck_qnorm(q,&n) || !rot_num(q,&m)) {
            return false;
        }
        qh=hinge(q);
        if (!ck_qnorm(qh,&nh) || nh != n ||
            !cayley_num((i128)qh.v[0],(i128)qh.v[1],(i128)qh.v[2],(i128)qh.v[3],&mh)) {
            return false;
        }
        hn=(i128)qh.v[1]*qh.v[1]+(i128)qh.v[2]*qh.v[2]+(i128)qh.v[3]*qh.v[3];
        hd=(i128)qh.v[0]*qh.v[0];
        if (!pow4_minus(k,&en,&ed) || hn*ed != hd*en) {
            return false;
        }
        if (hn*4 > hd) {
            r->hinged_norm_bound_violations++;
        }
        if ((i128)q.v[1]*q.v[1] != ((i128)1<<(2*k))) {
            return false;
        }
        mat_transpose(&m,&mt);
        if (!mat_mul(&m,&mt,&gram) || !mul128(n,n,&n2)) {
            return false;
        }
        for (rr=0;rr<3;rr++) {
            for (cc=0;cc<3;cc++) {
                if (gram.a[rr][cc] != (rr == cc ? n2 : 0)) {
                    exact_zero=false;
                }
            }
        }
        hinge_correct(&mh);
        if (!mat_equal(&mh,&m)) {
            return false;
        }
        if (exact_zero) {
            r->antipodal_exact_zero_defects++;
        }
        r->antipodal_cases++;
    }
    {
        volatile double xv=(double)(1LL << in->volatile_k);
        volatile double xsq=xv*xv;
        volatile double nvol=1.0+xsq;
        bool retained=(nvol != xsq);
        r->binary64_scalar_loss_num=retained ? 0 : 1;
        r->binary64_scalar_loss_den=1;
    }
    r->binary64_volatile_k=in->volatile_k;
    return true;
}

static bool check_trajectory(const Inputs *in, Results *r) {
    size_t step;
    int state=0;
    long long last_handoff=-1000000;
    i128 best_num=0, best_den=1;
    for (step=0;step<in->ntraj;step++) {
        Quat q=in->traj[step];
        i128 n,w2;
        Mat3 mr;
        int old=state;
        if (!ck_qnorm(q,&n) || n <= 0 || !mul128((i128)q.v[0],(i128)q.v[0],&w2) || !rot_num(q,&mr)) {
            return false;
        }
        if (step == 0 && (i128)4*w2 < (i128)3*n) {
            return false;
        }
        if (state == 0 && (i128)2*w2 <= n) {
            state=1;
        } else if (state == 1 && (i128)4*w2 >= (i128)3*n) {
            state=0;
        }
        if (state != old) {
            Quat qh=hinge(q);
            Mat3 c0,c1;
            r->handoffs++;
            if ((long long)step == last_handoff + 1) {
                r->chatter_events++;
            }
            last_handoff=(long long)step;
            if (!cayley_num((i128)q.v[0],(i128)q.v[1],(i128)q.v[2],(i128)q.v[3],&c0) ||
                !cayley_num((i128)qh.v[0],(i128)qh.v[1],(i128)qh.v[2],(i128)qh.v[3],&c1)) {
                return false;
            }
            hinge_correct(&c1);
            if (!mat_equal(&c0,&c1) || !mat_equal(&c0,&mr)) {
                return false;
            }
            r->continuity_checks++;
        }
        if (state == 0) {
            r->chart0_steps++;
            if (q.v[0] == 0) {
                r->singular_steps++;
            } else {
                Mat3 c0;
                i128 num, den, lhs, rhs, g;
                if (!cayley_num((i128)q.v[0],(i128)q.v[1],(i128)q.v[2],(i128)q.v[3],&c0) ||
                    !mat_equal(&c0,&mr)) {
                    return false;
                }
                r->active_chart_matrix_checks++;
                den = w2;
                if (!sub128(n, den, &num) || !mul128(num, best_den, &lhs) || !mul128(best_num, den, &rhs)) {
                    return false;
                }
                if (lhs > rhs) {
                    g = gcd128(num, den);
                    best_num = num / g;
                    best_den = den / g;
                }
            }
        } else {
            Quat qh=hinge(q);
            r->chart1_steps++;
            if (qh.v[0] == 0) {
                r->singular_steps++;
            } else {
                Mat3 c1;
                i128 den, num, lhs, rhs, g;
                if (!cayley_num((i128)qh.v[0],(i128)qh.v[1],(i128)qh.v[2],(i128)qh.v[3],&c1)) {
                    return false;
                }
                hinge_correct(&c1);
                if (!mat_equal(&c1,&mr)) {
                    return false;
                }
                r->active_chart_matrix_checks++;
                if (!mul128((i128)qh.v[0],(i128)qh.v[0],&den) || !sub128(n, den, &num) ||
                    !mul128(num, best_den, &lhs) || !mul128(best_num, den, &rhs)) {
                    return false;
                }
                if (lhs > rhs) {
                    g = gcd128(num, den);
                    best_num = num / g;
                    best_den = den / g;
                }
            }
        }
    }
    if (best_num > INT64_MAX || best_den > INT64_MAX || best_den <= 0) {
        return false;
    }
    r->max_active_rodrigues_sq_num = (long long)best_num;
    r->max_active_rodrigues_sq_den = (long long)best_den;
    r->trajectory_steps=(long long)in->ntraj;
    return true;
}

typedef struct {
    const char *key;
    size_t offset;
} ResultField;

#define RF(name) {#name, offsetof(Results,name)}

static const ResultField result_fields[] = {
    RF(inputs_sha256), RF(quaternion_cases), RF(orthogonality_entry_checks), RF(determinant_checks),
    RF(cayley_equation_entry_checks), RF(composition_pairs), RF(composition_entry_checks), RF(pigeonhole_cases),
    RF(antipodal_cases), RF(antipodal_exact_zero_defects), RF(hinged_norm_bound_violations),
    RF(binary64_scalar_loss_num), RF(binary64_scalar_loss_den), RF(binary64_volatile_k),
    RF(trajectory_steps), RF(chart0_steps), RF(chart1_steps), RF(active_chart_matrix_checks),
    RF(max_active_rodrigues_sq_num), RF(max_active_rodrigues_sq_den),
    RF(handoffs), RF(continuity_checks), RF(chatter_events), RF(singular_steps)
};

static bool compute_results(const Inputs *in, Results *r, const char digest[65]) {
    if (!check_quat_math(in,r) || !check_blowup(in,r) || !check_trajectory(in,r)) {
        return false;
    }
    memcpy(r->inputs_sha256,digest,65);
    return true;
}

static bool validate_results_object(JValue *root, const Results *r) {
    static const char *const keys[] = {
        "active_chart_matrix_checks","antipodal_cases","antipodal_exact_zero_defects",
        "binary64_scalar_loss_den","binary64_scalar_loss_num","binary64_volatile_k",
        "cayley_equation_entry_checks","chart0_steps","chart1_steps","chatter_events",
        "composition_entry_checks","composition_pairs","continuity_checks","determinant_checks",
        "handoffs","hinged_norm_bound_violations","inputs_sha256",
        "max_active_rodrigues_sq_den","max_active_rodrigues_sq_num","orthogonality_entry_checks",
        "pigeonhole_cases","quaternion_cases","singular_steps","trajectory_steps"
    };
    JValue *obj=jobj_get(root,"results");
    size_t i;
    if (!obj_exact_keys(obj,keys,24)) {
        return false;
    }
    for (i=0;i<sizeof(result_fields)/sizeof(result_fields[0]);i++) {
        JValue *v=jobj_get(obj,result_fields[i].key);
        if (strcmp(result_fields[i].key,"inputs_sha256") == 0) {
            if (v == NULL || v->type != J_STRING || strcmp(v->string,r->inputs_sha256) != 0) {
                return false;
            }
        } else {
            long long want=*(const long long *)((const char *)r + result_fields[i].offset);
            long long got;
            if (!jint_value(v,&got) || got != want) {
                return false;
            }
        }
    }
    return true;
}

static void sync_results_json(JValue *results_obj, const Results *r) {
    size_t i;
    if (results_obj == NULL || results_obj->type != J_OBJECT) {
        return;
    }
    for (i=0;i<sizeof(result_fields)/sizeof(result_fields[0]);i++) {
        JValue *v=jobj_get(results_obj,result_fields[i].key);
        if (v == NULL) {
            continue;
        }
        if (strcmp(result_fields[i].key,"inputs_sha256") == 0) {
            if (v->type == J_STRING) {
                free(v->string);
                v->string = xstrdup_len(r->inputs_sha256, 64);
            }
        } else if (v->type == J_INT) {
            v->integer = *(const long long *)((const char *)r + result_fields[i].offset);
        }
    }
}

static bool validate_math(JValue *root, Results *out, Inputs *out_inputs) {
    Inputs in;
    Results r;
    char digest[65];
    memset(&in,0,sizeof(in));
    if (!parse_inputs(root,&in,digest)) {
        return false;
    }
    if (!compute_results(&in,&r,digest)) {
        free_inputs(&in);
        return false;
    }
    if (!validate_results_object(root,&r)) {
        free_inputs(&in);
        return false;
    }
    if (r.hinged_norm_bound_violations != 0 || r.chatter_events != 0 || r.singular_steps != 0 ||
        r.active_chart_matrix_checks != r.trajectory_steps ||
        r.max_active_rodrigues_sq_den <= 0 ||
        (i128)r.max_active_rodrigues_sq_num > (i128)3 * (i128)r.max_active_rodrigues_sq_den ||
        r.continuity_checks != r.handoffs || r.handoffs < 1) {
        free_inputs(&in);
        return false;
    }
    if (out != NULL) {
        *out=r;
    }
    if (out_inputs != NULL) {
        *out_inputs=in;
    } else {
        free_inputs(&in);
    }
    return true;
}

static bool mutation_shape(JValue *m) {
    JValue *v;
    size_t i;
    if (m == NULL || m->type != J_OBJECT) {
        return false;
    }
    for (i=0;i<m->len;i++) {
        const char *k = m->pairs[i].key;
        if (strcmp(k,"id") != 0 && strcmp(k,"class") != 0 && strcmp(k,"op") != 0 &&
            strcmp(k,"path") != 0 && strcmp(k,"value") != 0 && strcmp(k,"amount") != 0) {
            return false;
        }
    }
    v=jobj_get(m,"id");
    if (v == NULL || v->type != J_STRING) {
        return false;
    }
    v=jobj_get(m,"class");
    if (v == NULL || v->type != J_STRING) {
        return false;
    }
    v=jobj_get(m,"op");
    if (v == NULL || v->type != J_STRING) {
        return false;
    }
    v=jobj_get(m,"path");
    if (v == NULL || v->type != J_ARRAY || v->len == 0) {
        return false;
    }
    return true;
}

static bool apply_mutation(JValue *root, JValue *mutation, JValue **out) {
    JValue *copy,*path,*opv,*cur;
    size_t i;
    if (!mutation_shape(mutation)) {
        return false;
    }
    copy=jclone(root);
    path=jobj_get(mutation,"path");
    opv=jobj_get(mutation,"op");
    cur=copy;
    for (i=0;i+1<path->len;i++) {
        JValue *part=path->items[i];
        if (part->type == J_STRING) {
            cur=jobj_get(cur,part->string);
        } else if (part->type == J_INT) {
            if (cur == NULL || cur->type != J_ARRAY || part->integer < 0 || (size_t)part->integer >= cur->len) {
                cur=NULL;
            } else {
                cur=cur->items[part->integer];
            }
        } else {
            cur=NULL;
        }
        if (cur == NULL) {
            jfree(copy);
            return false;
        }
    }
    {
        JValue *leaf=path->items[path->len-1];
        const char *op=opv->string;
        if (strcmp(op,"increment") == 0) {
            JValue *amount=jobj_get(mutation,"amount");
            long long *target=NULL;
            long long newv;
            if (amount == NULL || amount->type != J_INT || amount->integer == 0) {
                jfree(copy);
                return false;
            }
            if (leaf->type == J_STRING) {
                JValue *t=jobj_get(cur,leaf->string);
                if (t != NULL && t->type == J_INT) {
                    target=&t->integer;
                }
            } else if (leaf->type == J_INT && cur->type == J_ARRAY && leaf->integer >= 0 && (size_t)leaf->integer < cur->len && cur->items[leaf->integer]->type == J_INT) {
                target=&cur->items[leaf->integer]->integer;
            }
            if (target == NULL || __builtin_add_overflow(*target,amount->integer,&newv)) {
                jfree(copy);
                return false;
            }
            *target=newv;
        } else if (strcmp(op,"set") == 0 || strcmp(op,"rehash_set") == 0) {
            JValue *value=jobj_get(mutation,"value");
            JValue *cloned;
            if (value == NULL) {
                jfree(copy);
                return false;
            }
            cloned=jclone(value);
            if (leaf->type == J_STRING) {
                size_t pi;
                bool found=false;
                if (cur->type != J_OBJECT) {
                    jfree(cloned);
                    jfree(copy);
                    return false;
                }
                for (pi=0;pi<cur->len;pi++) {
                    if (strcmp(cur->pairs[pi].key,leaf->string) == 0) {
                        jfree(cur->pairs[pi].value);
                        cur->pairs[pi].value=cloned;
                        found=true;
                        break;
                    }
                }
                if (!found) {
                    jfree(cloned);
                    jfree(copy);
                    return false;
                }
            } else if (leaf->type == J_INT && cur->type == J_ARRAY && leaf->integer >= 0 && (size_t)leaf->integer < cur->len) {
                jfree(cur->items[leaf->integer]);
                cur->items[leaf->integer]=cloned;
            } else {
                jfree(cloned);
                jfree(copy);
                return false;
            }
            if (strcmp(op,"rehash_set") == 0) {
                Inputs tmp_in;
                Results tmp_res;
                char tmp_digest[65];
                JValue *res_obj = jobj_get(copy, "results");
                memset(&tmp_in, 0, sizeof(tmp_in));
                if (parse_inputs(copy, &tmp_in, tmp_digest) && compute_results(&tmp_in, &tmp_res, tmp_digest)) {
                    sync_results_json(res_obj, &tmp_res);
                    free_inputs(&tmp_in);
                } else {
                    JValue *inp_obj = jobj_get(copy, "inputs");
                    JValue *sha_val = jobj_get(res_obj, "inputs_sha256");
                    free_inputs(&tmp_in);
                    if (inp_obj != NULL && inp_obj->type == J_OBJECT && sha_val != NULL && sha_val->type == J_STRING) {
                        SBuf canon;
                        memset(&canon, 0, sizeof(canon));
                        sb_json(&canon, inp_obj);
                        sha256_hex((const unsigned char *)canon.data, canon.len, tmp_digest);
                        free(canon.data);
                        free(sha_val->string);
                        sha_val->string = xstrdup_len(tmp_digest, 64);
                    }
                }
            }
        } else if (strcmp(op,"flip_bool") == 0) {
            if (leaf->type != J_STRING) {
                jfree(copy);
                return false;
            }
            {
                JValue *t=jobj_get(cur,leaf->string);
                if (t == NULL || t->type != J_BOOL) {
                    jfree(copy);
                    return false;
                }
                t->boolean=!t->boolean;
            }
        } else {
            jfree(copy);
            return false;
        }
    }
    *out=copy;
    return true;
}

static int count_bits(unsigned long long mask) {
    int count = 0;
    while (mask != 0) {
        count += (int)(mask & 1ull);
        mask >>= 1;
    }
    return count;
}

static bool validate_mutants(JValue *root, long long *tested, long long *rejected) {
    JValue *muts=jobj_get(root,"mutations");
    size_t i,j;
    unsigned long long classes=0;
    static const char *known[] = {
        "schema_version","input_quaternion","composition_input","trajectory_input",
        "blowup_parameter","result_scalar","result_forgery","semantic_invariant"
    };
    *tested=0;
    *rejected=0;
    if (muts == NULL || muts->type != J_ARRAY || muts->len < 96) {
        return false;
    }
    for (i=0;i<muts->len;i++) {
        JValue *m=muts->items[i];
        JValue *cv;
        bool found=false;
        if (!mutation_shape(m)) {
            return false;
        }
        cv=jobj_get(m,"class");
        for (j=0;j<sizeof(known)/sizeof(known[0]);j++) {
            if (strcmp(cv->string,known[j]) == 0) {
                classes |= 1ull << j;
                found=true;
                break;
            }
        }
        if (!found) {
            return false;
        }
        for (j=0;j<i;j++) {
            JValue *a=jobj_get(muts->items[i],"id");
            JValue *b=jobj_get(muts->items[j],"id");
            if (a != NULL && b != NULL && a->type == J_STRING && b->type == J_STRING && strcmp(a->string,b->string) == 0) {
                return false;
            }
        }
    }
    if (count_bits(classes) < 8) {
        return false;
    }
    for (i=0;i<muts->len;i++) {
        JValue *forged=NULL;
        bool ok=false;
        (*tested)++;
        if (apply_mutation(root,muts->items[i],&forged)) {
            ok=validate_math(forged,NULL,NULL);
            jfree(forged);
        }
        if (!ok) {
            (*rejected)++;
        }
    }
    return *tested == *rejected;
}

static unsigned char *read_file(const char *path, size_t *len) {
    FILE *fh=fopen(path,"rb");
    unsigned char *buf;
    long end;
    if (fh == NULL) {
        return NULL;
    }
    if (fseek(fh,0,SEEK_END) != 0 || (end=ftell(fh)) < 0 || fseek(fh,0,SEEK_SET) != 0) {
        fclose(fh);
        return NULL;
    }
    buf=xmalloc((size_t)end + 1);
    if (end != 0 && fread(buf,1,(size_t)end,fh) != (size_t)end) {
        free(buf);
        fclose(fh);
        return NULL;
    }
    fclose(fh);
    buf[end]='\0';
    *len=(size_t)end;
    return buf;
}

static void print_report(const Results *r, long long tested, long long rejected, const char sha[65]) {
    printf("cayley_atlas_certification=PASS\n");
    printf("schema=cayley_atlas.v1\n");
    printf("quaternion_cases=%lld\n",r->quaternion_cases);
    printf("orthogonality_entry_checks=%lld\n",r->orthogonality_entry_checks);
    printf("determinant_checks=%lld\n",r->determinant_checks);
    printf("cayley_equation_entry_checks=%lld\n",r->cayley_equation_entry_checks);
    printf("composition_pairs=%lld\n",r->composition_pairs);
    printf("composition_entry_checks=%lld\n",r->composition_entry_checks);
    printf("pigeonhole_cases=%lld\n",r->pigeonhole_cases);
    printf("antipodal_cases=%lld\n",r->antipodal_cases);
    printf("antipodal_exact_zero_defects=%lld\n",r->antipodal_exact_zero_defects);
    printf("hinged_norm_bound_violations=%lld\n",r->hinged_norm_bound_violations);
    printf("binary64_volatile_k=%lld\n",r->binary64_volatile_k);
    printf("binary64_scalar_loss=%lld/%lld\n",r->binary64_scalar_loss_num,r->binary64_scalar_loss_den);
    printf("trajectory_steps=%lld\n",r->trajectory_steps);
    printf("chart0_steps=%lld\n",r->chart0_steps);
    printf("chart1_steps=%lld\n",r->chart1_steps);
    printf("active_chart_matrix_checks=%lld\n",r->active_chart_matrix_checks);
    printf("max_active_rodrigues_sq=%lld/%lld\n",r->max_active_rodrigues_sq_num,r->max_active_rodrigues_sq_den);
    printf("handoffs=%lld\n",r->handoffs);
    printf("continuity_checks=%lld\n",r->continuity_checks);
    printf("chatter_events=%lld\n",r->chatter_events);
    printf("singular_steps=%lld\n",r->singular_steps);
    printf("mutants_tested=%lld\n",tested);
    printf("mutants_rejected=%lld\n",rejected);
    printf("mutant_false_accepts=%lld\n",tested-rejected);
    printf("certificate_sha256=%s\n",sha);
}

static long long benchmark_rotations(const Inputs *in) {
    const long long rounds = 2000;
    volatile long long sink = 0;
    struct timespec start, stop;
    long long round;
    long long dep = 0;
    if (in == NULL || in->ntraj == 0) {
        return 0;
    }
    if (timespec_get(&start, TIME_UTC) != TIME_UTC) {
        return 0;
    }
    for (round = 0; round < rounds; round++) {
        size_t step;
        int state = 0;
        for (step = 0; step < in->ntraj; step++) {
            Quat q = in->traj[step];
            i128 n, w2;
            Mat3 m;
            q.v[2] += (dep & 1);
            if (!ck_qnorm(q, &n) || !mul128((i128)q.v[0], (i128)q.v[0], &w2)) {
                return 0;
            }
            if (state == 0 && (i128)2 * w2 <= n) {
                state = 1;
            } else if (state == 1 && (i128)4 * w2 >= (i128)3 * n) {
                state = 0;
            }
            if (state == 0) {
                if (!cayley_num((i128)q.v[0], (i128)q.v[1], (i128)q.v[2], (i128)q.v[3], &m)) {
                    return 0;
                }
            } else {
                Quat qh = hinge(q);
                if (!cayley_num((i128)qh.v[0], (i128)qh.v[1], (i128)qh.v[2], (i128)qh.v[3], &m)) {
                    return 0;
                }
                hinge_correct(&m);
            }
            dep ^= (long long)(m.a[0][0] ^ m.a[1][2] ^ m.a[2][1]);
        }
    }
    if (timespec_get(&stop, TIME_UTC) != TIME_UTC) {
        return 0;
    }
    sink = dep;
    (void)sink;
    {
        double elapsed_ns = (double)(stop.tv_sec - start.tv_sec) * 1e9
                          + (double)(stop.tv_nsec - start.tv_nsec);
        double total_ops = (double)rounds * (double)in->ntraj;
        if (elapsed_ns <= 0.0) {
            return 0;
        }
        return (long long)(total_ops * 1e9 / elapsed_ns);
    }
}

int main(int argc, char **argv) {
    const char *path = NULL;
    unsigned char *raw;
    size_t len = 0;
    JValue *root;
    Inputs verified_in;
    Results r;
    long long tested = 0, rejected = 0;
    char filesha[65];
    bool bench = false;
    int i;
    memset(&verified_in, 0, sizeof(verified_in));
    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--bench") == 0) {
            if (bench) {
                fprintf(stderr, "usage: cayley_atlas_cert [certificate.json] [--bench]\n");
                return 2;
            }
            bench = true;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "usage: cayley_atlas_cert [certificate.json] [--bench]\n");
            return 2;
        } else {
            if (path != NULL) {
                fprintf(stderr, "usage: cayley_atlas_cert [certificate.json] [--bench]\n");
                return 2;
            }
            path = argv[i];
        }
    }
    if (path == NULL) {
        path = "certificate.json";
    }
    raw = read_file(path, &len);
    if (raw == NULL) {
        fprintf(stderr, "cayley_atlas_certification=FAIL: cannot read certificate\n");
        return 1;
    }
    sha256_hex(raw, len, filesha);
    root = parse_json((const char *)raw, len);
    free(raw);
    if (root == NULL) {
        fprintf(stderr, "cayley_atlas_certification=FAIL: invalid JSON\n");
        return 1;
    }
    if (!validate_math(root, &r, bench ? &verified_in : NULL) || !validate_mutants(root, &tested, &rejected)) {
        free_inputs(&verified_in);
        jfree(root);
        fprintf(stderr, "cayley_atlas_certification=FAIL: verification rejected certificate\n");
        return 1;
    }
    jfree(root);
    if (bench) {
        printf("c_benchmark_rotations_per_second=%lld\n", benchmark_rotations(&verified_in));
        free_inputs(&verified_in);
    }
    print_report(&r, tested, rejected, filesha);
    return 0;
}
