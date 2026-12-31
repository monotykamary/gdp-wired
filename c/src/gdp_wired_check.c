/*
 * gdp_wired_check.c — Standalone Static Native ISO C23 Interchange Certificate Checker CLI.
 *
 * Build with zero external dependencies:
 *   ftlc -O3 c/src/gdp_wired_check.c c/src/gdp_wired_kernel.c -Ic/include -o gdp-wired-check
 *   clang -std=c23 -O3 -Wall -Wextra -Werror c/src/gdp_wired_check.c c/src/gdp_wired_kernel.c -Ic/include -o gdp-wired-check
 *   gcc -std=c23 -O3 -Wall -Wextra -Werror c/src/gdp_wired_check.c c/src/gdp_wired_kernel.c -Ic/include -o gdp-wired-check
 *
 * Usage:
 *   gdp-wired-check [--json] [--sha256] [--bench <iters>] [<file.json>...]
 */

#include "gdp_wired.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static const char *USAGE =
    "usage: gdp-wired-check [--json] [--sha256] [--bench <iters>] [<file.json>...] (- or no args reads stdin)\n";

static double now_ms(void) {
    struct timespec ts;
    if (timespec_get(&ts, TIME_UTC) != TIME_UTC) return 0.0;
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static char *read_stream_all(FILE *fp, size_t *out_len) {
    size_t cap = 4096u, len = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) return NULL;
    for (;;) {
        if (len + 4096u + 1u > cap) {
            size_t ncap = cap * 2u;
            char *nb = (char *)realloc(buf, ncap);
            if (!nb) { free(buf); return NULL; }
            buf = nb;
            cap = ncap;
        }
        size_t n = fread(buf + len, 1u, 4096u, fp);
        len += n;
        if (n < 4096u) {
            if (ferror(fp)) { free(buf); return NULL; }
            break;
        }
    }
    buf[len] = '\0';
    *out_len = len;
    return buf;
}

static char *read_file_all(const char *path, size_t *out_len) {
    if (strcmp(path, "-") == 0) return read_stream_all(stdin, out_len);
    FILE *fp = fopen(path, "rb");
    if (!fp) return NULL;
    char *data = read_stream_all(fp, out_len);
    fclose(fp);
    return data;
}

static void print_json_escaped(const char *s) {
    putchar('"');
    if (s) {
        for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
            unsigned char c = *p;
            switch (c) {
                case '"':  fputs("\\\"", stdout); break;
                case '\\': fputs("\\\\", stdout); break;
                case '\n': fputs("\\n", stdout); break;
                case '\r': fputs("\\r", stdout); break;
                case '\t': fputs("\\t", stdout); break;
                default:
                    if (c < 0x20u) printf("\\u%04x", (unsigned)c);
                    else putchar((int)c);
                    break;
            }
        }
    }
    putchar('"');
}

static void print_report_json(const gdp_report_t *r, bool show_sha) {
    putchar('{');
    if (r->kind) {
        fputs("\"kind\":", stdout);
        print_json_escaped(r->kind);
        putchar(',');
    }
    printf("\"accepted\":%s,\"claims\":[", r->accepted ? "true" : "false");
    for (size_t i = 0; i < r->n_claims; i++) {
        if (i > 0) putchar(',');
        fputs("{\"name\":", stdout);
        print_json_escaped(r->claims[i].name);
        printf(",\"accepted\":%s", r->claims[i].accepted ? "true" : "false");
        if (r->claims[i].why) {
            fputs(",\"why\":", stdout);
            print_json_escaped(r->claims[i].why);
        }
        putchar('}');
    }
    putchar(']');
    if (r->malformed) {
        fputs(",\"malformed\":", stdout);
        print_json_escaped(r->malformed);
    }
    if (show_sha && r->sha256[0]) {
        fputs(",\"sha256\":", stdout);
        print_json_escaped(r->sha256);
    }
    putchar('}');
}

int main(int argc, char **argv) {
    bool json_out = false;
    bool show_sha = false;
    unsigned bench_iters = 0;
    const char **files = (const char **)malloc((size_t)(argc + 1) * sizeof(const char *));
    if (!files) return 2;
    size_t n_files = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0) {
            json_out = true;
        } else if (strcmp(argv[i], "--sha256") == 0) {
            show_sha = true;
        } else if (strcmp(argv[i], "--bench") == 0) {
            if (i + 1 >= argc) {
                fputs(USAGE, stderr);
                free(files);
                return 2;
            }
            long it = strtol(argv[++i], NULL, 10);
            if (it <= 0 || it > 1000000L) {
                fputs(USAGE, stderr);
                free(files);
                return 2;
            }
            bench_iters = (unsigned)it;
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            fputs(USAGE, stderr);
            free(files);
            return 0;
        } else if (strncmp(argv[i], "--", 2) == 0) {
            fputs(USAGE, stderr);
            free(files);
            return 2;
        } else {
            files[n_files++] = argv[i];
        }
    }
    if (n_files == 0) files[n_files++] = "-";

    bool all_accepted = true;
    if (json_out && n_files > 1u) putchar('[');

    for (size_t fi = 0; fi < n_files; fi++) {
        const char *path = files[fi];
        size_t len = 0;
        char *buf = read_file_all(path, &len);

        gdp_arena_t arena;
        gdp_arena_init_heap(&arena, GDP_DEFAULT_ARENA_LIMIT);
        gdp_report_t rep;
        memset(&rep, 0, sizeof(rep));

        double elapsed_ms = 0.0;
        if (!buf) {
            rep.accepted = false;
            rep.malformed = "failed to read input file";
        } else if (bench_iters > 0) {
            double t0 = now_ms();
            for (unsigned b = 0; b < bench_iters; b++) {
                gdp_arena_reset(&arena);
                gdp_check_interchange_json(buf, len, &arena, &rep);
            }
            elapsed_ms = (now_ms() - t0) / (double)bench_iters;
        } else {
            gdp_check_interchange_json(buf, len, &arena, &rep);
        }

        if (!rep.accepted) all_accepted = false;

        if (json_out) {
            if (fi > 0) putchar(',');
            if (n_files > 1u) {
                fputs("{\"file\":", stdout);
                print_json_escaped(path);
                fputs(",\"report\":", stdout);
                print_report_json(&rep, show_sha);
                putchar('}');
            } else {
                print_report_json(&rep, show_sha);
            }
        } else {
            printf("%s: %s", path, rep.accepted ? "accepted" : "refused");
            if (rep.kind) printf(" (%s, by %s)", rep.kind, gdp_decided_by(rep.kind));
            if (rep.malformed) printf(": %s", rep.malformed);
            if (show_sha && rep.sha256[0]) printf(" [sha256:%s]", rep.sha256);
            if (bench_iters > 0) printf(" [avg %.3f ms over %u iters]", elapsed_ms, bench_iters);
            putchar('\n');
            for (size_t ci = 0; ci < rep.n_claims; ci++) {
                printf("  %s  %s", rep.claims[ci].accepted ? "accepted" : "refused ", rep.claims[ci].name);
                if (rep.claims[ci].why) printf(": %s", rep.claims[ci].why);
                putchar('\n');
            }
        }

        gdp_arena_destroy(&arena);
        free(buf);
    }

    if (json_out) {
        if (n_files > 1u) putchar(']');
        putchar('\n');
    }

    free(files);
    return all_accepted ? 0 : 1;
}
