/* Exhaustive and sampled miss counts of four-colorings, for paper/36-graph-moment.md.

   A coloring gives each vertex a color in {0,1,2,3}; it misses a graph when no edge has two distinct
   nonzero colors. The number of missing colorings is the sum over vertex sets S (the nonzero vertices)
   of 3^(number of connected components of the induced graph on S).

   Usage:
     graph_miss all N        for every graph on N <= 8 vertices, print per edge count e the largest
                             miss count, and the largest over graphs that are not stars
                             (a star: e >= 1 and one vertex meets every edge)
     graph_miss sample N K SEED
                             K pseudo-random graphs on N <= 16 vertices, with edge densities spread
                             over (0,1); print "e star miss" per graph
   Build: cc -O2 -fopenmp -o graph_miss graph_miss.c */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t pow3[17];

static int components(const uint32_t *adj, uint32_t set) {
    int c = 0;
    while (set) {
        uint32_t reach = set & (~set + 1), grow = reach;
        while (grow) {
            uint32_t next = 0, g = grow;
            while (g) {
                int v = __builtin_ctz(g);
                g &= g - 1;
                next |= adj[v];
            }
            next &= set & ~reach;
            reach |= next;
            grow = next;
        }
        set &= ~reach;
        c++;
    }
    return c;
}

static uint64_t miss(const uint32_t *adj, int n) {
    uint64_t total = 0;
    for (uint32_t s = 0; s < (1u << n); s++) total += pow3[components(adj, s)];
    return total;
}

static int is_star(const uint32_t *adj, int n, int e) {
    if (e == 0) return 0;
    for (int v = 0; v < n; v++)
        if (__builtin_popcount(adj[v]) == e) return 1;
    return 0;
}

int main(int argc, char **argv) {
    pow3[0] = 1;
    for (int i = 1; i <= 16; i++) pow3[i] = 3 * pow3[i - 1];
    if (argc >= 3 && !strcmp(argv[1], "all")) {
        int n = atoi(argv[2]);
        if (n < 1 || n > 8) return 1;
        int m = n * (n - 1) / 2;
        int eu[28], ev[28], k = 0;
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++) eu[k] = a, ev[k] = b, k++;
        uint64_t best[29] = {0}, best_ns[29] = {0};
#pragma omp parallel
        {
            uint64_t lb[29] = {0}, lbn[29] = {0};
#pragma omp for schedule(dynamic, 4096)
            for (long g = 0; g < (1L << m); g++) {
                uint32_t adj[16] = {0};
                int e = __builtin_popcountl(g);
                for (int i = 0; i < m; i++)
                    if (g >> i & 1) adj[eu[i]] |= 1u << ev[i], adj[ev[i]] |= 1u << eu[i];
                uint64_t x = miss(adj, n);
                if (x > lb[e]) lb[e] = x;
                if (!is_star(adj, n, e) && x > lbn[e]) lbn[e] = x;
            }
#pragma omp critical
            for (int e = 0; e <= m; e++) {
                if (lb[e] > best[e]) best[e] = lb[e];
                if (lbn[e] > best_ns[e]) best_ns[e] = lbn[e];
            }
        }
        for (int e = 0; e <= m; e++) printf("%d %llu %llu\n", e, (unsigned long long)best[e], (unsigned long long)best_ns[e]);
        return 0;
    }
    if (argc >= 5 && !strcmp(argv[1], "sample")) {
        int n = atoi(argv[2]);
        long count = atol(argv[3]);
        uint64_t state = strtoull(argv[4], 0, 10) * 2654435761u + 1;
        if (n < 2 || n > 16) return 1;
        for (long t = 0; t < count; t++) {
            uint32_t adj[16] = {0};
            int e = 0;
            /* density in (0,1), then each edge independently; the low densities dominate. */
            state = state * 6364136223846793005ULL + 1442695040888963407ULL;
            double dens = (double)((state >> 11) % 1000000) / 1000000.0;
            dens = dens * dens * dens;
            for (int a = 0; a < n; a++)
                for (int b = a + 1; b < n; b++) {
                    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
                    if ((double)((state >> 11) % 1000000) / 1000000.0 < dens)
                        adj[a] |= 1u << b, adj[b] |= 1u << a, e++;
                }
            printf("%d %d %llu\n", e, is_star(adj, n, e), (unsigned long long)miss(adj, n));
        }
        return 0;
    }
    return 1;
}
