// Genome workflow, intersection order. Only the nine parallel chains of four tasks matter: for every ordered
// pair (A,B) of chains, one run must show all of A before the first task of B.
// Rules: 0 uniform, 1 step-by-step, 2 random priorities.
// Usage: ./genome_thresholds repetitions rule N1 N2 ...
#include <cstdio>
#include <cstdlib>
#include <random>
#include <algorithm>
#include <numeric>
typedef std::mt19937_64 G;
int main(int ac, char** av) {
  long R = atol(av[1]);
  int rule = atoi(av[2]);
  for (int a = 3; a < ac; a++) {
    int N = atoi(av[a]);
    long ok = 0;
#pragma omp parallel for schedule(static) reduction(+ : ok)
    for (long r = 0; r < R; r++) {
      G g(1000003ull * r + 17 * N + rule);
      unsigned need[9];
      for (int c = 0; c < 9; c++)
        need[c] = 511u ^ (1u << c);  // need[c]: chains B that must still be seen after all of c
      int left = 72;
      for (int i = 0; i < N && left; i++) {
        int w[36], k[9] = {0};
        if (rule == 0) {
          for (int j = 0; j < 36; j++)
            w[j] = j / 4;
          for (int j = 35; j > 0; j--)
            std::swap(w[j], w[g() % (j + 1)]);
        } else if (rule == 1) {
          int av2[9], m = 9;
          std::iota(av2, av2 + 9, 0);
          int q[9] = {0};
          for (int j = 0; j < 36; j++) {
            int z = g() % m, c = av2[z];
            w[j] = c;
            if (++q[c] == 4)
              av2[z] = av2[--m];
          }
        } else {
          int p[36];
          std::iota(p, p + 36, 0);
          for (int j = 35; j > 0; j--)
            std::swap(p[j], p[g() % (j + 1)]);
          int q[9] = {0};
          for (int j = 0; j < 36; j++) {
            int b = -1;
            for (int c = 0; c < 9; c++)
              if (q[c] < 4 && (b < 0 || p[4 * c + q[c]] > p[4 * b + q[b]]))
                b = c;
            w[j] = b;
            q[b]++;
          }
        }
        unsigned notstarted = 511;
        for (int j = 0; j < 36; j++) {
          int c = w[j];
          notstarted &= ~(1u << c);
          if (++k[c] == 4) {
            unsigned x = need[c] & notstarted;
            left -= __builtin_popcount(x);
            need[c] &= ~x;
          }
        }
      }
      ok += !left;
    }
    printf("rule %d, N=%d: exact in %ld of %ld = %.4f\n", rule, N, ok, R, (double)ok / R);
    fflush(stdout);
  }
}
