// Section 5.3: two parallel chains with A and B tasks. Counts the samples in which the whole block has an
// accidental series cut, and compares them with the samples in which Algorithm 3.2 fails.
// Usage: ./why_cut A B N samples [seed] [rule: 0 uniform, 1 step-by-step, 2 random priorities]
#define RECOVERY_LIBRARY
#include "fast_algorithm.cpp"
int main(int ac, char** av) {
  int A = atoi(av[1]), B = atoi(av[2]), N = atoi(av[3]), R = atoi(av[4]), m = A + B;
  unsigned long long seed = ac > 5 ? atoll(av[5]) : 555000011ull;
  int only = ac > 6 ? atoi(av[6]) : -1;
  vector<char> P(m * m, 0);
  for (int i = 0; i < m; i++)
    for (int j = i + 1; j < m; j++)
      P[i * m + j] = (i < A) == (j < A);
  const char* name[] = {"uniform", "step-by-step", "random priorities"};
  for (int rule = 0; rule < 3; rule++) {
    if (only >= 0 && rule != only)
      continue;
    long cut = 0, last = 0, ok = 0, okcut = 0;
#pragma omp parallel for schedule(dynamic, 16) reduction(+ : cut, last, ok, okcut)
    for (int r = 0; r < R; r++) {
      G g(seed * r + rule);
      vector<V> S(N);
      vector<V> c(N, V(m + 1, 0));
      for (int s = 0; s < N; s++) {
        int i = 0, j = 0;
        V pr(m);
        iota(pr.begin(), pr.end(), 0);
        if (rule == 2)
          shuffle(pr.begin(), pr.end(), g);
        while (i < A || j < B) {
          bool a;
          if (i == A)
            a = false;
          else if (j == B)
            a = true;
          else if (rule == 0)
            a = uniform_int_distribution<int>(0, A - i + B - j - 1)(g) < A - i;
          else if (rule == 1)
            a = g() >> 63;
          else
            a = pr[i] > pr[A + j];
          S[s].push_back(a ? i++ : A + j++);
          c[s][i + j] = i;
        }
      }
      bool any = false, l = true;
      for (int k = 1; k < m; k++) {
        bool e = true;
        for (int s = 1; s < N; s++)
          e &= c[s][k] == c[0][k];
        any |= e;
      }
      for (int s = 0; s < N; s++)
        l &= S[s][m - 1] == m - 1;
      vector<char> Q(m * m, 0);
      Cache C;
      solve(S, m, C, Q);
      bool o = Q == P;
      cut += any;
      last += l;
      ok += o;
      okcut += any && o;
    }
    printf(
        "chains %d and %d, N=%d, %s: samples %d, correct %ld, with an accidental series cut %ld (last task "
        "of the second chain always last: %ld), correct although there is a cut %ld, wrong without a cut "
        "%ld\n",
        A, B, N, name[rule], R, ok, cut, last, okcut, R - ok - (cut - okcut));
    fflush(stdout);
  }
}
