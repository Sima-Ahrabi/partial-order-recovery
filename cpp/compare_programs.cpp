// Compares fast_algorithm.cpp with the separate exact program equivalence.cpp, sample by sample: the 811267
// samples of equivalence.cpp and 100000 further random samples with 9 to 30 sequences.
// Usage: ./compare_programs
#define RECOVERY_LIBRARY
#include "fast_algorithm.cpp"
#include <set>
#include <omp.h>
namespace exact {
#define main exact_main
#include "equivalence.cpp"
#undef main
}  // namespace exact
struct K {
  long n = 0, c = 0;
};
static void one(const vector<V>& S, K& k) {
  int n = S[0].size();
  exact::M D(n, vector<char>(n, 0));
  exact::solve(S, D);
  vector<char> E(n * n), B(n * n, 0);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      E[i * n + j] = D[i][j];
  thread_local Cache c2;
  ::solve(S, n, c2, B);
  k.n++;
  k.c += B != E;
}
int main() {
  using exact::bin;
  for (int i = 0; i < 40; i++) {
    bin[i][0] = 1;
    for (int j = 1; j <= i; j++)
      bin[i][j] = bin[i - 1][j - 1] + (j < i ? bin[i - 1][j] : 0);
  }
  int todo[][2] = {{3, 2}, {3, 3}, {3, 4}, {4, 2}, {4, 3}, {4, 4}, {5, 2},
                   {5, 3}, {5, 4}, {6, 2}, {6, 3}, {7, 2}, {8, 2}};
  for (auto& q : todo) {
    int n = q[0], N = q[1];
    vector<V> L;
    V p(n);
    iota(p.begin(), p.end(), 0);
    do
      L.push_back(p);
    while (next_permutation(p.begin(), p.end()));
    int Z = L.size();
    long a1 = 0, a3 = 0;
#pragma omp parallel for schedule(dynamic, 16) reduction(+ : a1, a3)
    for (int a = 0; a < Z; a++) {
      K k;
      if (N == 2)
        one({L[0], L[a]}, k);
      else
        for (int b = a; b < Z; b++) {
          if (N == 3)
            one({L[0], L[a], L[b]}, k);
          else
            for (int d = b; d < Z; d++)
              one({L[0], L[a], L[b], L[d]}, k);
        }
      a1 += k.n;
      a3 += k.c;
    }
    printf("all samples, %d tasks, %d sequences: %ld samples, different answers %ld\n", n, N, a1, a3);
    fflush(stdout);
  }
  for (int big = 0; big < 2; big++) {
    long a1 = 0, a3 = 0;
#pragma omp parallel for schedule(dynamic, 64) reduction(+ : a1, a3)
    for (int r = 0; r < (big ? 100000 : 200000); r++) {
      mt19937_64 g((big ? 89000000 : 77000000) + r);
      int n = 6 + g() % 7, N = big ? 9 + g() % 22 : 2 + g() % 7;
      V nm(n);
      iota(nm.begin(), nm.end(), 0);
      shuffle(nm.begin(), nm.end(), g);
      vector<vector<char>> P(n, vector<char>(n, 0));
      int den = g() % 4;
      for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
          if (den && (int)(g() % 10) < den)
            P[nm[i]][nm[j]] = 1;
      vector<V> S;
      for (int i = 0; i < N; i++) {
        V s;
        vector<char> u(n, 0);
        while ((int)s.size() < n) {
          V a;
          for (int x = 0; x < n; x++)
            if (!u[x]) {
              bool ok = true;
              for (int y = 0; y < n; y++)
                if (!u[y] && P[y][x])
                  ok = false;
              if (ok)
                a.push_back(x);
            }
          int x = a[g() % a.size()];
          u[x] = 1;
          s.push_back(x);
        }
        S.push_back(s);
      }
      K k;
      one(S, k);
      a1 += k.n;
      a3 += k.c;
    }
    printf("random samples, 6 to 12 tasks, %s sequences: %ld samples, different answers %ld\n",
           big ? "9 to 30" : "2 to 8", a1, a3);
    fflush(stdout);
  }
}
