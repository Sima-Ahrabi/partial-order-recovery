// Genome workflow: recover an order from N runs and use it to check new valid runs. A valid run is rejected
// if it violates a recovered dependency. The program also counts false and missing dependencies. Usage:
// ./false_alarms repetitions N1 N2 ... < ../data/genome_order.txt
#define RECOVERY_LIBRARY
#include "fast_algorithm.cpp"
static T build(int n, const vector<vector<char>>& lt, const V& S) {
  T t;
  t.id = S[0];
  if (S.size() == 1)
    return t;
  for (int mode : {2, 1}) {
    vector<V> P;
    vector<char> u(S.size(), 0);
    for (size_t s = 0; s < S.size(); s++)
      if (!u[s]) {
        V c{S[s]};
        u[s] = 1;
        for (size_t i = 0; i < c.size(); i++)
          for (size_t j = 0; j < S.size(); j++)
            if (!u[j] && ((lt[c[i]][S[j]] || lt[S[j]][c[i]]) == (mode == 2))) {
              u[j] = 1;
              c.push_back(S[j]);
            }
        P.push_back(c);
      }
    if (P.size() > 1) {
      if (mode == 1)
        sort(P.begin(), P.end(), [&](const V& a, const V& b) { return lt[a[0]][b[0]]; });
      t.kind = mode;
      for (auto& p : P)
        t.c.push_back(build(n, lt, p));
      return t;
    }
  }
  exit(3);
}
static void sched(int n, const vector<vector<char>>& lt, int rule, G& g, V& o) {
  V in(n, 0), pr(n);
  iota(pr.begin(), pr.end(), 0);
  shuffle(pr.begin(), pr.end(), g);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      in[j] += lt[i][j];
  vector<char> d(n, 0);
  while ((int)o.size() < n) {
    int b = -1, c = 0;
    for (int i = 0; i < n; i++)
      if (!d[i] && !in[i]) {
        if (rule == 2) {
          if (b < 0 || pr[i] > pr[b])
            b = i;
        } else if (uniform_int_distribution<int>(0, c++)(g) == 0)
          b = i;
      }
    d[b] = 1;
    o.push_back(b);
    for (int j = 0; j < n; j++)
      in[j] -= lt[b][j];
  }
}
int main(int ac, char** av) {  // input: n, then the predecessor lists
  int n;
  cin >> n;
  vector<vector<char>> lt(n, vector<char>(n, 0));
  for (int i = 0; i < n; i++) {
    int k;
    cin >> k;
    while (k--) {
      int j;
      cin >> j;
      lt[j][i] = 1;
    }
  }
  V all(n);
  iota(all.begin(), all.end(), 0);
  T t = build(n, lt, all);
  int R = atoi(av[1]);
  vector<char> P(n * n, 0);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      P[i * n + j] = lt[i][j];
  const char* nm[3] = {"uniform", "step", "priority"};
  puts(
      "learned_from,method,N,repetitions,false_alarms_new_step,false_alarms_new_priority,false_alarms_new_"
      "uniform,false_relations,repetitions_with_missing_relation,exact");
  for (int a = 2; a < ac; a++)
    for (int rule = 0; rule < 3; rule++) {
      int N = atoi(av[a]);
      const int M = 100;
      double fa[2][3] = {}, fr[2] = {};
      long ms[2] = {}, ex[2] = {};
#pragma omp parallel for schedule(dynamic) reduction(+ : fa[ : 2][ : 3], fr[ : 2], ms[ : 2], ex[ : 2])
      for (int r = 0; r < R; r++) {
        G g(515151ull * r + rule * 31 + 7 * N);
        vector<V> S(N);
        for (auto& x : S) {
          if (!rule)
            sample(t, x, g);
          else
            sched(n, lt, rule, g, x);
        }
        vector<char> L[2] = {vector<char>(n * n, 0), vector<char>(n * n, 1)};
        Cache C;
        solve(S, n, C, L[0]);
        for (auto& x : S)
          for (int i = 0; i < n; i++)
            for (int j = 0; j <= i; j++)
              L[1][x[i] * n + x[j]] = 0;
        for (int m = 0; m < 2; m++) {
          long f = 0;
          bool mis = false;
          for (int i = 0; i < n * n; i++) {
            f += L[m][i] && !P[i];
            mis |= P[i] && !L[m][i];
          }
          fr[m] += f;
          ms[m] += mis;
          ex[m] += L[m] == P;
        }
        for (int q = 0; q < 3; q++)
          for (int k = 0; k < M; k++) {
            V x;
            if (!q)
              sample(t, x, g);
            else
              sched(n, lt, q, g, x);
            for (int m = 0; m < 2; m++) {
              bool bad = false;
              for (int i = 0; i < n && !bad; i++)
                for (int j = 0; j < i; j++)
                  if (L[m][x[i] * n + x[j]]) {
                    bad = true;
                    break;
                  }
              fa[m][q] += bad;
            }
          }
      }
      for (int m = 0; m < 2; m++)
        printf("%s,%s,%d,%d,%.4f,%.4f,%.4f,%.2f,%ld,%ld\n", nm[rule], m ? "intersection" : "algorithm", N, R,
               fa[m][1] / R / M, fa[m][2] / R / M, fa[m][0] / R / M, fr[m] / R, ms[m], ex[m]);
      fflush(stdout);
    }
}
