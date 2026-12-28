// Success rate of Algorithm 3.2 and of the intersection order against the number of runs, for a
// series-parallel order that is read from a file. Rules: uniform, step, priority. Both methods use the same
// samples. Usage: ./genome_curves repetitions N1 N2 ... < ../data/genome_order.txt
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
  vector<char> P(n * n, 0);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      P[i * n + j] = lt[i][j];
  int R = atoi(av[1]);
  puts("rule,N,runs,algorithm_correct,intersection_correct");
  for (int a = 2; a < ac; a++)
    for (int rule = 0; rule < 3; rule++) {
      int N = atoi(av[a]);
      long ok = 0, okI = 0;
#pragma omp parallel for schedule(dynamic) reduction(+ : ok, okI)
      for (int r = 0; r < R; r++) {
        G g(99991ull * r + rule * 31 + 7 * N);
        V nm(n);
        iota(nm.begin(), nm.end(), 0);
        vector<V> S(N);
        for (auto& x : S) {
          if (!rule)
            sample(t, x, g);
          else
            sched(n, lt, rule, g, x);
        }
        vector<char> Q(n * n, 0), I(n * n, 1);
        Cache C;
        solve(S, n, C, Q);
        ok += Q == P;
        for (auto& x : S)
          for (int i = 0; i < n; i++)
            for (int j = 0; j <= i; j++)
              I[x[i] * n + x[j]] = 0;
        okI += I == P;
      }
      printf("%s,%d,%d,%ld,%ld\n", rule == 0 ? "uniform" : rule == 1 ? "step" : "priority", N, R, ok, okI);
      fflush(stdout);
    }
}
