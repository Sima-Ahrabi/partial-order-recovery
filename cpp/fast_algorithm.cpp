// Algorithm 3.2: recovery of a series-parallel order from complete sequences.
//
// For a block B of tasks, with all sequences restricted to B:
//   1. If the first k tasks are the same set in all sequences, cut there (series composition) and continue
//      with the pieces.
//   2. Otherwise compute the weight of every pair with x before y in all sequences. Add the edges in
//      decreasing order of weight, all edges of equal weight together. A partition is accepted if every group
//      with at least two tasks has a series cut. Take the accepted partition with the fewest groups, but with
//      at least two (parallel composition), and continue with the groups.
//
// Weights are compared exactly: every weight of a block with m tasks is multiplied by N(N-1)binom(2m,m), so
// only whole numbers occur. The program accepts 1 to 41 tasks and 2 to 1000000 sequences.
//
// Usage:  ./fast_algorithm N repetitions seed < ../data/two_chains.txt
// Output: samples, samples with a correct result of Algorithm 3.2, samples with a correct intersection order
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> V;
typedef mt19937_64 G;
struct T {
  int kind = 0, id = 0;
  vector<T> c;
  int size() const {
    if (!kind)
      return 1;
    int s = 0;
    for (auto& x : c)
      s += x.size();
    return s;
  }
};
static void label(T& t, int& k) {
  if (!t.kind)
    t.id = k++;
  else
    for (auto& c : t.c)
      label(c, k);
}
static void randomize(T& t, const V& n) {
  if (!t.kind)
    t.id = n[t.id];
  else
    for (auto& c : t.c)
      randomize(c, n);
}
static void sample(const T& t, V& out, G& g) {
  if (!t.kind) {
    out.push_back(t.id);
    return;
  }
  if (t.kind == 1) {
    for (auto& c : t.c)
      sample(c, out, g);
    return;
  }
  V w;
  vector<V> p;
  for (size_t i = 0; i < t.c.size(); i++) {
    p.emplace_back();
    sample(t.c[i], p.back(), g);
    w.insert(w.end(), p.back().size(), i);
  }
  shuffle(w.begin(), w.end(), g);
  V q(p.size(), 0);
  for (int i : w)
    out.push_back(p[i][q[i]++]);
}
static void rel(const T& t, vector<char>& R, int n, V& el) {
  if (!t.kind) {
    el.push_back(t.id);
    return;
  }
  vector<V> p;
  for (auto& c : t.c) {
    p.emplace_back();
    rel(c, R, n, p.back());
  }
  if (t.kind == 1)
    for (size_t i = 0; i < p.size(); i++)
      for (size_t j = i + 1; j < p.size(); j++)
        for (int a : p[i])
          for (int b : p[j])
            R[a * n + b] = 1;
  for (auto& v : p)
    el.insert(el.end(), v.begin(), v.end());
}
static T parse(const string& s, size_t& i) {
  T t;
  if (s[i] == 'x') {
    i++;
    return t;
  }
  t.kind = s.compare(i, 4, "SEQ(") == 0 ? 1 : 2;
  i += 4;
  while (s[i] != ')') {
    if (s[i] == ' ')
      i++;
    t.c.push_back(parse(s, i));
  }
  i++;
  return t;
}
// Signed 128-bit math. For m<=41, choose(2*m,m)<2^82. For N<=10^6,
// every entry and every partial sum is bounded by N^2*2^82 < 2^122.
// The table gives the numerator of h_m(r,s) over choose(2*m,m).
using W = __int128;
static vector<W> makeH(int m) {
  W b[83][83] = {};
  for (int i = 0; i <= 2 * m; ++i) {
    b[i][0] = b[i][i] = 1;
    for (int j = 1; j < i; ++j)
      b[i][j] = b[i - 1][j - 1] + b[i - 1][j];
  }
  vector<W> h(m * m);
  for (int s = 1; s <= m; ++s) {
    W numerator = 0;
    for (int k = 0; k < m; ++k) {
      numerator += b[k + s - 1][k] * b[2 * m - k - s][m - s];
      h[k * m + s - 1] = numerator;
    }
  }
  return h;
}
typedef map<int, vector<W>> Cache;
static void solve(const vector<V>& S, int n, Cache& C, vector<char>& R) {
  if (n < 1 || n > 41 || S.size() < 2 || S.size() > 1000000) {
    cerr << "This exact implementation requires 1..41 tasks and 2..1000000 runs." << endl;
    exit(2);
  }
  int N = S.size(), m = S[0].size();
  if (m == 1)
    return;
  V loc(n, -1);
  for (int i = 0; i < m; i++)
    loc[S[0][i]] = i;
  vector<int> rk((size_t)N * m);
  V mx(m, 0);
  for (int s = 0; s < N; s++)
    for (int i = 0; i < m; i++) {
      int x = loc[S[s][i]];
      rk[(size_t)s * m + x] = i;
      mx[x] = max(mx[x], i);
    }
  auto split = [&](const V& pt, int k) {
    vector<vector<V>> U(k, vector<V>(N));
    for (int s = 0; s < N; s++)
      for (int x : S[s])
        U[pt[loc[x]]][s].push_back(x);
    return U;
  };
  V part(m, 0);
  int parts = 0, cur = 0;
  for (int i = 0; i < m; i++) {
    part[i] = parts;
    cur = max(cur, mx[i]);
    if (cur == i)
      parts++;
  }
  if (parts > 1) {
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++)
        if (part[i] < part[j])
          R[S[0][i] * n + S[0][j]] = 1;
    auto U = split(part, parts);
    for (auto& u : U)
      solve(u, n, C, R);
    return;
  }
  auto& h = C[m];
  if (h.empty())
    h = makeH(m);
  vector<char> always(m * m, 1);
  vector<W> cnt(m * m, 0), A(m * m, 0);
  for (int s = 0; s < N; s++) {
    const int* r = &rk[(size_t)s * m];
    for (int x = 0; x < m; x++) {
      cnt[x * m + r[x]]++;
      char* a = &always[x * m];
      int rx = r[x];
      for (int y = x + 1; y < m; y++)
        a[y] &= (rx < r[y]);
    }
  }
  for (int x = 0; x < m; x++)
    for (int i = 0; i < m; i++)
      if (cnt[x * m + i]) {
        W c = cnt[x * m + i];
        const W* q = &h[i * m];
        W* a = &A[x * m];
        for (int j = 0; j < m; j++)
          a[j] += c * q[j];
      }
  vector<pair<W, pair<int, int>>> E;
  for (int x = 0; x < m; x++)
    for (int y = x + 1; y < m; y++)
      if (always[x * m + y]) {
        W f = 0;
        for (int j = 0; j < m; j++)
          f += A[x * m + j] * cnt[y * m + j];
        for (int s = 0; s < N; s++)
          f -= h[rk[(size_t)s * m + x] * m + rk[(size_t)s * m + y]];
        E.push_back({f, {x, y}});
      }
  sort(E.begin(), E.end(),
       [](auto& a, auto& b) { return a.first > b.first || (a.first == b.first && a.second < b.second); });
  // merge groups from the finest to the coarsest partition; remember the coarsest accepted one
  V p(m);
  iota(p.begin(), p.end(), 0);
  auto find = [&](int x) {
    while (p[x] != x)
      x = p[x] = p[p[x]];
    return x;
  };
  vector<V> mem(m);
  for (int i = 0; i < m; i++)
    mem[i] = {i};
  auto hasCut = [&](const V& c) {
    int k = c.size();
    if (k == 1)
      return true;
    vector<char> in(m, 0);
    for (int x : c)
      in[x] = 1;
    V id(m, -1);
    int z = 0;
    for (int x = 0; x < m; x++)
      if (in[x])
        id[x] = z++;
    V mxr(k, 0);
    V byrank(m, -1);
    for (int s = 0; s < N; s++) {
      const int* r = &rk[(size_t)s * m];
      for (int x : c)
        byrank[r[x]] = x;
      int j = 0;
      for (int i = 0; i < m; i++)
        if (byrank[i] >= 0) {
          mxr[id[byrank[i]]] = max(mxr[id[byrank[i]]], j);
          j++;
          byrank[i] = -1;
        }
    }
    int cu = 0, j = 0;
    for (int x = 0; x < m; x++)
      if (in[x]) {
        cu = max(cu, mxr[id[x]]);
        if (cu == j && j < k - 1)
          return true;
        j++;
      }
    return false;
  };
  vector<char> good(m, 1);
  int bad = 0, k = m;
  V best(m);
  iota(best.begin(), best.end(), 0);
  int bestk = m;
  for (size_t e = 0; e < E.size();) {
    W v = E[e].first;
    bool ch = false;
    while (e < E.size() && E[e].first == v) {
      int a = find(E[e].second.first), b = find(E[e].second.second);
      e++;
      if (a == b)
        continue;
      if (mem[a].size() < mem[b].size())
        swap(a, b);
      bad -= !good[a];
      bad -= !good[b];
      p[b] = a;
      mem[a].insert(mem[a].end(), mem[b].begin(), mem[b].end());
      mem[b].clear();
      k--;
      good[a] = k > 1 || e < E.size() ? hasCut(mem[a]) : 0;
      bad += !good[a];
      ch = true;
    }
    if (k == 1)
      break;
    if (ch && !bad) {
      for (int x = 0; x < m; x++)
        best[x] = find(x);
      bestk = k;
    }
  }
  V num(m, -1), pt(m);
  int z = 0;
  for (int x = 0; x < m; x++) {
    int r = best[x];
    if (num[r] < 0)
      num[r] = z++;
    pt[x] = num[r];
  }
  (void)bestk;
  auto U = split(pt, z);
  for (auto& u : U)
    solve(u, n, C, R);
}
#ifndef RECOVERY_LIBRARY
int main(int ac, char** av) {
  int N = atoi(av[1]), reps = atoi(av[2]);
  long seed = atol(av[3]);
  vector<T> sh;
  string s;
  while (getline(cin, s))
    if (!s.empty()) {
      size_t i = 0;
      sh.push_back(parse(s, i));
    }
  int R = sh.size() * reps;
  long ok = 0, okI = 0;
#pragma omp parallel for schedule(dynamic) reduction(+ : ok, okI)
  for (int r = 0; r < R; r++) {
    T t = sh[r / reps];
    int n = t.size(), k = 0;
    label(t, k);
    G g(1000003ULL * seed + r);
    G ng(0xC0739D1512ULL + 1000003ULL * seed + r);
    V names(n);
    iota(names.begin(), names.end(), 0);
    shuffle(names.begin(), names.end(), ng);
    randomize(t, names);
    vector<V> S(N);
    for (auto& x : S)
      sample(t, x, g);
    vector<char> P(n * n, 0), Q(n * n, 0);
    V el;
    rel(t, P, n, el);
    Cache C;
    solve(S, n, C, Q);
    ok += P == Q;
    vector<char> I(n * n, 1);
    for (auto& x : S)
      for (int i = 0; i < n; i++)
        for (int j = 0; j <= i; j++)
          I[x[i] * n + x[j]] = 0;
    okI += I == P;
  }
  printf("%d,%ld,%ld\n", R, ok, okI);
}
#endif
