// Test of Proposition 4.3. Let I be the intersection order of N >= 2 sequences and A the result of
// Algorithm 3.2. Then A is contained in I, and A = I exactly when I is series-parallel.
// This program follows the text of Algorithm 3.2 directly, uses exact whole-number weights and shares no code
// with the other programs. First come complete lists of small samples (the first sequence is fixed, which is
// no restriction up to renaming the tasks), then random samples of larger size. Usage: ./equivalence
#include <cstdio>
#include <vector>
#include <algorithm>
#include <numeric>
#include <random>
#include <set>
#include <omp.h>
using namespace std;
typedef long long ll;
typedef vector<int> V;
typedef vector<V> VV;
typedef vector<vector<char>> M;
ll bin[40][40];
ll h(int m, int r, int s) {
  ll z = 0;
  for (int k = 0; k < r; k++)
    if (2 * m - k - s >= m - s && m - k >= 0)
      z += bin[k + s - 1][k] * bin[2 * m - k - s][m - s];
  return z;
}  // times binom(2m,m)
VV restrict_(const VV& S, const set<int>& B) {
  VV R;
  for (auto& s : S) {
    V t;
    for (int x : s)
      if (B.count(x))
        t.push_back(x);
    R.push_back(t);
  }
  return R;
}
V cuts(const VV& S) {
  V c;
  int m = S[0].size();
  for (int k = 1; k < m; k++) {
    set<int> a(S[0].begin(), S[0].begin() + k);
    bool ok = true;
    for (auto& s : S)
      if (set<int>(s.begin(), s.begin() + k) != a) {
        ok = false;
        break;
      }
    if (ok)
      c.push_back(k);
  }
  return c;
}
void solve(const VV& S, M& D) {
  int m = S[0].size();
  if (m == 1)
    return;
  V c = cuts(S);
  if (!c.empty()) {
    c.push_back(m);
    int a = 0;
    vector<set<int>> P;
    for (int e : c) {
      P.emplace_back(S[0].begin() + a, S[0].begin() + e);
      a = e;
    }
    for (size_t i = 0; i < P.size(); i++)
      for (size_t j = i + 1; j < P.size(); j++)
        for (int x : P[i])
          for (int y : P[j])
            D[x][y] = 1;
    for (auto& p : P)
      solve(restrict_(S, p), D);
    return;
  }
  int N = S.size(), n = D.size();
  VV pos(N, V(n, 0));
  for (int i = 0; i < N; i++)
    for (int k = 0; k < m; k++)
      pos[i][S[i][k]] = k + 1;
  vector<pair<ll, pair<int, int>>> E;
  set<ll> W;
  for (int x : S[0])
    for (int y : S[0])
      if (x != y) {
        bool all = true;
        for (int i = 0; i < N; i++)
          all &= pos[i][x] < pos[i][y];
        if (!all)
          continue;
        ll w = 0;
        for (int i = 0; i < N; i++)
          for (int j = 0; j < N; j++)
            if (i != j)
              w += h(m, pos[i][x], pos[j][y]);
        E.push_back({w, {x, y}});
        W.insert(w);
      }
  vector<set<int>> best;
  auto test = [&](ll t, bool none) {
    vector<set<int>> G;
    for (int x : S[0])
      G.push_back({x});
    if (!none)
      for (auto& e : E)
        if (e.first >= t) {
          int a = -1, b = -1;
          for (size_t g = 0; g < G.size(); g++) {
            if (G[g].count(e.second.first))
              a = g;
            if (G[g].count(e.second.second))
              b = g;
          }
          if (a != b) {
            G[a].insert(G[b].begin(), G[b].end());
            G.erase(G.begin() + b);
          }
        }
    if (G.size() < 2)
      return;
    for (auto& g : G)
      if (g.size() > 1 && cuts(restrict_(S, g)).empty())
        return;
    if (best.empty() || G.size() < best.size())
      best = G;
  };
  test(0, true);
  for (ll t : W)
    test(t, false);
  for (auto& g : best)
    solve(restrict_(S, g), D);
}
bool sp(const M& R) {
  int n = R.size();
  for (int a = 0; a < n; a++)
    for (int b = 0; b < n; b++)
      if (a != b && !R[a][b] && !R[b][a])
        for (int c = 0; c < n; c++)
          if (R[a][c] && R[b][c])
            for (int d = 0; d < n; d++)
              if (R[b][d] && d != c && !R[a][d] && !R[d][a] && !R[c][d] && !R[d][c] && d != a)
                return false;
  return true;
}
struct C {
  ll all = 0, sp = 0, eq = 0, bad = 0;
};
void one(const VV& S, C& c) {
  int n = S[0].size();
  M I(n, vector<char>(n, 1)), D(n, vector<char>(n, 0));
  for (auto& s : S)
    for (int i = 0; i < n; i++)
      for (int j = 0; j <= i; j++)
        I[s[i]][s[j]] = 0;
  solve(S, D);
  bool s = sp(I), e = D == I, in = true;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      if (D[i][j] && !I[i][j])
        in = false;
  c.all++;
  c.sp += s;
  c.eq += e;
  c.bad += (s != e) || !in || !sp(D);
}
int main() {
  for (int i = 0; i < 40; i++) {
    bin[i][0] = 1;
    for (int j = 1; j <= i; j++)
      bin[i][j] = bin[i - 1][j - 1] + (j < i ? bin[i - 1][j] : 0);
  }
  int todo[][2] = {{3, 2}, {3, 3}, {3, 4}, {4, 2}, {4, 3}, {4, 4}, {5, 2},
                   {5, 3}, {5, 4}, {6, 2}, {6, 3}, {7, 2}, {8, 2}};
  for (auto& q : todo) {
    int n = q[0], N = q[1];
    VV L;
    V p(n);
    iota(p.begin(), p.end(), 0);
    do
      L.push_back(p);
    while (next_permutation(p.begin(), p.end()));
    int K = L.size();
    ll A = 0, B = 0, E = 0, X = 0;
#pragma omp parallel for schedule(dynamic, 16) reduction(+ : A, B, E, X)
    for (int a = 0; a < K; a++) {
      C c;
      if (N == 2)
        one({L[0], L[a]}, c);
      else
        for (int b = a; b < K; b++) {
          if (N == 3)
            one({L[0], L[a], L[b]}, c);
          else
            for (int d = b; d < K; d++)
              one({L[0], L[a], L[b], L[d]}, c);
        }
      A += c.all;
      B += c.sp;
      E += c.eq;
      X += c.bad;
    }
    printf(
        "all samples, %d tasks, %d sequences: %lld samples, I series-parallel in %lld, A = I in %lld, "
        "counterexamples %lld\n",
        n, N, A, B, E, X);
    fflush(stdout);
  }
  ll A = 0, B = 0, E = 0, X = 0;
#pragma omp parallel for schedule(dynamic, 64) reduction(+ : A, B, E, X)
  for (int r = 0; r < 200000; r++) {
    mt19937_64 g(77000000 + r);
    int n = 6 + g() % 7, N = 2 + g() % 7;
    V nm(n);
    iota(nm.begin(), nm.end(), 0);
    shuffle(nm.begin(), nm.end(), g);
    M P(n, vector<char>(n, 0));
    int den = g() % 4;  // random partial order, then step-by-step sampling
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++)
        if (den && (int)(g() % 10) < den)
          P[nm[i]][nm[j]] = 1;
    VV S;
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
    C c;
    one(S, c);
    A += c.all;
    B += c.sp;
    E += c.eq;
    X += c.bad;
  }
  printf(
      "random samples, 6 to 12 tasks, 2 to 8 sequences: %lld samples, I series-parallel in %lld, A = I in "
      "%lld, counterexamples %lld\n",
      A, B, E, X);
  return 0;
}
