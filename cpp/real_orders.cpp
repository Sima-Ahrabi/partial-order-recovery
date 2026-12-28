// Number of runs until the intersection order is exact, for a list of given orders.
// Rules: uniform (only for series-parallel orders), step-by-step, random priorities.
// Usage: ./real_orders orders.txt repetitions cap maxn
#include <algorithm>
#include <bitset>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef mt19937_64 G;
typedef vector<int> V;
const int W = 640;
typedef bitset<W> B;
struct Ord {
  string name;
  int n;
  bool sp;
  vector<B> pred;
  vector<V> cov;
  V indeg;
};
struct Tree {
  int kind;
  int id;
  vector<Tree> c;
  int size;
};  // 0 leaf 1 series 2 parallel
static Tree build(const Ord& o, const V& S) {
  Tree t;
  t.size = S.size();
  t.id = S[0];
  t.kind = 0;
  if (S.size() == 1)
    return t;
  for (int mode : {2, 1}) {
    vector<V> P;
    vector<char> used(S.size(), 0);
    for (size_t s = 0; s < S.size(); s++)
      if (!used[s]) {
        V c{S[s]};
        used[s] = 1;
        for (size_t i = 0; i < c.size(); i++)
          for (size_t j = 0; j < S.size(); j++)
            if (!used[j]) {
              bool cmp = o.pred[c[i]][S[j]] || o.pred[S[j]][c[i]];
              if (cmp == (mode == 2)) {
                used[j] = 1;
                c.push_back(S[j]);
              }
            }
        P.push_back(c);
      }
    if (P.size() > 1) {
      if (mode == 1)
        sort(P.begin(), P.end(), [&](const V& a, const V& b) { return o.pred[b[0]][a[0]]; });
      t.kind = mode;
      for (auto& p : P)
        t.c.push_back(build(o, p));
      return t;
    }
  }
  cerr << "not series-parallel\n";
  exit(1);
}
static void uni(const Tree& t, G& g, V& o) {
  if (!t.kind) {
    o.push_back(t.id);
    return;
  }
  if (t.kind == 1) {
    for (auto& c : t.c)
      uni(c, g, o);
    return;
  }
  V w;
  vector<V> s(t.c.size());
  for (size_t i = 0; i < t.c.size(); i++) {
    uni(t.c[i], g, s[i]);
    w.insert(w.end(), t.c[i].size, (int)i);
  }
  shuffle(w.begin(), w.end(), g);
  V k(t.c.size(), 0);
  for (int i : w)
    o.push_back(s[i][k[i]++]);
}
static void sched(const Ord& o, int rule, G& g, V& out) {
  int n = o.n;
  V in = o.indeg;
  V pr(n);
  iota(pr.begin(), pr.end(), 0);
  if (rule == 2)
    shuffle(pr.begin(), pr.end(), g);
  if (rule == 2) {
    priority_queue<pair<int, int>> q;
    for (int i = 0; i < n; i++)
      if (!in[i])
        q.push({pr[i], i});
    while (!q.empty()) {
      int x = q.top().second;
      q.pop();
      out.push_back(x);
      for (int y : o.cov[x])
        if (!--in[y])
          q.push({pr[y], y});
    }
  } else {
    V av;
    for (int i = 0; i < n; i++)
      if (!in[i])
        av.push_back(i);
    while (!av.empty()) {
      size_t k = uniform_int_distribution<size_t>(0, av.size() - 1)(g);
      int x = av[k];
      av[k] = av.back();
      av.pop_back();
      out.push_back(x);
      for (int y : o.cov[x])
        if (!--in[y])
          av.push_back(y);
    }
  }
}
int main(int ac, char** av) {
  ifstream f(av[1]);
  int R = atoi(av[2]);
  long cap = atol(av[3]);
  int maxn = atoi(av[4]);
  vector<Ord> O;
  string nm;
  int n, sp;
  while (f >> nm >> n >> sp) {
    Ord o;
    o.name = nm;
    o.n = n;
    o.sp = sp;
    o.pred.resize(n);
    o.cov.resize(n);
    o.indeg.assign(n, 0);
    for (int i = 0; i < n; i++) {
      int k;
      f >> k;
      while (k--) {
        int j;
        f >> j;
        o.pred[i][j] = 1;
      }
    }
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        if (o.pred[i][j]) {
          bool c = true;
          for (int z = 0; z < n && c; z++)
            if (o.pred[i][z] && o.pred[z][j])
              c = false;
          if (c) {
            o.cov[j].push_back(i);
            o.indeg[i]++;
          }
        }
    if (n <= maxn)
      O.push_back(o);
  }
  puts("order,n,series_parallel,max_predecessors,rule,repetitions,median,q95,capped");
  for (auto& o : O) {
    V all(o.n);
    iota(all.begin(), all.end(), 0);
    Tree t;
    if (o.sp)
      t = build(o, all);
    int mp = 0;
    for (auto& p : o.pred)
      mp = max(mp, (int)p.count());
    for (int rule = 0; rule < 3; rule++) {
      if (rule == 0 && !o.sp)
        continue;
      vector<long> T(R);
      int capd = 0;
#pragma omp parallel for schedule(dynamic) reduction(+ : capd)
      for (int r = 0; r < R; r++) {
        G g(1000003ull * r + rule * 7919 + hash<string>()(o.name));
        vector<B> I(o.n);
        for (auto& x : I)
          x.set();
        vector<char> ok(o.n, 0);
        int left = o.n;
        long N = 0;
        V out;
        while (left && N < cap) {
          N++;
          out.clear();
          if (rule == 0)
            uni(t, g, out);
          else
            sched(o, rule, g, out);
          B d;
          for (int x : out) {
            if (!ok[x]) {
              I[x] &= d;
              if (I[x] == o.pred[x]) {
                ok[x] = 1;
                left--;
              }
            }
            d[x] = 1;
          }
        }
        T[r] = N;
        if (left) {
          capd++;
          T[r] = cap + 1;
        }
      }
      sort(T.begin(), T.end());
      printf("%s,%d,%d,%d,%s,%d,%ld,%ld,%d\n", o.name.c_str(), o.n, (int)o.sp, mp,
             rule == 0   ? "uniform"
             : rule == 1 ? "step"
                         : "priority",
             R, T[R / 2], T[(int)ceil(.95 * R) - 1], capd);
      fflush(stdout);
    }
  }
}
