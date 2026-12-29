// Genome workflow, Inductive Miner of 2013. Only the nine parallel chains of four tasks matter. The miner splits a
// set of chains into parallel parts if every task of one part is directly followed by every task of the other part
// in some run, in both directions (Definition 7 of Leemans, Fahland and van der Aalst). It then restricts the runs
// to each part and continues. It is correct if this ends with nine single chains.
// The runs are drawn as in genome_thresholds.cpp.  Rules: 0 uniform, 1 step-by-step, 2 random priorities.
// Usage: ./inductive_miner_genome repetitions rule N1 N2 ...      success rates
//        ./inductive_miner_genome csv repetitions rule N1 N2 ...  the same as a table for Figure 3
//        ./inductive_miner_genome print repetitions rule N        samples and answers for check_inductive_miner.py
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <algorithm>
#include <numeric>
#include <vector>
#include <array>
typedef std::mt19937_64 G;
typedef std::array<signed char, 36> Run;  // the chain of each of the 36 tasks

static void draw(int rule, G& g, Run& w) {
  if (rule == 0) {
    for (int j = 0; j < 36; j++)
      w[j] = j / 4;
    for (int j = 35; j > 0; j--)
      std::swap(w[j], w[g() % (j + 1)]);
  } else if (rule == 1) {
    int open[9], m = 9, q[9] = {0};
    std::iota(open, open + 9, 0);
    for (int j = 0; j < 36; j++) {
      int z = g() % m, c = open[z];
      w[j] = c;
      if (++q[c] == 4)
        open[z] = open[--m];
    }
  } else {
    int p[36], q[9] = {0};
    std::iota(p, p + 36, 0);
    for (int j = 35; j > 0; j--)
      std::swap(p[j], p[g() % (j + 1)]);
    for (int j = 0; j < 36; j++) {
      int b = -1;
      for (int c = 0; c < 9; c++)
        if (q[c] < 4 && (b < 0 || p[4 * c + q[c]] > p[4 * b + q[b]]))
          b = c;
      w[j] = b;
      q[b]++;
    }
  }
}

static bool correct(const std::vector<Run>& W, unsigned S) {  // S: set of chains
  if (!(S & (S - 1)))
    return true;
  unsigned seen[9][9] = {{0}}, first = 0, last = 0;  // seen[a][b]: 16 bits, one for each pair of tasks
  for (const Run& w : W) {
    int k[9] = {0}, a = -1;
    for (int c : w)
      if (S >> c & 1) {
        if (a < 0)
          first |= 1u << c;
        else if (a != c)
          seen[a][c] |= 1u << (4 * (k[a] - 1) + k[c]);
        k[c]++;
        a = c;
      }
    last |= 1u << a;
  }
  unsigned link[9] = {0};  // chains that cannot be in different parts
  for (int a = 0; a < 9; a++)
    for (int b = 0; b < 9; b++)
      if (a != b && (S >> a & 1) && (S >> b & 1) && (seen[a][b] != 0xffff || seen[b][a] != 0xffff))
        link[a] |= 1u << b;
  std::vector<unsigned> parts;
  for (unsigned left = S; left;) {
    unsigned part = left & -left, old = 0;
    while (part != old) {
      old = part;
      for (int a = 0; a < 9; a++)
        if (part >> a & 1)
          part |= link[a];
    }
    parts.push_back(part);
    left &= ~part;
  }
  if (parts.size() < 2)
    return false;
  for (unsigned p : parts)
    if (!(p & first) || !(p & last) || !correct(W, p))
      return false;
  return true;
}

int main(int ac, char** av) {
  if (ac == 5 && !strcmp(av[1], "print")) {
    int rule = atoi(av[3]), N = atoi(av[4]);
    for (long r = 0; r < atol(av[2]); r++) {
      G g(1000003ull * r + 17 * N + rule);
      std::vector<Run> W(N);
      for (Run& w : W)
        draw(rule, g, w);
      printf("sample %d %d\n", N, (int)correct(W, 511u));
      for (const Run& w : W) {
        for (int c : w)
          putchar('0' + c);
        putchar('\n');
      }
    }
    return 0;
  }
  bool csv = !strcmp(av[1], "csv");
  long R = atol(av[1 + csv]);
  int rule = atoi(av[2 + csv]);
  if (csv)
    puts("rule,N,runs,miner_correct");
  for (int a = 3 + csv; a < ac; a++) {
    int N = atoi(av[a]);
    long ok = 0;
#pragma omp parallel for schedule(dynamic, 16) reduction(+ : ok)
    for (long r = 0; r < R; r++) {
      G g(1000003ull * r + 17 * N + rule);
      std::vector<Run> W(N);
      for (Run& w : W)
        draw(rule, g, w);
      ok += correct(W, 511u);
    }
    if (csv)
      printf("%s,%d,%ld,%ld\n", rule == 0 ? "uniform" : rule == 1 ? "step" : "priority", N, R, ok);
    else
      printf("rule %d, N=%d: Inductive Miner correct in %ld of %ld = %.4f\n", rule, N, ok, R, (double)ok / R);
    fflush(stdout);
  }
}
