// Five-task example with two equal weights. Algorithm 3.2 must add both edges together. Expected result:
// PASS. Usage: ./equal_weights
#define RECOVERY_LIBRARY
#include "fast_algorithm.cpp"
int main() {
  vector<V> runs = {{0, 1, 2, 3, 4}, {3, 0, 2, 4, 1}};
  Cache cache;
  vector<char> actual(25), expected(25);
  expected[0 * 5 + 1] = expected[3 * 5 + 4] = 1;
  solve(runs, 5, cache, actual);
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++)
      if (actual[5 * i + j])
        cout << i << "<" << j << " ";
  cout << (actual == expected ? "PASS" : "FAIL") << endl;
  return actual == expected ? 0 : 1;
}
