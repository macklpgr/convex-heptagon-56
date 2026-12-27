// twosided.cpp: the formula for two sides, (p, z; c1, c2), of the section "Two sides" of the paper.
//
//   c++ -std=c++17 -O2 twosided.cpp -o twosided
//   ./twosided OUT p z c1 c2          writes the formula OUT and the list OUT.map of the names
//
// It describes a signed order without a six-cup that has
//   at least p points of the kind U: no five-chain ends there,
//   at least z points of the kind Z: no five-chain begins there,
//   c1 points of the kind M: no five-cap ends or begins there,
//   c2 points of the kind N: no five-cup ends or begins there,
// and the rules (3) of the lemma on middle points for four-caps and four-cups. A point of the kind U is named by its diagram,
// a point of the kind Z by its diagram in the reversed order. The marks (D1) to (D8) are those of the paper.
// The four-sign rule is used only through the ranks. This makes the formula weaker.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> V;
const int T = 1, F = -1, X = 72;  // the variable 1 is always true. T and F stand for true and false

FILE* out;
int variables = 1;
long clauses = 0;
int fresh() { return ++variables; }

void add(const V& c) {  // a true literal removes the clause, false ones are left out
    for (int x : c) if (x == T) return;
    string s;
    for (int x : c) if (x != F) s += to_string(x) + " ";
    fputs((s + "0\n").c_str(), out);
    clauses++;
}

enum { U, Z, M, N };
int n;             // the number of names
vector<V> digits;  // the diagram of a name of the kind U or Z
V kind, used;
int before[X][X];         // i is before j (both are used)
int rank_[4][X][X][6];    // 0 I, 1 D: cups and caps that end with the edge. 2 O, 3 W: those that begin with it. [k] = at least k edges
int sign_[X][X][X];       // the triple is positive
int four[2][X][X][X];     // [0] a four-cup, [1] a four-cap from x whose last edge is yz
int ends[2][X][X];        // [0] there may be a five-cup from x to y and no four-cap. [1] the same for four-cups and five-caps

// Can a name with the diagram s be before one with the diagram t? Some pair is in t and not in s, and it is not too large.
bool can(const V& s, const V& t) {
    int positive = (s[0] > 0) + (s[1] > 0) + (s[2] > 0);
    for (int a = 1; a <= 3; a++)
        for (int b = 1; b <= t[a - 1]; b++)
            if (b > s[a - 1] && a <= positive + 1 && b <= s[0] + 1) return true;
    return false;
}
bool edge(int i, int j) { return i != j && before[i][j] != F; }

void at_least(const V& list, int k) {  // sequential counter
    int m = list.size();
    vector<V> d(m + 1, V(k + 1, F));
    for (int i = 0; i <= m; i++) d[i][0] = T;
    for (int i = 1; i <= m; i++)
        for (int j = 1; j <= k && j <= i; j++) {
            int x = d[i][j] = fresh();
            add({-x, d[i - 1][j], list[i - 1]});
            add({-x, d[i - 1][j], d[i - 1][j - 1]});
        }
    add({d[m][k]});
}

int main(int argc, char** argv) {
    if (argc != 6) return fprintf(stderr, "usage: twosided OUT p z c1 c2\n"), 2;
    int p = atoi(argv[2]), z = atoi(argv[3]), middle[2] = {atoi(argv[4]), atoi(argv[5])};
    out = fopen(argv[1], "w");
    if (!out) return 2;
    fprintf(out, "p cnf %12d %12ld\n1 0\n", 0, 0L);
    clauses = 1;

    // names
    vector<V> small;
    for (int a = 0; a < 4; a++) for (int b = 0; b <= a; b++) for (int c = 0; c <= b; c++) small.push_back({a, b, c});
    sort(small.begin(), small.end(), [](const V& a, const V& b) {
        int x = a[0] + a[1] + a[2], y = b[0] + b[1] + b[2];
        return x != y ? x < y : a < b;
    });
    vector<string> name;
    for (int side : {U, Z})
        for (auto& d : small) {
            string t = to_string(d[0]) + to_string(d[1]) + to_string(d[2]);
            digits.push_back(d);
            kind.push_back(side);
            name.push_back((side == U ? "U" : "Z") + t);
            used.push_back(t == "000" || t == "100" ? T : fresh());  // (D7) the first two points and the last two
        }
    for (int c = 0; c < 2; c++)
        for (int i = 0; i < middle[c]; i++) {
            digits.push_back({0, 0, 0});
            kind.push_back(c ? N : M);
            name.push_back((c ? "N" : "M") + to_string(i));
            used.push_back(T);
        }
    n = kind.size();
    if (n > X) return 3;

    // (D1) order
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            before[i][j] = F;
            if (i == j) continue;
            bool ok = true;
            if (kind[i] == U && kind[j] == U) ok = can(digits[i], digits[j]);
            if (kind[i] == Z && kind[j] == Z) ok = can(digits[j], digits[i]);
            if (kind[j] == U && digits[j][0] == 0) ok = false;  // nothing is before U000
            if (kind[i] == Z && digits[i][0] == 0) ok = false;  // nothing is after Z000
            if (kind[i] >= M && kind[i] == kind[j]) before[i][j] = i < j ? T : F;
            else if (ok) before[i][j] = fresh();
        }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (i != j) {
                add({-before[i][j], used[i]});
                add({-before[i][j], used[j]});
                if (i < j) {
                    add({-before[i][j], -before[j][i]});
                    add({-used[i], -used[j], before[i][j], before[j][i]});
                }
                for (int k = 0; k < n; k++)
                    if (k != i && k != j) add({-before[i][j], -before[j][k], before[i][k]});
            }

    // (D2) ranks and their largest values
    for (int t = 0; t < 4; t++)
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                for (int k = 0; k < 6; k++) rank_[t][i][j][k] = k ? F : T;
                if (before[i][j] == F) continue;
                int e = t < 2 ? j : i, cap = t & 1, top = 4;
                if (t < 2 && kind[e] == U) top = 3;
                if (t >= 2 && kind[e] == Z) top = 3;
                if ((kind[e] == M && cap) || (kind[e] == N && !cap)) top = 3;
                rank_[t][i][j][1] = before[i][j];
                for (int k = 2; k <= top; k++) {
                    rank_[t][i][j][k] = fresh();
                    add({-rank_[t][i][j][k], rank_[t][i][j][k - 1]});
                }
            }
    // (D3) two chains with a common edge are one chain
    for (int cap = 0; cap < 2; cap++)
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (before[i][j] != F)
                    for (int a = 2; a <= 4; a++) add({-rank_[cap][i][j][a], -rank_[2 + cap][i][j][6 - a]});

    // (D4) diagrams: the pair of an edge at v lies in the diagram of v on one side of v and outside it on the other side,
    //      and every maximal pair has a witness
    for (int v = 0; v < n; v++) {
        if (kind[v] >= M) continue;
        int q = kind[v] == Z ? 2 : 0;
        V& f = digits[v];
        // in = true: the edges whose pairs make the diagram. They end at v for the kind U and begin there for Z
        auto E = [&](int t, int x, int k, bool in) {
            return (in != (kind[v] == Z)) ? rank_[q + t][x][v][k] : rank_[q + t][v][x][k];
        };
        auto P = [&](int x, bool in) { return (in != (kind[v] == Z)) ? before[x][v] : before[v][x]; };
        for (int x = 0; x < n; x++) {
            if (x == v) continue;
            if (P(x, true) != F)
                for (int a = 1; a <= 3; a++) add({-E(1, x, a, true), -E(0, x, f[a - 1] + 1, true)});
            if (P(x, false) != F)
                for (int a = 1; a <= 3; a++)
                    if (f[a - 1]) add({-P(x, false), E(1, x, a + 1, false), E(0, x, f[a - 1] + 1, false)});
        }
        for (int a = 1; a <= 3; a++) {
            int b = f[a - 1];
            if (!b || (a < 3 && f[a] == b)) continue;
            V w = {-used[v]};
            for (int x = 0; x < n; x++) {
                if (x == v || P(x, true) == F) continue;
                int d = E(1, x, a, true), u = E(0, x, b, true);
                if (d == F || u == F) continue;
                int h = fresh();
                add({-h, d});
                add({-h, u});
                w.push_back(h);
            }
            add(w);
        }
    }

    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int k = j + 1; k < n; k++) {
                int l = fresh();
                sign_[i][j][k] = sign_[i][k][j] = sign_[j][i][k] = sign_[j][k][i] = sign_[k][i][j] = sign_[k][j][i] = l;
            }

    // (D5) the ranks grow at a turn, and two chains that meet at a turn have at most four edges together
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            if (edge(x, y))
                for (int w = 0; w < n; w++)
                    if (edge(y, w) && edge(x, w))
                        for (int cap = 0; cap < 2; cap++) {
                            int s = cap ? -sign_[x][y][w] : sign_[x][y][w];
                            auto& in = rank_[cap];
                            auto& on = rank_[2 + cap];
                            for (int k = 1; k <= 4; k++) {
                                add({-s, -in[x][y][k], -before[y][w], in[y][w][k + 1]});
                                add({-s, -on[y][w][k], -before[x][y], on[x][y][k + 1]});
                                add({-s, -in[x][y][k], -on[y][w][5 - k]});
                            }
                            for (int k = 2; k <= 4; k++) {
                                add({-s, -in[x][y][k], -before[y][w], in[x][w][k]});
                                add({-s, -on[y][w][k], -before[x][y], on[x][w][k]});
                                add({s, -in[x][w][k], -before[x][y], -before[y][w], in[x][y][k]});
                                add({s, -on[x][w][k], -before[x][y], -before[y][w], on[y][w][k]});
                            }
                            four[cap][x][y][w] = in[y][w][3] == F || on[x][y][1] == F ? F : fresh();
                        }

    // (D6) a cup and a cap with four and five points do not have the same two ends
    for (int t = 0; t < 2; t++)
        for (int x = 0; x < n; x++)
            for (int y = 0; y < n; y++) ends[t][x][y] = edge(x, y) ? fresh() : F;
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            if (edge(x, y))
                for (int u = 0; u < n; u++)
                    if (edge(y, u) && edge(x, u)) {
                        for (int cap = 0; cap < 2; cap++) {
                            int h = four[cap][x][y][u];
                            if (h == F) continue;
                            add({-h, rank_[cap][y][u][3]});
                            add({-h, cap ? -ends[0][x][u] : ends[1][x][u]});
                        }
                        for (int w = 0; w < n; w++)
                            if (edge(u, w) && edge(y, w) && edge(x, w))
                                for (int cap = 0; cap < 2; cap++) {
                                    int s1 = cap ? -sign_[x][y][u] : sign_[x][y][u], s2 = cap ? -sign_[y][u][w] : sign_[y][u][w];
                                    add({-before[x][y], -before[y][u], -before[u][w], -s1, -s2, four[cap][x][u][w]});
                                    int h = four[cap][x][y][u];
                                    if (h != F)
                                        add({-h, -before[u][w], -s2,
                                             rank_[cap][u][w][4] == F ? F : cap ? -ends[1][x][w] : ends[0][x][w]});
                                }
                    }

    // (D8) no four-cap from Z or M to M, and none from M to U or M. The same for four-cups and N
    for (int c = 0; c < 2; c++) {
        int own = c ? N : M, cap = c ? 0 : 1;
        for (int x = 0; x < n; x++)
            for (int y = 0; y < n; y++)
                if (edge(x, y))
                    for (int w = 0; w < n; w++)
                        if (edge(y, w) && edge(x, w) &&
                            (((kind[x] == Z || kind[x] == own) && kind[w] == own) || (kind[x] == own && kind[w] == U)))
                            add({-four[cap][x][y][w]});
    }

    // (D7) the numbers of points of the kinds U and Z
    V a, b;
    for (int i = 0; i < n; i++)
        if (kind[i] < M) (kind[i] == Z ? b : a).push_back(used[i]);
    at_least(a, p);
    at_least(b, z);

    fseek(out, 0, SEEK_SET);
    fprintf(out, "p cnf %12d %12ld\n", variables, clauses);
    fclose(out);
    FILE* m = fopen((string(argv[1]) + ".map").c_str(), "w");
    for (int i = 0; i < n; i++) fprintf(m, "%s %d\n", name[i].c_str(), used[i]);
    fclose(m);
}
