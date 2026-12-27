// onesided.cpp: another encoding of one side, written from the text and not from term44. The proof does not need it.
//
//   c++ -std=c++17 -O2 onesided.cpp -o onesided
//   ./onesided OUT N [caps]      writes the formula OUT and the list OUT.map of the names
//
// It describes the set Y with the last point y and the four points after y of a five-cup that begins at y:
//   |Y| >= N, w(Y) >= 41, at most 42 - N small points,
//   at most 23 points of Y end no five-cap, and at most 25 end no five-cup.
// caps:  also the rule that no four-cap joins two points that end five-cups, and the same with cups and caps exchanged.
// A point of Y is named by its diagram.
// The four-sign rule is used only through the ranks. This makes the formula weaker.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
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

int n, own;        // the number of names, and of those that are diagrams. The last four names are the points after y
vector<V> digits;  // the diagrams
V used;
int before[X][X];       // i is before j (both are used)
enum { I, D, O, W };    // cups and caps that end with an edge, and those that begin with it
int rank_[4][X][X][8];  // [k] = at least k edges
int sign_[X][X][X];     // the triple is positive
int four[2][X][X][X];   // [0] a four-cup, [1] a four-cap from x whose last edge is yz
int five[X][X][X];      // a five-cup from x whose last edge is yz
int ends[3][X][X];      // [0] there may be a five-cup from x to y and no four-cap. [1] the same for four-cups and five-caps.
                        // [2] is never forced to be true. Its clauses do no harm, they are kept because of the hash values

int positive(const V& s) { int c = 0; for (int x : s) c += x > 0; return c; }
// Can a name with the diagram s be before one with the diagram t? Some pair is in t and not in s, and it is not too large.
bool can(const V& s, const V& t) {
    for (int a = 1; a <= 4; a++)
        for (int b = 1; b <= t[a - 1]; b++)
            if (b > s[a - 1] && a <= positive(s) + 1 && b <= s[0] + 1) return true;
    return false;
}
bool edge(int i, int j) { return i != j && before[i][j] != F; }

void at_least(const V& list, int k) {  // sequential counter
    int m = list.size();
    if (k <= 0) return;
    vector<V> d(m + 1, V(k + 1, F));
    for (int i = 0; i <= m; i++) d[i][0] = T;
    for (int i = 1; i <= m; i++)
        for (int j = max(1, k - (m - i)); j <= k && j <= i; j++) {
            int x = d[i][j] = fresh();
            add({-x, d[i - 1][j], list[i - 1]});
            add({-x, d[i - 1][j], d[i - 1][j - 1]});
        }
    add({d[m][k]});
}
void at_most(const V& list, int k) {
    V c;
    for (int x : list) c.push_back(-x);
    at_least(c, (int)list.size() - k);
}

int main(int argc, char** argv) {
    if (argc < 3 || argc > 4 || (argc == 4 && strcmp(argv[3], "caps"))) return fprintf(stderr, "usage: onesided OUT N [caps]\n"), 2;
    int N = atoi(argv[2]);
    bool caps = argc == 4;
    out = fopen(argv[1], "w");
    if (!out) return 2;
    fprintf(out, "p cnf %12d %12ld\n1 0\n", 0, 0L);
    clauses = 1;

    // names: the 50 diagrams without "first digit 4 and last digit positive", then four points
    vector<string> name;
    for (int a = 0; a <= 4; a++) for (int b = 0; b <= a; b++) for (int c = 0; c <= b; c++) for (int d = 0; d <= c; d++)
        if (!(a == 4 && d)) digits.push_back({a, b, c, d});
    sort(digits.begin(), digits.end(), [](const V& a, const V& b) {
        int x = 0, y = 0;
        for (int t : a) x += t;
        for (int t : b) y += t;
        return x != y ? x < y : a < b;
    });
    for (auto& d : digits) {
        string t;
        for (int x : d) t += char('0' + x);
        name.push_back(t);
        used.push_back(t == "0000" || t == "1000" ? T : fresh());  // the first two points
    }
    own = digits.size();
    for (int i = 0; i < 4; i++) {
        digits.push_back({0, 0, 0, 0});
        name.push_back("t" + to_string(i + 1));
        used.push_back(T);
    }
    n = digits.size();

    // order
    for (int i = 0; i < n; i++) before[i][i] = F;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            if (i == j) continue;
            if (i < own && j < own) before[i][j] = can(digits[i], digits[j]) ? fresh() : F;
            else if (i < own) before[i][j] = used[i], before[j][i] = F;
            else if (j >= own) before[i][j] = i < j ? T : F;
        }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (i != j) {
                add({-before[i][j], used[i]});
                add({-before[i][j], used[j]});
                if (i < j && before[j][i] != -before[i][j]) {
                    add({-before[i][j], -before[j][i]});
                    add({-used[i], -used[j], before[i][j], before[j][i]});
                }
                if (edge(i, j))
                    for (int k = 0; k < n; k++)
                        if (k != i && edge(j, k)) add({-before[i][j], -before[j][k], before[i][k]});
            }

    // ranks and their largest values, two chains with a common edge are one chain
    for (int f : {I, D, O, W})
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                int* r = rank_[f][i][j];
                r[0] = T;
                for (int k = 1; k < 8; k++) r[k] = F;
                if (before[i][j] == F) continue;
                int top = f == I && j < own ? digits[j][0] : f == D && j < own ? positive(digits[j]) : 4;
                if (top == 0) continue;
                r[1] = before[i][j];
                for (int k = 2; k <= top; k++) {
                    r[k] = fresh();
                    add({-r[k], r[k - 1]});
                }
            }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (edge(i, j))
                for (int a = 2; a <= 4; a++) {
                    add({-rank_[I][i][j][a], -rank_[O][i][j][6 - a]});
                    add({-rank_[D][i][j][a], -rank_[W][i][j][6 - a]});
                }

    // the pair of an edge that ends at t lies in the diagram of t, that of an edge from t outside it. witnesses
    for (int t = 0; t < own; t++) {
        V& f = digits[t];
        auto above = [&](int i, int j, int a) { return f[a - 1] < 4 ? rank_[I][i][j][f[a - 1] + 1] : F; };
        for (int s = 0; s < n; s++) {
            if (s == t) continue;
            if (edge(s, t))
                for (int a = 1; a <= 4; a++) add({-rank_[D][s][t][a], -above(s, t, a)});
            if (edge(t, s))
                for (int a = 1; a <= 4; a++)
                    if (f[a - 1]) add({-before[t][s], a < 4 ? rank_[D][t][s][a + 1] : F, above(t, s, a)});
        }
        for (int a = 1; a <= 4; a++) {
            int h = f[a - 1];
            if (!h || (a < 4 && f[a] == h)) continue;
            V c = {-used[t]};
            for (int s = 0; s < own; s++) {
                if (!edge(s, t)) continue;
                int x = rank_[D][s][t][a], y = rank_[I][s][t][h];
                if (x == F || y == F) continue;
                if (a == 1) c.push_back(y);
                else if (h == 1) c.push_back(x);
                else {
                    int w = fresh();
                    add({-w, x});
                    add({-w, y});
                    c.push_back(w);
                }
            }
            add(c);
        }
    }

    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int k = j + 1; k < n; k++) {
                int l = fresh();
                sign_[i][j][k] = sign_[i][k][j] = sign_[j][i][k] = sign_[j][k][i] = sign_[k][i][j] = sign_[k][j][i] = l;
            }
    vector<V> triples;
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            if (edge(x, y))
                for (int z = 0; z < n; z++)
                    if (edge(y, z) && edge(x, z)) triples.push_back({x, y, z});

    // the ranks grow at a turn, and two chains that meet at a turn have at most four edges together
    for (auto& q : triples) {
        int x = q[0], y = q[1], z = q[2], xy = before[x][y], yz = before[y][z], cup = sign_[x][y][z];
        auto incoming = [&](int f, int s) {
            for (int k = 1; k <= 5; k++) {
                int l = rank_[f][x][y][k];
                if (l != F) {
                    add({-s, -l, -yz, rank_[f][y][z][k + 1]});
                    if (k >= 2) add({-s, -l, -yz, rank_[f][x][z][k]});
                }
                if (k > 1 && rank_[f][x][z][k] != F) add({s, -rank_[f][x][z][k], -xy, -yz, rank_[f][x][y][k]});
            }
        };
        auto outgoing = [&](int f, int s) {
            for (int k = 1; k <= 5; k++) {
                int l = rank_[f][y][z][k];
                if (l != F) {
                    add({-s, -l, -xy, rank_[f][x][y][k + 1]});
                    if (k >= 2) add({-s, -l, -xy, rank_[f][x][z][k]});
                }
                if (k > 1 && rank_[f][x][z][k] != F) add({s, -rank_[f][x][z][k], -xy, -yz, rank_[f][y][z][k]});
            }
        };
        incoming(I, cup);
        incoming(D, -cup);
        outgoing(O, cup);
        outgoing(W, -cup);
        for (int k = 1; k <= 4; k++) {
            add({-cup, -rank_[I][x][y][k], -rank_[O][y][z][5 - k]});
            add({cup, -rank_[D][x][y][k], -rank_[W][y][z][5 - k]});
        }
    }

    // a cup and a cap with four and five points do not have the same two ends
    for (int t = 0; t < 3; t++)
        for (int x = 0; x < n; x++)
            for (int y = 0; y < n; y++) ends[t][x][y] = edge(x, y) ? fresh() : F;
    for (auto& q : triples) {
        int x = q[0], y = q[1], z = q[2];
        for (int cap = 0; cap < 2; cap++) {
            int h = four[cap][x][y][z] = fresh(), r = rank_[cap ? D : I][y][z][3];
            add({-h, r});
            if (r != F) add({-h, cap ? -ends[0][x][z] : ends[1][x][z]});
        }
        int h = five[x][y][z] = fresh();
        add({-h, ends[0][x][z]});
        add({-h, rank_[I][y][z][4]});
        add({-ends[2][x][z], -before[x][y], -before[y][z], sign_[x][y][z]});
    }
    for (auto& q : triples) {
        int x = q[0], y = q[1], z = q[2];
        for (int v = 0; v < n; v++) {
            if (!edge(z, v) || !edge(y, v) || !edge(x, v)) continue;
            int xy = before[x][y], yz = before[y][z], zv = before[z][v];
            for (int cap = 0; cap < 2; cap++) {
                int s1 = cap ? -sign_[x][y][z] : sign_[x][y][z], s2 = cap ? -sign_[y][z][v] : sign_[y][z][v];
                if (rank_[cap ? D : I][z][v][3] != F) add({-xy, -yz, -zv, -s1, -s2, four[cap][x][z][v]});
                else add({-xy, -yz, -zv, -s1, -s2});
                if (rank_[cap ? D : I][y][z][3] == F) continue;
                bool full = rank_[cap ? D : I][z][v][4] == F;
                add({-four[cap][x][y][z], -zv, -s2, full ? F : cap ? -ends[1][x][v] : five[x][z][v]});
            }
        }
    }

    // y and the four points after it are a five-cup
    add({sign_[own][own + 1][own + 2]});
    add({sign_[own + 1][own + 2][own + 3]});
    for (int i = 0; i < own; i++) {
        V c = {-used[i], sign_[i][own][own + 1]};
        for (int j = 0; j < own; j++)
            if (edge(i, j)) c.push_back(before[i][j]);
        add(c);
    }

    // the numbers of points
    V no_cup, no_cap, weight, small, all;
    for (int i = 0; i < own; i++) {
        bool a = digits[i][0] < 4, b = !digits[i][3];
        all.push_back(used[i]);
        if (a) no_cup.push_back(used[i]), weight.push_back(used[i]);
        if (b) no_cap.push_back(used[i]), weight.push_back(used[i]);
        if (a && b) small.push_back(used[i]);
    }
    at_least(weight, 41);
    at_least(all, N);
    at_most(no_cap, 23);
    at_most(no_cup, 25);
    at_most(small, 42 - N);

    if (caps)
        for (auto& q : triples) {
            int x = q[0], y = q[1], z = q[2];
            if (x >= own || z >= own) continue;
            if (digits[x][0] == 4 && digits[z][0] == 4) add({-four[1][x][y][z]});
            if (digits[x][3] && digits[z][3]) add({-four[0][x][y][z]});
        }

    fseek(out, 0, SEEK_SET);
    fprintf(out, "p cnf %12d %12ld\n", variables, clauses);
    fclose(out);
    FILE* m = fopen((string(argv[1]) + ".map").c_str(), "w");
    for (int i = 0; i < n; i++) fprintf(m, "%s %d\n", name[i].c_str(), used[i]);
    fclose(m);
}
