"""Independent finite examples. Python 3 standard library only. No input to Lean."""
from collections import defaultdict
from itertools import combinations, permutations
from pathlib import Path
import sys

EDGES = "01 03 02 12 13 14 15 23 24 26 45 47 56 67 08 38 09 89".split()
A, B, C, D = ("102023431404103140", "104034213202303420",
              "203043124101404310", "304041213202301320")


def trial(t, adj, q, mode):
    n = len(t)
    colours, star = {}, defaultdict(dict)
    for i in range(n):
        for k in range(4*n):
            j, r = divmod(k, 4)
            linked = adj(i, j)
            assert linked == adj(j, i) and (not linked or t[i] != t[j])
            b = not linked or ((t[i]-t[j]) % q not in {1, q-1})
            if mode == "ordinary":
                b = linked and i < j
            row = (A, B, C, D)[r] if b else (A, D, A, D)[r]

            def node(a):
                if a == 9 and r == 2 and linked:
                    return 10, min(i, j), max(i, j)
                if a in (6, 7):
                    return 11-a, i, k
                return a, i, k+1

            for e, z in zip(EDGES, row, strict=True):
                u, v = sorted(map(node, map(int, e)))
                l = int(z)
                if mode == "ordinary":
                    col = 2 if b and e == "89" and r == 2 else l
                else:
                    col = (t[i] + (0, 1, 4, 3, 2)[l]) % q
                    if mode == "refined":
                        col = ("chain", i, col) if l == 0 else ("block", i, k, e == "09", col)
                assert colours.setdefault((u, v), col) == col
                star[u][v] = star[v][u] = col
    assert max(map(len, star.values())) == 5
    assert all(len(s) == len(set(s.values())) for s in star.values())
    squares = rainbow = 0
    for a in star:
        for b, d in combinations(star[a], 2):
            for c in star[b].keys() & star[d].keys():
                if min(b, c, d) > a:
                    squares += 1
                    rainbow += len({star[a][b], star[b][c], star[c][d], star[d][a]}) == 4
    assert mode == "ordinary" or rainbow == 0
    k = len(set(colours.values()))
    if mode == "refined":
        assert k == n + 20*n*n
    return f"{mode:9s} | {len(star):5} | {len(colours):5} | {squares:6} | {rainbow:7} | {k:5}"


def local():
    def canon(a, b):
        return "".join(sorted((a, b)))
    cycles = set()
    for a, b, c, d in permutations("0123456789", 4):
        ring = [canon(u, v) for u, v in zip((a,b,c,d), (b,c,d,a))]
        if set(ring) <= set(EDGES):
            cycles.add(min(a+b+c+d, a+d+c+b, b+c+d+a, b+a+d+c,
                           c+d+a+b, c+b+a+d, d+a+b+c, d+c+b+a))
    for row in A, B, C, D:
        ink = {e: (v, e == "09") for e,v in zip(EDGES,row)}
        for a, b, c, d in cycles:
            assert (ink[canon(a,b)] == ink[canon(c,d)] or
                    ink[canon(b,c)] == ink[canon(d,a)])
    return sorted(cycles)


def main():
    lines = ["Squares of one cell (cyclic vertex order)", " ".join(local())]
    for n in [1, 5, 6, 9, 12]:
        cases = [("complete", list(range(n)), lambda i, j: i != j, max(5,n))]
        if n == 9:
            cases.append(("path", [i % 2 for i in range(n)], lambda i,j: abs(i-j) == 1, 5))
        for name,t,a,q in cases:
            lines += ["", f"Input: {name} on {n} vertices", "mode      | order | edges | cycles | rainbow | used"]
            lines.extend(trial(t,a,q,mode) for mode in ("ordinary","avoiding","refined"))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    data = main()
    print(data, end="")
    if "--record" in sys.argv:
        path = Path(__file__).parent / "verification" / "examples.txt"
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data.encode())
