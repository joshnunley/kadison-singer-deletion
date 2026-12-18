"""Finite checks of the tree construction, using only rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, isqrt
from random import Random


def check(d, directions, a, b, levels, trials=None):
    # Each row in directions is sqrt(m) times a unit simplex direction.
    # The parent coefficient is a and the child multiplier is b.
    m, k = len(directions[0]), len(directions)
    assert k == m + 1
    assert all(sum(s[j] for s in directions) == 0 for j in range(m))
    for j, l in product(range(m), repeat=2):
        assert sum(s[j]*s[l] for s in directions) == k * (j == l)
    assert all(sum(x*x for x in s) == m for s in directions)
    scale = isqrt(d*m)
    assert scale**2 == d*m
    eps = a*a + m*b*b
    rows = [(a, *(b*u for u in s)) for s in directions]
    assert all(sum(x*x for x in row) == eps for row in rows)
    diag = [a*a] + [b*b]*m
    for j, l in product(range(k), repeat=2):
        avg = sum(row[j]*row[l] for row in rows) / k
        assert avg == (diag[j] if j == l else 0)

    layer = [0]
    items, loads = [], [Q(0)]
    for _ in range(levels):
        new = []
        for v in layer:
            for _ in range(d):
                children = list(range(len(loads), len(loads) + m))
                loads[v] += diag[0]
                loads.extend(diag[1:])
                items.append((v, children))
                new.extend(children)
        layer = new
    n = ceil(1/eps)
    filler = [(1-x)/n for x in loads]
    for load, f in zip(loads, filler):
        assert 0 <= f <= eps and load + n*f == 1

    if trials is None:
        words = product(range(k), repeat=len(items))
    else:
        rng = Random(81023)
        words = (tuple(rng.randrange(k) for _ in items) for _ in range(trials))
    count = 0
    for w in words:
        z = [Q(1)] + [Q(0)]*(len(loads)-1)
        energy = Q(0)
        for (v, children), j in zip(items, w):
            for child, u in zip(children, directions[j]):
                z[child] = z[v] * u / scale
            dot = sum(c*z[h] for c, h in zip(rows[j], [v]+children))
            energy += dot**2
        assert sum(t*t for t in z) == levels + 1
        assert energy == d * (a + m*b/scale)**2 * levels
        padded = energy + sum(n*f*x*x for x, f in zip(z, filler))
        assert padded >= energy
        count += 1
    assert count == (trials or k**len(items))
    mode = "sampled" if trials else "all"
    print(f"k={k}, d={d}, depth={levels}, coordinates={len(loads)}, "
          f"trace cap={eps}, {mode} {count} choices, tree quotient={energy/(levels+1)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    pair = [(1,), (-1,)]
    tetrahedron = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    for depth, trials in [(1, None), (3, 64)]:
        check(4, pair, Q(6, 13), Q(5, 13), depth, trials)
        check(3, tetrahedron, Q(1, 2), Q(1, 2), depth, trials)
    delta = Q(1, 20)
    assert (Q(4, 5) - Q(1, 2))**2 == 2*delta*(1-2*delta)
    print("Pair selector bound at delta=1/20 is 4/5.")

    # THREE_LABELS.md. Compute the compression using the squared off-diagonal.
    d, a2, b2 = 14, Q(1,18), Q(4,9)
    root, leaf = Q(2,9), Q(7,18)
    assert a2 + b2 == Q(1,2) >= max(root, leaf)
    assert d*a2 + root == d*a2 + b2/2 == b2/2 + 2*leaf == 1
    n = 1 + 2*d + (2*d)**2
    diag = (d*a2 + root, d*a2 + b2, b2 + 2*leaf)
    assert diag == (1, Q(11,9), Q(11,9))
    x,y,z = (2-t for t in diag)
    det = x*y*z - (x+z)*d*a2*b2
    assert n == 813 and det == -Q(7,729)
    print(f"Three-label example in dimension {n}, det(2I-C)={det}.")
