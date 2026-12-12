#!/usr/bin/env python3
"""Finite certificates for the dense graph and projective geometry theorems.

All calculations use integers or rational numbers. Rows and subsets in the
binary tests use one bit per coordinate, starting at the least significant
bit. Positions printed in the paper are numbered from one. The census is
exhaustive. The examples for the asymptotic arguments are consistency tests.
Only the Python standard library is required.
"""

import ast
import itertools as it
import math
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path


class Invalid(ValueError):
    """A certificate failed an explicit condition."""


def require(test, message):
    if not test:
        raise Invalid(message)


def audit():
    """Reject assertions, inexact literals or constructors, and true division."""
    nodes = list(ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))))
    forbidden = ("float", "complex")
    counts = (
        sum(isinstance(t, ast.Assert) for t in nodes),
        sum(isinstance(t, ast.Constant) and type(t.value).__name__ in forbidden
            for t in nodes),
        sum(isinstance(t, ast.Call) and
            (getattr(t.func, "id", "") in forbidden or
             getattr(t.func, "attr", "") in forbidden) for t in nodes),
        sum(isinstance(t, ast.Div) for t in nodes),
    )
    require(counts == (0, 0, 0, 0), "AST violation")
    print("AST", *counts)


def pop(x):
    return bin(x).count("1")


def bits(s):
    while s:
        yield s & -s
        s &= s - 1


def rank(vectors):
    """Return binary rank by elimination at the highest nonzero bit."""
    pivots = {}
    for v in vectors:
        while v:
            col = v.bit_length()
            if col not in pivots:
                pivots[col] = v
                break
            v ^= pivots[col]
    return len(pivots)


def h_from_f(f):
    """Transform independence counts, including the empty set, to h."""
    r = len(f) - 1
    return tuple(sum((-1)**(j-i) * f[i] * math.comb(r-i, j-i)
                     for i in range(j+1)) for j in range(r+1))


def binary_h(vectors, expected_f=None):
    """Compute the h-vector by testing independence of each column subset."""
    r = rank(vectors)
    f = tuple(sum(rank(c) == i for c in it.combinations(vectors, i))
              for i in range(r+1))
    if expected_f is not None:
        require(f == expected_f, "independent-set counts")
    return h_from_f(f)


def h_residual(columns, k):
    """Count independent deletion sets by the spanning-complement criterion."""
    require(rank(columns) == k, "deficient residual")
    n = len(columns)
    f = []
    for j in range(n-k+1):
        count = 0
        for deleted in it.combinations(range(n), j):
            count += rank(x for pos, x in enumerate(columns)
                          if pos not in deleted) == k
        f.append(count)
    return h_from_f(f)


def check_ideal(tops, h):
    """Enumerate all divisors of the given tops and compare every layer."""
    require(len(tops) == len(set(tops)) == h[-1], "bad number of tops")
    require(all(len(t) == h[1] and sum(t) == len(h)-1 and min(t) >= 0
                for t in tops), "bad top degree or arity")
    cells = set()
    for t in tops:
        cells.update(it.product(*(range(a+1) for a in t)))
    counts = Counter(map(sum, cells))
    require(tuple(counts[i] for i in range(len(h))) == h, "wrong shadows")


def incidence(edges):
    return tuple((1 << a) ^ (1 << b) for a, b in edges)


def cut_masks(tree, chords):
    """Compute every tree cut support in tree order, including private ones."""
    vertices = set(it.chain.from_iterable(tree))
    require(rank(incidence(tree)) == len(tree) == len(vertices)-1, "bad tree")
    require(set(it.chain.from_iterable(chords)) <= vertices, "absent endpoint")
    require(len(set(tuple(sorted(e)) for e in tree+chords)) == len(tree+chords),
            "not a simple graph")
    masks = []
    for k, (a, b) in enumerate(tree):
        side = {a}
        while True:
            old = len(side)
            for j, (x, y) in enumerate(tree):
                if j != k and (x in side or y in side):
                    side.update((x, y))
            if len(side) == old:
                break
        require(b not in side, "cut failed")
        mask = sum(1 << i for i, (x, y) in enumerate(chords)
                   if (x in side) != (y in side))
        masks.append(mask)
    return tuple(masks)


def trace_paths(tree, chords):
    """Return the sorted multiset of shared tree cut supports."""
    return tuple(sorted(x for x in cut_masks(tree, chords) if pop(x) >= 2))


def projected(c, t):
    return tuple(x & t for x in c if pop(x & t) >= 2)


def cost(c, t):
    """List the singleton intersections with t, retaining repeated positions."""
    return tuple(sorted((x & t).bit_length() for x in c if pop(x & t) == 1))


def accepts(c, t, v, widths):
    """Test the offset implication on a lower face, using None for an empty fibre."""
    delta = {i: sum(x & t == i for x in c) for i in bits(t)}
    if any(v.get(i, 0) < delta[i] for i in delta):
        return True
    if widths is None:
        return False
    return all(v.get(i, 0)-delta[i] < widths[i] for i in delta)


def triple(c, t):
    """Orient the two pair types by multiplicity, then by endpoint index."""
    ct = Counter(projected(c, t))
    require(pop(t) == 3 and rank(ct) == 3 and len(ct) == 3 and t in ct,
            "bad triple type")
    a, b = [x for x in ct if x != t]
    i, j, k = a & ~b, a & b, b & ~a
    if (ct[a], i) < (ct[b], k):
        a, b, i, k = b, a, k, i
    widths = {i: ct[a], j: ct[b], k: ct[t]}
    top = {x: w-1 for x, w in widths.items()}
    for s in range(1, t):
        if s & t == s:
            require(accepts(tuple(projected(c, t)), s, top, None),
                    "triple fires deficient mask")
    return widths


def check_indispensable(c, masks, h):
    """Group the rejected units by the row sets isolating columns."""
    isolated = {}
    for z in range(1, 16):
        odd = [j for j, p in enumerate(c) if pop(z & p) % 2]
        if len(odd) == 1:
            j = odd[0]
            require(j not in isolated, "two isolating row sets")
            isolated[j] = z
    require(set(isolated) == {j for j in range(5)
                              if rank(c[:j]+c[j+1:]) < 4},
            "incorrect indispensable columns")
    require(4-len(isolated) == h, "residual linear count")
    sizes = Counter(c[j] & z for j, z in isolated.items())
    charged = {group: set() for group in sizes}
    for t, widths in masks.items():
        singles = [j for j, p in enumerate(c) if pop(p & t) == 1]
        for i in bits(15):
            if accepts(c, t, {i: 1}, widths):
                continue
            if singles:
                require(len(singles) == 1 and widths is None, "positive cost")
                j = singles[0]
                require(j in isolated and isolated[j] & ~t == 0
                        and isolated[j] & c[j] == i, "singleton charge")
                group = i
            else:
                require(widths is not None and widths.get(i) == 1,
                        "unit outside triple box")
                pairs = {x for x in projected(c, t) if pop(x) == 2}
                first, second = sorted(pairs)
                b = first & second
                a, end = sorted((first ^ b, second ^ b),
                                key=lambda x: (sum((p & t) == (x | b)
                                                   for p in c), x),
                                reverse=True)
                if i == end:
                    require(t in isolated.values() and t in sizes,
                            "triple charge")
                    group = t
                else:
                    endpoints = {z ^ b for j, z in isolated.items()
                                 if pop(z) == 2 and z & c[j] == b}
                    require(a in endpoints, "middle charge")
                    if i != b:
                        require(i == a and end in endpoints and a > end,
                                "tie orientation")
                    group = b
            require(group in charged, "missing group")
            charged[group].add(i)
    require(all(len(charged[g]) <= sizes[g] for g in sizes),
            "indispensable-column bound")


def four_row_census():
    """Test every multiset of five shared columns on four coordinates."""
    counts = Counter()
    scanned = 0
    full_rank = 0
    for c in it.combinations_with_replacement(
            [i for i in range(1, 16) if pop(i) >= 2], 5):
        scanned += 1
        if rank(c) != 4:
            continue
        full_rank += 1
        if any(len(set(projected(c, t))) == 4 for t in (7, 11, 13, 14)):
            continue
        masks = {}
        for t in range(1, 15):
            if rank(projected(c, t)) == pop(t):
                masks[t] = triple(c, t)
            else:
                masks[t] = None
        require(all(accepts(c, t, {}, w) for t, w in masks.items()),
                "zero offset rejected")
        h = h_residual(c, 4)[1]
        check_indispensable(c, masks, h)
        v = sum(all(accepts(c, t, {i: 1}, w) for t, w in masks.items())
                for i in bits(15))
        require(v >= h > 0, "four-row counterexample")
        counts[h, v] += 1
    expected = {(1, 1): 256, (1, 2): 340, (1, 3): 92, (2, 2): 24,
                (2, 3): 84, (3, 3): 60, (3, 4): 24, (4, 4): 12}
    require((scanned, full_rank, sum(counts.values())) == (3003, 1215, 892),
            "census filter totals")
    require(dict(counts) == expected, "census mismatch")
    print("Four-row lists", scanned, "retained", sum(counts.values()))


BINARY_TOPS = "005 014 023 032 041 113 131 311"
WHEEL_TOPS = ("0033 0132 0213 0312 1023 1203 1302 2031 2130 2310 "
              "3021 3120 3201 3300")
WHEEL = ((3, 7, 7, 12, 14, 14), 4, (1, 2, 1),
         {13: (1,), 11: (4,), 3: (2, 2), 12: (3, 3), 6: (2, 3)})
SEVEN = ((3, 6, 12, 24, 48, 54, 91, 96, 109), 7, (1, 3, 4),
         {126: (2,), 7: (3,), 112: (5,), 63: (6,),
          121: (1, 4), 65: (1, 7), 79: (4, 7)})
EIGHT = ((12, 24, 24, 48, 54, 96, 96, 140, 192, 195), 8, (1, 2, 1),
         {1: (1,), 3: (2,), 248: (4,), 28: (5,), 126: (7,),
          7: (3, 3), 228: (3, 6), 134: (3, 8), 63: (6, 6),
          227: (6, 8), 129: (8, 8)})


def parse_tops(s):
    return [tuple(map(int, w)) for w in s.split()]


def check_masks(c, k, table):
    require(rank(c) == k and all(0 < x < 1 << k for x in c), "row rank")
    for t, word in table.items():
        require(0 < t < (1 << k)-1, "improper test")
        require(all(pop(y) % 2 == 0 for y in projected(c, t)), "odd projection")
        require(rank(projected(c, t)) < pop(t), "unexpectedly allowed")
        require(cost(c, t) == word, "extra cost mismatch")


def spare_quadratics(c, k, table):
    check_masks(c, k, table)
    spare = []
    for pair in it.combinations_with_replacement(range(1, k+1), 2):
        if all(Counter(v) - Counter(pair) for v in table.values()):
            spare.append(pair)
    return spare


def obstruction(spec, tree, chords, expected):
    """Reconstruct the columns and bound the number of admissible quadratics."""
    columns, k, h, table = spec
    require(len(chords) == rank(incidence(chords)) == k, "dependent chords")
    require(trace_paths(tree, chords) == columns, "wrong tree supports")
    require(h_residual(columns, k) == h, "wrong residual")
    spare = spare_quadratics(columns, k, table)
    require(spare == expected and len(spare) < h[2], "quadratic test failed")


def path_edges(vertices):
    return list(zip(vertices, vertices[1:]))


def tripod(lengths):
    """Build a tree with three prescribed arm lengths and the eight path vertices."""
    tree = []
    ends = []
    v = 0
    for length in lengths:
        x = 0
        for _ in range(length):
            v += 1
            tree.append((x, v))
            x = v
        ends.append(x)
    word = [1, 2, 3, 1, 2, 3, 1, 2]
    leaves = []
    for i in word:
        v += 1
        tree.append((ends[i-1], v))
        leaves.append(v)
    return tree, path_edges(leaves)


def local_certificates():
    """Check both extremal examples and the three path configurations."""
    extra = [15, 23, 27]
    c = tuple(sorted(sum(1 << j for j, x in enumerate(extra) if (x >> i) & 1)
                     for i in range(5)))
    require(c == (3, 5, 6, 7, 7) and h_residual(c, 3) == (1, 3, 2),
            "bad binary data")
    squares = spare_quadratics(c, 3, {3: (1, 2), 5: (1, 3), 6: (2, 3)})
    require(all(len(set(it.chain.from_iterable(pair))) < 3
                for pair in it.combinations(squares, 2)), "square cover")
    bh = binary_h([1, 2, 4, 8, 16] + extra, (1, 8, 28, 56, 67, 40))
    require(bh == (1, 3, 6, 10, 12, 8), "binary h mismatch")
    check_ideal(parse_tops(BINARY_TOPS), bh)
    tree = path_edges(list(range(7)))
    chords = [(0, 3), (0, 5), (1, 6), (3, 6)]
    require(cut_masks(tree, chords) == (3, 7, 7, 14, 14, 12),
            "ordered wheel supports")
    obstruction(WHEEL, tree, chords, [])
    wh = binary_h(incidence(tree+chords), (1, 10, 45, 120, 203, 210, 105))
    require(wh == (1, 4, 10, 20, 28, 28, 14), "graphic h mismatch")
    check_ideal(parse_tops(WHEEL_TOPS), wh)
    removable = [x for x in SEVEN[0] if rank(y for y in SEVEN[0] if y != x) == 7]
    blocked = [(x, y) for x, y in it.combinations(removable, 2)
               if rank(z for z in SEVEN[0] if z not in (x, y)) < 7]
    require(removable == [6, 48, 54, 91, 109] and blocked == [(6, 48), (91, 109)],
            "tripod deletion certificate")
    obstruction(SEVEN, *tripod((1, 1, 1)), [(1, 1), (4, 4), (7, 7)])
    require(all(pop(arm & t) % 2 == 0 for arm in (109, 91, 54) for t in SEVEN[3]),
            "arm changes a cost")
    for lengths in it.product(range(1, 4), repeat=3):
        arm_masks = tuple(x for x, d in zip((109, 91, 54), lengths)
                          for _ in range(d))
        require(cut_masks(*tripod(lengths)) == arm_masks+(1, 3, 6, 12, 24, 48, 96, 64),
                "ordered tripod supports")
        c7 = trace_paths(*tripod(lengths))
        check_masks(c7, 7, SEVEN[3])
        # Rank, loops, and independent pairs suffice for the quadratic count.
        nr = len(c7)-7
        f1 = sum(rank(c7[:i]+c7[i+1:]) == 7 for i in range(len(c7)))
        f2 = sum(rank(x for a, x in enumerate(c7) if a not in (i, j)) == 7
                 for i, j in it.combinations(range(len(c7)), 2))
        require(f2-(nr-1)*f1+math.comb(nr, 2) >= 4, "tripod coefficient")
    p = list(range(1, 7))
    children = list(range(7, 13))
    tree = [(0, x) for x in p]+list(zip(p, children))
    seq = [children[0], p[1], p[2], children[3], children[4],
           children[2], children[5], children[1], p[3]]
    require(cut_masks(tree, path_edges(seq)) ==
            (1, 195, 54, 140, 24, 96, 1, 192, 48, 12, 24, 96),
            "inner and outer arm table")
    obstruction(EIGHT, tree, path_edges(seq), [])
    require(len(set(EIGHT[0])) == 8, "eight-column basis")
    check_quartets()
    print("Unrefined binary h", *bh)
    print("Unrefined planar h", *wh)
    print("Obstructions 4 7 8 and 27 tripod profiles verified")


def check_quartets():
    """Compare the required coefficient with the offset count in four examples."""
    for a, b, s, t, w in [(1, 1, 3, 3, 0), (1, 1, 2, 2, 1),
                           (2, 1, 4, 4, 1), (1, 2, 5, 4, 0)]:
        middle = a+s
        last = middle+t+b
        tree = path_edges(list(range(last+1)))
        z = middle
        for i in range(1, w+1):
            tree.append((z, last+i))
            z = last+i
        chords = [(0, z), (0, middle+t), (a, last), (last, z)]
        c = trace_paths(tree, chords)
        require(c == tuple(sorted([3]*a+[7]*s+[14]*t+[12]*b+[9]*w)),
                "quartet arm error")
        check_masks(c, 4, {13: (1,)*a, 11: (4,)*b, 6: (2,)*a+(3,)*b})
        f = h_residual(c, 4)
        cap = sum(1 for x in it.product(range(a+b+1), repeat=4)
                  if sum(x) == a+b and x[0] < a and x[3] < b
                  and (x[1] < a or x[2] < b))
        require(f[a+b] == cap+1, "quartet deficit")


def forest_state(n, edges):
    """Compute component labels independently of the column representation."""
    labels = list(range(n))
    for x, y in edges:
        a, b = labels[x], labels[y]
        if a == b:
            return None
        labels = [a if c == b else c for c in labels]
    return labels


def transform_check(f, h, m):
    """Check both transforms and the ratios of factorially weighted counts."""
    r = len(f)-1
    g = [v-(h[i-1] if i else 0) for i, v in enumerate(h)]
    for j in range(r+1):
        expected = sum((-1)**s*math.comb(r-j+1+s, s)*f[j-s]
                       for s in range(j+1))
        require(g[j] == expected, "difference transform")
        require(f[j] == sum(math.comb(r-i, j-i)*h[i] for i in range(j+1)),
                "inverse forest transform")
    a = [Q((i+1)*f[i+1], m*f[i]) for i in range(r)]
    require(all(1 >= x > 0 for x in a) and
            all(x >= y for x, y in zip(a, a[1:])), "nonmonotone slopes")
    return a


def tree_path(n, tree, x, y):
    queue = [(x,)]
    visited = {x}
    for p in queue:
        if p[-1] == y:
            return p
        for a, b in tree:
            if p[-1] == a or p[-1] == b:
                z = a ^ b ^ p[-1]
                if z not in visited:
                    visited.add(z)
                    queue.append(p+(z,))
    return ()


def minor(n, edges, roots):
    """Expansion of the principal Laplacian minor outside roots."""
    v = [a for a in range(n) if a not in roots]
    answer = 0
    deg = Counter(it.chain.from_iterable(edges))
    for perm in it.permutations(v):
        inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        term = (-1)**inversions
        for x, y in zip(v, perm):
            if x == y:
                term *= deg[x]
            else:
                term *= -int(tuple(sorted((x, y))) in edges)
        answer += term
    return answer


def tree_checks(n, host, levels, h):
    """Test basis avoidance and, for connected hosts, the path law from 0 to 1."""
    trees = levels[-1]
    for tree in trees:
        for j, forests in enumerate(levels):
            avoided = sum(set(tree).isdisjoint(f) for f in forests)
            require(avoided <= h[j], "avoidance lower bound")
    if len(levels) < n:
        return
    require(minor(n, host, (1,)) == len(trees), "spanning tree minor")
    paths = Counter(tree_path(n, t, 0, 1) for t in trees)
    degrees = Counter(it.chain.from_iterable(host))
    for d in range(n-1):
        for middle in it.permutations(range(2, n), d):
            path = (0,)+middle+(1,)
            if not all(tuple(sorted(e)) in host for e in path_edges(path)):
                continue
            weight = Q(1)
            roots = (1,)
            for x in path[:-1]:
                old = minor(n, host, roots)
                roots += (x,)
                green = Q(degrees[x]*minor(n, host, roots), old)
                weight *= green*Q(1, degrees[x])
            require(weight*len(trees) == paths[path], "tree path law")


def reverse_counts(n, host, levels, merging):
    """Compare deletion weights and path lengths with forward extension totals."""
    for j, layer in enumerate(levels[1:], 1):
        reciprocal = Q(0)
        lengths = 0
        for f in layer:
            for e in range(j):
                comp = forest_state(n, f[:e]+f[e+1:])
                d = sum(comp[a] != comp[b] for a, b in host)
                require(d >= 1, "missing reverse edge")
                reciprocal += Q(1, d)
            for a, b in host:
                path = tree_path(n, f, a, b)
                if path:
                    lengths += len(path)-1
        require(reciprocal == len(levels[j-1]), "reverse count")
        require(lengths == merging[j-1], "distance identity")


def complete_slopes():
    comparisons = 0
    for n in (16, 32, 64, 96):
        f = complete_counts(n)
        h = h_from_f(f)
        transform_check(f, h, math.comb(n, 2))
        g = [1]+[y-x for x, y in zip(h, h[1:])]
        for j in range((n-1)//2, n-1):
            low, high = 0, math.comb(n, 2)+1
            while high-low > 1:
                u = (high+low)//2
                if math.comb(u+j-1, j) <= g[j]:
                    low = u
                else:
                    high = u
            require(math.comb(low+j-1, j) <= g[j] < math.comb(low+j, j),
                    "complete prefix")
            require(0 < g[j+1] <= math.comb(low+j, j+1), "next layer")
            comparisons += 1
    print("Exact complete-layer comparisons for K16 K32 K64 K96", comparisons)


def forest_stats(n, host):
    """Enumerate forests and test the extension variance identity in each layer."""
    count = [0]*n
    levels = [[] for _ in range(n)]
    second = [0]*n
    merging = [0]*n
    first = [0]*n
    for j in range(min(len(host)+1, n)):
        for subset in it.combinations(host, j):
            comp = forest_state(n, subset)
            if comp is None:
                continue
            count[j] += 1
            levels[j].append(subset)
            blocks = Counter(tuple(sorted((comp[u], comp[v]))) for u, v in host
                             if comp[u] != comp[v])
            d = sum(blocks.values())
            first[j] += d
            second[j] += d*d
            merging[j] += sum(w*w for w in blocks.values())
    while not count[-1]:
        count.pop()
    levels = levels[:len(count)]
    tree_checks(n, host, levels, h_from_f(count))
    reverse_counts(n, host, levels, merging)
    m = len(host)
    a = transform_check(count, h_from_f(count), m)
    for j in range(len(a)):
        require(first[j] == (j+1)*count[j+1], "extension count")
        mean = Q(first[j], count[j])
        var = Q(second[j], count[j])-mean*mean
        later = a[j+1] if j+1 < len(a) else 0
        require((a[j]-later)*m*mean == Q(merging[j], count[j])-var,
                "extension second moment")
    return tuple(count + [0]*(n-len(count)))


def complete_counts(n):
    """Count labelled forests by the component containing vertex zero."""
    rows = [[1]]
    for v in range(1, n+1):
        current = [0]*v
        for s in range(1, v+1):
            trees = 1 if s == 1 else s**(s-2)
            for j, x in enumerate(rows[v-s]):
                current[j+s-1] += math.comb(v-1, s-1)*trees*x
        rows.append(current)
    return rows[-1]


def allocation_check():
    for n in range(2, 20):
        f = complete_counts(n)
        powers = [Q(1)]+[Q(0)]*n
        for b in range(1, n+1):
            powers = [sum(powers[i-s]*Q(1 if s == 1 else s**(s-2),
                                        math.factorial(s))
                          for s in range(1, i+1)) for i in range(n+1)]
            require(powers[n]*math.factorial(n) == math.factorial(b)*f[n-b],
                    "allocation coefficient")
        transform_check(f, h_from_f(f), math.comb(n, 2))


def all_hosts():
    """Sum exact forest counts and their squares over each edge-count class."""
    n = 5
    edges = list(it.combinations(range(n), 2))
    total = len(edges)
    whole = complete_counts(n)
    overlap = []
    for j in range(n):
        forests = [set(a) for a in it.combinations(edges, j)
                   if forest_state(n, a) is not None]
        require(len(forests) == whole[j], "Cayley forest count")
        overlap.append(Counter(len(x | y) for x in forests for y in forests))
    for m in range(total+1):
        sums, squares = [0]*n, [0]*n
        for host in it.combinations(edges, m):
            f = forest_stats(n, host)
            for i, x in enumerate(f):
                sums[i] += x
                squares[i] += x*x
        for i in range(n):
            require(sums[i] == whole[i]*math.comb(total-i, total-m),
                    "conditional first moment")
            expect = sum(v*math.comb(total-u, total-m)
                         for u, v in overlap[i].items())
            require(squares[i] == expect, "conditional second moment")
    print("All 1024 labelled hosts on five vertices, exact first and second moments")
    print("Spanning forest avoidance, tree path minors and reverse counts verified")
    allocation_check()
    print("Complete forest counts and labelled allocations through n = 19")


def monomials(letters, d):
    return sorted(it.combinations_with_replacement(range(1, letters+1), d),
                  key=lambda t: t[::-1])


def shadow(family):
    return {x[:i]+x[i+1:] for x in family for i in range(len(x))}


def shadow_check():
    total = 0
    for v, d in ((3, 3), (4, 2), (2, 6)):
        layer = monomials(v, d)
        for length in range(len(layer)+1):
            initial = shadow(layer[:length])
            require(initial == set(monomials(v, d-1)[:len(initial)]),
                    "colex shadow not initial")
            for family in it.combinations(layer, length):
                require(len(shadow(family)) >= len(initial), "shadow violation")
                total += 1
    print("Exhaustive finite colex comparisons", total)


def test_cover(prefix, upper, j, r):
    """Choose a small cover deterministically for a finite illustration."""
    available = []
    for t in upper:
        sh = set(it.combinations(t, j))
        if sh <= prefix:
            available.append((t, sh))
    chosen = set()
    missing = prefix.copy()
    while missing:
        t, sh = max(available, key=lambda a: len(a[1] & missing))
        require(bool(sh & missing), "uncovered prefix")
        missing -= sh
        chosen.add(t)
    require(all(len(t) == r for t in chosen), "cover degree")
    return chosen


def finish(h, entry):
    """Execute the exact prefix-and-cover step on small feasible instances."""
    r = len(h)-1
    letters = h[1]-1
    ordered = [monomials(letters, d) for d in range(r+1)]
    layers = [set() for _ in h]
    old = set()
    for i in range(entry):
        size = h[i]-(h[i-1] if i else 0)
        require(0 <= size <= len(ordered[i]), "first difference exceeds alphabet")
        current = set(ordered[i][:size])
        require(shadow(current) <= old, "first differences not closed")
        for j in range(i, r+1):
            layers[j].update((0,)*(j-i)+u for u in current)
        old = current
    for j in range(entry, r+1):
        target = h[j]
        require(len(layers[j]) <= target, "cover overfill")
        prefix = set()
        for t in ordered[j]:
            if len(layers[j] | prefix) == target:
                break
            prefix.add(t)
        require(len(layers[j] | prefix) == target and
                shadow(prefix) <= layers[j-1], "layer does not fit")
        tops = prefix if j == r else test_cover(prefix, ordered[r], j, r)
        for k in range(j, r+1):
            layers[k].update(w for t in tops for w in it.combinations(t, k))
    for i, layer in enumerate(layers):
        require(len(layer) == h[i], "layer size")
        if i:
            require(shadow(layer) == layers[i-1], "impure layer")
    vectors = [tuple(m.count(i) for i in range(letters+1)) for m in layers[-1]]
    check_ideal(vectors, h)
    return len(vectors)


def finite_field_tests():
    """Check the odd-sum estimate on all nonempty projective restrictions."""
    restrictions = 0
    for q, r in ((2, 3), (3, 2)):
        space = tuple(it.product(range(q), repeat=r))
        zero = (0,)*r
        directions = [x for x in space if next((a for a in x if a), 0) == 1]
        for mask in range(1, 1 << len(directions)):
            v = {tuple((a*t) % q for a in x)
                 for j, x in enumerate(directions) if mask & (1 << j)
                 for t in range(1, q)}
            laws = [{zero: 1}]
            for length in range(1, 9):
                nxt = Counter()
                for x, w in laws[-1].items():
                    for y in v:
                        nxt[tuple((a+b) % q for a, b in zip(x, y))] += w
                laws.append(nxt)
                if length % 2 == 0:
                    hits = sum(laws[-2][x] for x in v)
                    pairs = sum(a*a for a in laws[length//2].values())
                    require(hits == pairs == nxt[zero], "sum collision")
                    require(hits*len(space) >= len(v)**length, "odd-sum deficit")
            restrictions += 1
    print("Odd-sum counts on binary and ternary point sets", restrictions)
    profiles = 0
    for q, r, affine in it.product((2, 3, 5), (12, 20), (False, True)):
        m = q**(r-1) if affine else (q**r-1)//(q-1)
        f = [1]
        for i in range(r):
            inside = ((0 if not i else q**(i-1)) if affine
                      else (q**i-1)//(q-1))
            count, rem = divmod(f[-1]*(m-inside), i+1)
            require(rem == 0, "nonintegral point count")
            f.append(count)
        h = h_from_f(f)
        transform_check(f, h, m)
        g = [1]+[y-x for x, y in zip(h, h[1:])]
        for j in range(r//2, r):
            low, high = 0, m+1
            while high-low > 1:
                u = (high+low)//2
                if math.comb(u+j-1, j) <= g[j]:
                    low = u
                else:
                    high = u
            require(0 < g[j+1] <= math.comb(low+j, j+1), "point capacity")
        profiles += 1
    print("Projective and affine exact layer profiles", profiles)


def rejection_tests():
    """Require each corrupted certificate to fail for its intended reason."""
    def rejected(name, reason, func, *args):
        try:
            func(*args)
        except Invalid as error:
            require(str(error) == reason, "unexpected rejection for "+name)
            print("REJECT", name)
        else:
            raise Invalid("false certificate passed: "+name)

    fake = parse_tops(WHEEL_TOPS)
    fake[0] = (0, 0, 2, 4)
    rejected("same-degree forged top", "wrong shadows",
             check_ideal, fake, (1, 4, 10, 20, 28, 28, 14))
    bad_cost = dict(EIGHT[3])
    bad_cost[7] = (3, 5)
    rejected("forged firing cost", "extra cost mismatch",
             check_masks, EIGHT[0], 8, bad_cost)
    require(rank(projected(WHEEL[0], 7)) == 3, "control needs full rank")
    rejected("full-rank mask passed off as deficient", "odd projection",
             check_masks, WHEEL[0], 4, {7: cost(WHEEL[0], 7)})
    rejected("rank lost in residual", "deficient residual",
             h_residual, [3, 5, 6], 3)
    rejected("tampered h-vector", "difference transform",
             transform_check, (1, 3, 3), (1, 1, 2), 3)
    rejected("impossible terminal count", "cover overfill",
             finish, (1, 6, 21, 46, 1), 3)


def main():
    audit()
    all_hosts()
    complete_slopes()
    finite_field_tests()
    shadow_check()
    for n, entry in ((5, 3), (6, 4)):
        h = h_from_f(complete_counts(n))
        print("Prefix and cover K"+str(n), "tops", finish(h, entry))
    edges = [(i, j) for i in range(4) for j in range(4, 8)]
    h = binary_h(incidence(edges))
    require(h == (1, 9, 45, 165, 459, 963, 1383, 1071), "bipartite h")
    print("Prefix and cover K4,4 with a final drop, tops", finish(h, 5))
    four_row_census()
    local_certificates()
    rejection_tests()
    print("PASS")


if __name__ == "__main__":
    main()

