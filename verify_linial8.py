"""Finite checks for the two degree-eight Linial constructions. Python 3.10+, no packages.
Run: python verify_linial8.py
     python verify_linial8.py --blocks 7 --family 35 --prefix example
The optional prefix writes a graph, a connected dominating set and an attaining tree.
The argument for arbitrarily many blocks is in the accompanying note.
"""
from itertools import combinations, product
from collections import Counter, deque
from argparse import ArgumentParser
from pathlib import Path


def check(test, msg):
    if not test:
        raise AssertionError(msg)


class Graph:
    def __init__(self, n):
        self.a = [set() for _ in range(n)]
        self.V = set(range(n))

    def join(self, i, j):
        check(i != j and j not in self.a[i], ("bad edge", i, j))
        self.a[i].add(j)
        self.a[j].add(i)

    def clique(self, vertices, exclude=()):
        excluded = {frozenset(e) for e in exclude}
        for i, j in combinations(vertices, 2):
            if frozenset((i, j)) not in excluded:
                self.join(i, j)

    def edges(self):
        return {(x, y) for x in self.V for y in self.a[x] if x < y}

    def connected(self, selected):
        if not selected:
            return False
        seen = {min(selected)}
        q = deque(seen)
        while q:
            v = q.popleft()
            for w in self.a[v]:
                if w in selected and w not in seen:
                    seen.add(w)
                    q.append(w)
        return seen == selected

    def cds(self, selected):
        return self.connected(selected) and all(self.a[v] & selected for v in self.V - selected)


def arm(b):
    # Local IDs: 0 = root, 1..q = labels, q+1 onward = pair vertices.
    q = {40: 5, 35: 4}[b]
    labels = range(1, q + 1)
    if b == 40:
        pairs = list(combinations(labels, 2))
    else:
        pairs = [(1,2), (3,4), (1,3), (2,4), (1,4), (2,3), (1,2), (3,4)]
    g = Graph(1 + q + len(pairs))
    g.clique(range(1 + q))
    for i, xy in enumerate(pairs):
        for j in xy:
            g.join(q+1+i, j)
    for i, j in combinations(range(len(pairs)), 2):
        if (bool(set(pairs[i]) & set(pairs[j])) if b == 40 else i//2 != j//2):
            g.join(q+1+i, q+1+j)
    return g, set(range(q))  # root and all but the last singleton


def core(b):
    # u,v are 0,1. X=2..4, Y=5..7. For b=35, z=8. Roots are last.
    m = {40: 10, 35: 11}[b]
    g = Graph(m)
    a, c = m-2, m-1
    if b == 40:
        g.clique(range(8))
        extras = {2, 5}
    else:
        g.clique(range(2,9), [(2,5),(3,6),(4,7)])
        g.join(0,1)
        for i, j in product([0,1], range(2,8)):
            g.join(i, j)
        g.join(8, a)
        g.join(8, c)
        extras = {2, 8}
    for i in range(3):
        g.join(a, 2+i)
        g.join(c, 5+i)
    return g, (a,c), extras


def audit_local(b):
    a, pick = arm(b)
    costs = Counter()
    for mask in range(1 << (len(a.V)-1)):
        d = {0} | {i for i in a.V if i and mask & (1 << (i-1))}
        if a.cds(d):
            costs[len(d)] += 1
    expected = {35:4,40:5}[b]
    check(a.cds(pick) and min(costs) == expected == len(pick), "arm")
    c, roots, add = core(b)
    counts = []
    for portals in ({0}, {1}, {0,1}):
        fixed = set(roots) | portals
        interior = c.V - set(roots) - {0,1}
        # Even if portals can talk via the exterior, they are already adjacent.
        # Demand just connectivity for this lower-bound check, not domination.
        ways = Counter()
        for k in range(len(interior)+1):
            for sub in combinations(interior, k):
                if c.connected(fixed | set(sub)):
                    ways[k] += 1
        check(min(ways) == 2 and c.cds(fixed | add), "core")
        counts.append(ways[2])
    print(f"b={b}: rooted minimum {min(costs)}, optimal sets {costs[min(costs)]}, "
          f"minimum core extras 2, choices {counts} for u, v, uv.")


def build(b, k):
    check(k >= 2, "use at least 2 blocks")
    g = Graph(b*k)
    c, roots, add = core(b)
    a, pick = arm(b)
    d = set()
    for i in range(k):
        off = i*b
        for x,y in c.edges():
            g.join(off+x, off+y)
        d.update(off+x for x in add)
        cur = off + len(c.V)
        for r in roots:
            mapping = [off+r] + list(range(cur, cur+len(a.V)-1))
            cur += len(a.V)-1
            for x,y in a.edges():
                g.join(mapping[x], mapping[y])
            d.update(mapping[x] for x in pick)
        check(cur == off+b, "vertex count")
        x,y = off+1, b*((i+1) % k)
        g.join(x,y)
        if i != k-1:
            d.update((x,y))
    return g,d


def attaining_tree(g,d):
    t = Graph(len(g.V))
    seen = {min(d)}
    q = deque(seen)
    while q:
        v = q.popleft()
        for w in sorted((g.a[v] & d) - seen):
            seen.add(w)
            q.append(w)
            t.join(v,w)
    check(seen == d, "disconnected witness")
    for w in g.V - d:
        t.join(w, min(g.a[w] & d))
    check(t.connected(t.V) and len(t.edges()) == len(g.V)-1, "not a tree")
    check(t.edges() <= g.edges(), "extra edge")
    check({v for v in t.V if len(t.a[v]) > 1} == d, "internal set")
    return t


def audit(b,k,prefix):
    g,d = build(b,k)
    hist = Counter(map(len,g.a))
    target = {35: {8:35*k}, 40: {8:30*k, 9:10*k}}[b]
    check(hist == target and g.connected(g.V), "degree or connectivity")
    check(g.cds(d) and len(d) == {35:12,40:14}[b]*k-2, "domination")
    t = attaining_tree(g,d)
    leaves = sum(len(nbs)==1 for nbs in t.a)
    check(leaves == {35:23,40:26}[b]*k+2, "leaf count")
    print(f"b={b} k={k}: n={len(g.V)} m={len(g.edges())} degrees={dict(hist)} "
          f"|D|={len(d)} leaves={leaves} three_times_gap={2*b*k-3*leaves}")
    if prefix:
        for name, obj in [('graph',g), ('tree',t)]:
            path = Path(f"{prefix}-{b}-{k}-{name}.txt")
            with path.open('x', encoding='ascii') as f:
                print(len(obj.V),len(obj.edges()),file=f)
                for x,y in sorted(obj.edges()):
                    print(x,y,file=f)
        with Path(f"{prefix}-{b}-{k}-cds.txt").open('x', encoding='ascii') as f:
            print(*sorted(d),file=f)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", type=int, help="number of blocks, at least 2")
    parser.add_argument("--family", type=int, choices=[35,40])
    parser.add_argument("--prefix", help="export zero-based edge lists and witness, new files only")
    opts = parser.parse_args()
    if opts.prefix and opts.blocks is None:
        parser.error("--prefix requires --blocks")
    for b in ([opts.family] if opts.family else [40,35]):
        audit_local(b)
        for k in ([opts.blocks] if opts.blocks is not None else [2,3,4,7,12,30,100]):
            audit(b,k,opts.prefix)
    print("All finite checks passed.")
