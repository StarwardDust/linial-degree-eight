"""Exact connected domination on the two rings, Python 3.10+, standard library.

    python ring_dp8.py                 # audit examples
    python ring_dp8.py 2 3 7 --counts  # full counts of minimum vertex sets

All pieces are built from the edge rules, without the earlier verifier.
Retain a boundary (ordered vertices on which future edges may land). A state
stores whether a selected component has completely left the boundary, plus a
tuple with one entry per boundary vertex:
   -1 = unselected, not dominated yet
    0 = unselected, already dominated
   >0 = selected, equal numbers denoting the same connected component.
An interior undominated vertex can never be repaired. A component no longer
touching the boundary cannot be joined to another one. Keep such a component
only if it is the sole component, and then disallow future selections.
Otherwise all continuations depend only on the state. For each state keep
the least size and number of attaining subsets. Pieces are vertex-disjoint,
so sizes add and counts multiply when joining. Tied counts add. All subsets
are counted on the fixed vertex set, with no quotient by graph symmetries.

Neither the local optima, the selection of any root or portal, nor the number
of cross edges used are prescribed. The predicted formulas occur only in
check(), after optimization. This finite audit complements the general proof.

How the *predicted* number of minimum connected dominating sets is obtained:
At equality in the proof, exactly k-1 cross edges have both endpoints selected
and there are no unused selected portals. The omitted edge has k choices.
For k=2 the two distinct cross edges still give two different choices.
Each of the 2k rooted arms can independently take any optimal local set
(625 for A, 108 for B). For A the two extra central vertices are one each
from X and Y, giving 9 choices. For B they are either z plus any of the
six vertices of X and Y, or one each from X and Y. Even a nonadjacent
pair x_i,y_i is connected through a selected portal. Thus there are 15
choices for B. The counts are k*(9*625**2)**k and k*(15*108**2)**k.
These count vertex sets, not spanning trees. The DP also solves k=2, where
the edges v_1 u_2 and v_2 u_1 are different despite joining the same blocks.
"""
from argparse import ArgumentParser
from itertools import combinations

ACCEPT = (True, ())


def relax(table, key, size, count):
    old = table.get(key)
    if old is None or size < old[0]:
        table[key] = (size, count)
    elif size == old[0]:
        table[key] = (size, count + old[1])


def project(out, closed, marks, keep, size, count):
    retained = tuple(marks[i] for i in keep)
    if marks.count(-1) > retained.count(-1):
        return
    parts = {x for x in marks if x > 0}
    if closed and parts:
        return
    if parts.difference(retained):
        if len(parts) > 1:
            return
        closed = True
    names = {}
    sig = tuple(names.setdefault(x, len(names) + 1) if x > 0 else x
                for x in retained)
    relax(out, (closed, sig), size, count)


def local(n, edges, keep):
    """Enumerate *every* subset of a small piece using bit masks."""
    adj = [0] * n
    for u, v in edges:
        if u == v or adj[u] & (1 << v):
            raise ValueError("non-simple edge")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    out = {}
    boundary = sum(1 << v for v in keep)
    all_bits = (1 << n) - 1
    for mask in range(1 << n):
        todo = mask
        covered = mask
        while todo:
            bit = todo & -todo
            covered |= adj[bit.bit_length() - 1]
            todo ^= bit
        if covered | boundary != all_bits:
            continue
        marks = [0 if covered & (1 << i) else -1 for i in range(n)]
        todo, component = mask, 0
        while todo:
            component += 1
            pending = todo & -todo
            while pending:
                bit = pending & -pending
                i = bit.bit_length() - 1
                marks[i] = component
                todo ^= bit
                pending = (pending ^ bit) | (adj[i] & todo)
        project(out, False, marks, keep, mask.bit_count(), 1)
    return out


def join(left, right, edges, keep):
    """Edge endpoints and keep use indices into concatenated boundaries."""
    out = {}
    for (ca, a), (cost_a, ways_a) in left.items():
        for (cb, b), (cost_b, ways_b) in right.items():
            if ca and cb:
                continue
            marks = list(a) + [x + len(a) if x > 0 else x for x in b]
            for i, j in edges:
                x, y = marks[i], marks[j]
                if x > 0 and y > 0:
                    if x != y:
                        marks = [x if z == y else z for z in marks]
                elif x > 0:
                    marks[j] = 0
                elif y > 0:
                    marks[i] = 0
            project(out, ca or cb, marks, keep, cost_a + cost_b, ways_a * ways_b)
    return out


def arm(family):
    # Vertex 0 is the root. Each other vertex has a one- or two-element label.
    q = 5 if family == 'A' else 4
    singles = list(range(1, q + 1))
    pairs = list(combinations(singles, 2)) if q == 5 else [
        (1, 2), (3, 4), (1, 3), (2, 4), (1, 4), (2, 3), (1, 2), (3, 4)]
    edges = list(combinations([0] + singles, 2))
    start = 1 + q
    for i, p in enumerate(pairs):
        edges.extend((start + i, s) for s in p)
        for j in range(i):
            if (set(p).intersection(pairs[j]) if q == 5 else i // 2 != j // 2):
                edges.append((start + j, start + i))
    return local(start + len(pairs), edges, (0,))


def block(family, branch):
    # Central order u,v,x1,x2,x3,y1,y2,y3[,z]. Roots belong to arms.
    n = 8 if family == 'A' else 9
    missing = set() if family == 'A' else {(0,8), (1,8), (2,5), (3,6), (4,7)}
    core = local(n, set(combinations(range(n), 2)) - missing, tuple(range(n)))
    both = join(branch, branch, (), (0, 1))
    attach = [(n, i) for i in (2, 3, 4)] + [(n+1, i) for i in (5, 6, 7)]
    if family == 'B':
        attach += [(n, 8), (n+1, 8)]
    return join(core, both, attach, (0, 1))


def solve(family, targets):
    branch = arm(family)
    empty = {(False, ()): (0, 1)}
    free = join(branch, empty, (), ())[ACCEPT]
    rooted = join({k:v for k,v in branch.items() if k[1][0] > 0},
                  empty, (), ())[ACCEPT]
    unit = block(family, branch)
    path = unit
    values = {}
    for k in range(2, max(targets) + 1):
        # Remaining vertices are u of the first block and v of the last.
        path = join(path, unit, ((1, 2),), (0, 3))
        if k in targets:
            values[k] = join(path, empty, ((1, 0),), ())[ACCEPT]
    return free, rooted, values


def check(family, targets, full):
    free, rooted, values = solve(family, targets)
    print(f'{family} arm (size, count): unrestricted={free}, rooted={rooted}')
    n, p, h, side, central = ((40, 14, 5, 625, 9) if family == 'A'
                              else (35, 12, 4, 108, 15))
    if (free, rooted) != ((h - 1, side), (h, side)):
        raise AssertionError((family, free, rooted))
    for k, (size, ways) in values.items():
        if (size, ways) != (p*k - 2, k * (side*side*central)**k):
            raise AssertionError((family, k, size, ways))
        amount = str(ways) if full else f'{k} * {side*side*central}^{k}'
        print(f'{family}{k}: n={n*k}, gamma_c={size}, max_leaves={n*k-size}, '
              f'minimum_CDS_count={amount} [checked]')


if __name__ == '__main__':
    ap = ArgumentParser(description='Exact connected domination DP for two rings')
    ap.add_argument('blocks', type=int, nargs='*', default=[2, 3, 12, 30, 100])
    ap.add_argument('--counts', action='store_true', help='print counts in decimal')
    args = ap.parse_args()
    if min(args.blocks) < 2:
        ap.error('Use k >= 2. With one block the portal edge is repeated.')
    for name in ('A', 'B'):
        check(name, set(args.blocks), args.counts)
