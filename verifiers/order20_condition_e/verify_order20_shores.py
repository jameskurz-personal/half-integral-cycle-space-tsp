"""Verify the 15 non-Hamiltonian larger shores for the order-20 Condition E check.

Pure Python standard library implementation (no third-party dependencies).
Rebuilds all 15 candidate larger shores (2 of order 11 from 10-vertex cubic bases,
and 13 of order 13 from 12-vertex cubic bases: 11 simple, 2 with a doubled marked
edge) from their graph6 encodings in Section 8.1, and verifies:
  1. Each shore is simple, connected, bridgeless, and non-Hamiltonian.
  2. All 15 shores are pairwise non-isomorphic (preserving the degree-2 vertex b2).
  3. Exact two-cycle 2-factor counts and minimum d_G(C_odd) match Section 8.1.
  4. Twelve of the fifteen shores (62 of 88 shore pairs) have a two-cycle 2-factor
     with d_G(C_odd) = 3, closing immediately by the atom cut bound 3 + 1 = 4 < 6.
"""

from __future__ import annotations

import itertools
import sys
from collections import deque

# (id, base_order, graph6, marked_edge, is_double, expected_two_cyc, expected_min_dG)
SHORES = [
    ("s10_0", 10, "ICOf@pSb?", (0, 3), False, 4, 5),
    ("s10_1", 10, "ICQRD_kQ_", (2, 8), False, 4, 3),
    ("s12_0", 12, "K?AEEDcF@oF?", (5, 8), False, 8, 3),
    ("s12_1", 12, "K?`@E`gFCKEO", (0, 4), False, 5, 3),
    ("s12_2", 12, "K?`@E`gFCKEO", (0, 10), False, 6, 3),
    ("s12_3", 12, "K?`@E`gFCKEO", (2, 6), False, 6, 3),
    ("s12_4", 12, "K?`@E`gFCKEO", (2, 8), False, 4, 5),
    ("s12_5", 12, "K?`@EQgLAcAo", (3, 11), False, 6, 3),
    ("s12_6", 12, "K?`@EQK[?kEO", (1, 5), False, 4, 3),
    ("s12_7", 12, "K?`@CrGT@KEO", (1, 5), False, 4, 3),
    ("s12_8", 12, "K?`@CrGT@KEO", (3, 9), False, 4, 3),
    ("s12_9", 12, "K?`CRAWK`gGg", (2, 10), False, 6, 3),
    ("s12_10", 12, "K?`CPagWagAg", (2, 9), False, 4, 3),
    ("s12_11", 12, "K?`@C`oD`WHO", (0, 7), True, 4, 5),
    ("s12_12", 12, "K?`@C`SR@cDO", (0, 7), True, 8, 3),
]

HARD_SHORE_IDS = ("s10_0", "s12_4", "s12_11")


def decode_graph6(g6: str) -> list[set[int]]:
    """Decode a standard graph6 string (n <= 62) into an adjacency-set list."""
    raw = [ord(c) - 63 for c in g6.strip()]
    n = raw[0]
    assert 0 <= n <= 62, f"Unsupported graph6 order {n}"
    bits: list[int] = []
    for val in raw[1:]:
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    adj: list[set[int]] = [set() for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].add(j)
                adj[j].add(i)
            idx += 1
    return adj


def build_shore(g6: str, marked_edge: tuple[int, int], is_double: bool):
    """Build adjacency sets for base graph K and subdivided shore S2 with vertex b2."""
    base = decode_graph6(g6)
    n = len(base)
    u, v = marked_edge
    assert v in base[u], f"Marked edge {marked_edge} missing from {g6}"
    shore = [set(nbrs) for nbrs in base]
    if not is_double:
        shore[u].remove(v)
        shore[v].remove(u)
    b2 = n
    shore.append({u, v})
    shore[u].add(b2)
    shore[v].add(b2)
    return base, shore, b2


def connected_components(adj: list[set[int]]) -> list[frozenset[int]]:
    """Return connected components of an undirected graph given as adjacency sets."""
    n = len(adj)
    seen = [False] * n
    comps: list[frozenset[int]] = []
    for start in range(n):
        if seen[start]:
            continue
        q = deque([start])
        seen[start] = True
        comp = {start}
        while q:
            u = q.popleft()
            for v in adj[u]:
                if not seen[v]:
                    seen[v] = True
                    comp.add(v)
                    q.append(v)
        comps.append(frozenset(comp))
    return comps


def is_connected_ignoring_edge(adj: list[set[int]], skip_u: int, skip_v: int) -> bool:
    """Return True iff the graph stays connected after removing edge (skip_u, skip_v)."""
    n = len(adj)
    seen = [False] * n
    seen[0] = True
    q = deque([0])
    count = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if (u == skip_u and v == skip_v) or (u == skip_v and v == skip_u):
                continue
            if not seen[v]:
                seen[v] = True
                count += 1
                q.append(v)
    return count == n


def is_bridgeless_connected(adj: list[set[int]]) -> bool:
    """Return True iff the graph is connected and has no bridge."""
    if len(connected_components(adj)) != 1:
        return False
    for u, nbrs in enumerate(adj):
        for v in nbrs:
            if u < v and not is_connected_ignoring_edge(adj, u, v):
                return False
    return True


def has_hamilton_cycle(adj: list[set[int]], start: int) -> bool:
    """Check whether adj admits a Hamilton cycle (starting and ending at start)."""
    n = len(adj)
    visited = 1 << start
    full = (1 << n) - 1

    def dfs(curr: int, mask: int) -> bool:
        if mask == full:
            return start in adj[curr]
        for nxt in adj[curr]:
            bit = 1 << nxt
            if not (mask & bit):
                if dfs(nxt, mask | bit):
                    return True
        return False

    return dfs(start, visited)


def enumerate_two_factors(shore: list[set[int]], b2: int) -> list[list[frozenset[int]]]:
    """Return all 2-factors of S2 as lists of vertex sets of their cycles."""
    n = len(shore)
    verts = [x for x in range(n) if x != b2]
    matchings: list[list[tuple[int, int]]] = []

    def backtrack(unmatched: frozenset[int], current: list[tuple[int, int]]) -> None:
        if not unmatched:
            matchings.append(current)
            return
        a = min(unmatched)
        for b in sorted(shore[a]):
            if b in unmatched and b != a and b != b2:
                backtrack(unmatched - {a, b}, current + [(a, b)])

    backtrack(frozenset(verts), [])
    factors: list[list[frozenset[int]]] = []
    for matching in matchings:
        sub = [set(nbrs) for nbrs in shore]
        for u, v in matching:
            sub[u].remove(v)
            sub[v].remove(u)
        assert all(len(nbrs) == 2 for nbrs in sub)
        factors.append(connected_components(sub))
    return factors


def boundary_in_G(shore: list[set[int]], b2: int, subset: frozenset[int]) -> int:
    """Compute d_G(subset) including the bridge incident to b2 if b2 is in subset."""
    cut = 0
    for u in subset:
        for v in shore[u]:
            if v not in subset:
                cut += 1
    return cut + (1 if b2 in subset else 0)


def bfs_distances(adj: list[set[int]], src: int) -> list[int]:
    """Return shortest-path distance from src to every vertex."""
    n = len(adj)
    dist = [-1] * n
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def are_marked_isomorphic(adj1: list[set[int]], b1: int, adj2: list[set[int]], b2: int) -> bool:
    """Exact graph isomorphism test preserving the marked degree-2 vertex b1 -> b2."""
    n = len(adj1)
    if n != len(adj2):
        return False
    d1 = bfs_distances(adj1, b1)
    d2 = bfs_distances(adj2, b2)
    if sorted(d1) != sorted(d2):
        return False
    # Order vertices of adj1 by BFS distance from b1 so every new vertex is adjacent to an already mapped one
    order = sorted(range(n), key=lambda v: (d1[v], v))
    by_dist2: dict[int, list[int]] = {}
    for v in range(n):
        by_dist2.setdefault(d2[v], []).append(v)

    mapping = [-1] * n
    used = [False] * n
    mapping[b1] = b2
    used[b2] = True

    def backtrack(pos: int) -> bool:
        if pos == n:
            return True
        u = order[pos]
        mapped_nbrs = [mapping[w] for w in adj1[u] if mapping[w] != -1]
        for cand in by_dist2[d1[u]]:
            if used[cand]:
                continue
            if len(adj1[u]) != len(adj2[cand]):
                continue
            # Check adjacency consistency against all previously mapped vertices
            if any(w2 not in adj2[cand] for w2 in mapped_nbrs):
                continue
            if any(mapping[w] in adj2[cand] for w in order[:pos] if w not in adj1[u]):
                continue
            mapping[u] = cand
            used[cand] = True
            if backtrack(pos + 1):
                return True
            mapping[u] = -1
            used[cand] = False
        return False

    return backtrack(1)


def main() -> int:
    built: list[tuple[str, list[set[int]], int]] = []
    cut_closed_pairs = 0
    hard_pairs = 0

    for sid, h, g6, edge, is_double, exp_two, exp_min_d in SHORES:
        base, shore, b2 = build_shore(g6, edge, is_double)
        assert len(base) == h
        assert len(shore) == h + 1
        assert all(u not in nbrs for u, nbrs in enumerate(shore))
        assert is_bridgeless_connected(shore)
        assert not has_hamilton_cycle(shore, b2)

        degs = sorted(len(nbrs) for nbrs in shore)
        assert degs == [2] + [3] * h, f"Unexpected degree sequence on {sid}: {degs}"

        factors = enumerate_two_factors(shore, b2)
        two_cyc = [c for c in factors if len(c) == 2]
        assert len(two_cyc) == exp_two, f"{sid}: expected {exp_two} two-cycle factors, got {len(two_cyc)}"

        odd_bounds = []
        for cycles in two_cyc:
            c_odd = [c for c in cycles if len(c) % 2 == 1][0]
            odd_bounds.append(boundary_in_G(shore, b2, c_odd))
        min_d = min(odd_bounds)
        assert min_d == exp_min_d, f"{sid}: expected min d_G(C_odd)={exp_min_d}, got {min_d}"

        pair_mult = 18 if h == 10 else 4
        if min_d == 3:
            cut_closed_pairs += pair_mult
            status = "closed by cut count (3+1=4<6)"
        else:
            assert sid in HARD_SHORE_IDS
            hard_pairs += pair_mult
            status = "hard shore (verified by enum + SAT)"

        built.append((sid, shore, b2))
        print(
            f"{sid:6s} |S2|={h+1:2d} dbl={int(is_double)} "
            f"2cyc={len(two_cyc):2d} min_dG={min_d} pairs={pair_mult:2d} -> {status}"
        )

    for (id1, g1, b1), (id2, g2, b2) in itertools.combinations(built, 2):
        if len(g1) == len(g2):
            assert not are_marked_isomorphic(g1, b1, g2, b2), (
                f"Unexpected isomorphism between {id1} and {id2}"
            )

    assert cut_closed_pairs == 62, f"Expected 62 cut-closed pairs, got {cut_closed_pairs}"
    assert hard_pairs == 26, f"Expected 26 hard pairs, got {hard_pairs}"
    assert cut_closed_pairs + hard_pairs == 88
    print(
        f"PASS: 15 pairwise non-isomorphic shores verified "
        f"({cut_closed_pairs} cut-closed + {hard_pairs} hard = 88 pairs)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
