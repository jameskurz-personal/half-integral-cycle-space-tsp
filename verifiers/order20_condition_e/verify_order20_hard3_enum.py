"""Exhaustive pattern enumeration for the 3 hard order-20 shores (26/88 pairs).

Pure Python standard library implementation (no third-party dependencies).
For each of the 3 shores where every two-cycle 2-factor has d_G(C_odd) = 5
(s10_0, s12_4, s12_11), exhaustively enumerates every valid pair (T, N) where:
  - T subset V(S2) has odd size 5 <= |T| <= |S1| = 20 - |S2|,
  - N is a perfect matching of S2 \\ T using non-edges of G[S2] (simplicity of H).

Tests both the literal Condition E criterion (bridgeless complement H - M',
equivalently |T cap O| + |delta_N(O)| = 1 for every odd cycle O of a two-cycle
2-factor) and the stronger connected-bridgeless criterion. Certifies 0 survivors
on all 3 shores, reproducing the exact counts (3087, 56952, 56950) of Section 8.1.
"""

from __future__ import annotations

import itertools
import sys
import time

from verify_order20_shores import HARD_SHORE_IDS, SHORES, build_shore, enumerate_two_factors

EXPECTED_PATTERNS = {
    "s10_0": 3087,
    "s12_4": 56952,
    "s12_11": 56950,
}


def three_vertex_quotient_good(
    c_odd: frozenset[int],
    c_even: frozenset[int],
    t_lookup: set[int],
    matching: list[tuple[int, int]],
    require_connected: bool,
) -> bool:
    """Check whether the 3-vertex contraction Q on {S1, C_odd, C_even} is good.

    In a loopless 3-vertex multigraph, a bridge exists iff some vertex has degree 1.
    Since deg_Q(S1) = |T| >= 5 and deg_Q(C_even) is even:
      - Q is bridgeless iff deg_Q(C_odd) != 1.
      - Q is connected and bridgeless iff deg_Q(C_odd) != 1 and deg_Q(C_even) != 0.
    """
    deg_odd = sum(1 for v in c_odd if v in t_lookup) + sum(
        1 for a, b in matching if (a in c_odd) != (b in c_odd)
    )
    if deg_odd == 1:
        return False
    if require_connected:
        deg_even = sum(1 for v in c_even if v in t_lookup) + sum(
            1 for a, b in matching if (a in c_even) != (b in c_even)
        )
        if deg_even == 0:
            return False
    return True


def iter_patterns(shore: list[set[int]], n_s1: int):
    """Yield every valid (T, N) pair on S2 with |T| odd, 5 <= |T| <= n_s1."""
    n_s2 = len(shore)
    verts = list(range(n_s2))
    comp = [sorted(v for v in verts if v != u and v not in shore[u]) for u in verts]

    for k in range(5, min(n_s1, n_s2) + 1, 2):
        for t_set in itertools.combinations(verts, k):
            t_mask = 0
            for v in t_set:
                t_mask |= 1 << v
            rest_mask = ((1 << n_s2) - 1) ^ t_mask

            def rec(unmatched_mask: int, acc: list[tuple[int, int]]):
                if unmatched_mask == 0:
                    yield acc
                    return
                lsb = unmatched_mask & -unmatched_mask
                a = lsb.bit_length() - 1
                rem_a = unmatched_mask ^ lsb
                for b in comp[a]:
                    bit_b = 1 << b
                    if rem_a & bit_b:
                        yield from rec(rem_a ^ bit_b, acc + [(a, b)])

            for matching in rec(rest_mask, []):
                yield t_set, matching


def main() -> int:
    t0 = time.time()
    for sid, h, g6, edge, is_double, _, _ in SHORES:
        if sid not in HARD_SHORE_IDS:
            continue
        _, shore, b2 = build_shore(g6, edge, is_double)
        n_s2 = len(shore)
        n_s1 = 20 - n_s2
        factors = enumerate_two_factors(shore, b2)
        two_cyc = [c for c in factors if len(c) == 2]
        pairs = []
        for cyc in two_cyc:
            c_odd = [c for c in cyc if len(c) % 2 == 1][0]
            c_even = [c for c in cyc if len(c) % 2 == 0][0]
            pairs.append((c_odd, c_even))
        distinct_odds = {co for co, _ in pairs}
        assert len(distinct_odds) == 4 and all(len(o) == 5 for o in distinct_odds)

        total = 0
        surv_literal = 0
        surv_connected = 0
        for t_set, matching in iter_patterns(shore, n_s1):
            total += 1
            t_lookup = set(t_set)
            if not any(three_vertex_quotient_good(co, ce, t_lookup, matching, False) for co, ce in pairs):
                surv_literal += 1
            if not any(three_vertex_quotient_good(co, ce, t_lookup, matching, True) for co, ce in pairs):
                surv_connected += 1

        exp = EXPECTED_PATTERNS[sid]
        assert total == exp, f"{sid}: expected {exp} patterns, enumerated {total}"
        assert surv_literal == 0, f"{sid}: found {surv_literal} literal survivors"
        assert surv_connected == 0, f"{sid}: found {surv_connected} connected survivors"
        print(
            f"{sid:6s} |S1|={n_s1} |S2|={n_s2:2d} patterns={total:6d} "
            f"survivors(literal)={surv_literal} survivors(connected)={surv_connected}"
        )

    print(f"PASS: all 3 hard shores (26/88 pairs) have 0 survivors ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
