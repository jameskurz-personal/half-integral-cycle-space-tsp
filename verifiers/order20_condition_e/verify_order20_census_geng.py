"""Optional shore-census recount using nauty's `geng`.

Pure Python standard library plus nauty's `geng` on PATH (no third-party Python
packages required). Independently enumerates all non-Hamiltonian candidate shores
(bridgeless cubic base of order h in {6, 8, 10, 12} with one marked edge
subdivided by b2, simple except for at most one parallel copy of the marked edge),
confirms the counts (0, 0, 2, 13) = (0, 0, 2+0, 11+2), and checks exact
isomorphism against the 15 shores tabulated in `verify_order20_shores.py`.
"""

from __future__ import annotations

import shutil
import subprocess
import sys
import time

from verify_order20_shores import (
    SHORES,
    are_marked_isomorphic,
    build_shore,
    decode_graph6,
    has_hamilton_cycle,
    is_bridgeless_connected,
)

EXPECTED_COUNTS = {
    6: (0, 0),
    8: (0, 0),
    10: (2, 0),
    12: (11, 2),
}


def run_geng(args: list[str]) -> list[list[set[int]]]:
    proc = subprocess.run(["geng", "-cq"] + args, capture_output=True, text=True, check=True)
    return [decode_graph6(line) for line in proc.stdout.split()]


def enumerate_nonham_shores(h: int) -> list[tuple[str, list[set[int]]]]:
    candidates: list[tuple[str, list[set[int]]]] = []
    for base in run_geng(["-d3", "-D3", str(h)]):
        for u in range(h):
            for v in base[u]:
                if u < v:
                    shore = [set(nbrs) for nbrs in base]
                    shore[u].remove(v)
                    shore[v].remove(u)
                    shore.append({u, v})
                    shore[u].add(h)
                    shore[v].add(h)
                    candidates.append(("simple", shore))
    m_double = (3 * h - 2) // 2
    for base in run_geng(["-d2", "-D3", str(h), f"{m_double}:{m_double}"]):
        deg2 = [x for x, nbrs in enumerate(base) if len(nbrs) == 2]
        if len(deg2) == 2 and deg2[1] in base[deg2[0]]:
            shore = [set(nbrs) for nbrs in base]
            shore.append({deg2[0], deg2[1]})
            shore[deg2[0]].add(h)
            shore[deg2[1]].add(h)
            candidates.append(("double", shore))

    keep: list[tuple[str, list[set[int]]]] = []
    for kind, shore in candidates:
        if not is_bridgeless_connected(shore):
            continue
        if has_hamilton_cycle(shore, h):
            continue
        if any(k2 == kind and are_marked_isomorphic(shore, h, s2, h) for k2, s2 in keep):
            continue
        keep.append((kind, shore))
    return keep


def main() -> int:
    if shutil.which("geng") is None:
        print("ERROR: nauty `geng` binary not found on PATH.", file=sys.stderr)
        return 2

    t0 = time.time()
    all_found: list[tuple[list[set[int]], int]] = []
    for h in (6, 8, 10, 12):
        t1 = time.time()
        found = enumerate_nonham_shores(h)
        n_simple = sum(1 for k, _ in found if k == "simple")
        n_double = sum(1 for k, _ in found if k == "double")
        assert (n_simple, n_double) == EXPECTED_COUNTS[h], (
            f"Base order {h}: expected {EXPECTED_COUNTS[h]}, got {(n_simple, n_double)}"
        )
        print(
            f"base order {h:2d}: {len(found):2d} non-Hamiltonian shores "
            f"(simple={n_simple:2d}, double={n_double}) [{time.time()-t1:.2f}s]"
        )
        all_found.extend((s, h) for _, s in found)

    tabulated = []
    for _, _, g6, edge, is_double, _, _ in SHORES:
        _, shore, b2 = build_shore(g6, edge, is_double)
        tabulated.append((shore, b2))

    assert len(all_found) == len(tabulated) == 15
    for idx, (tab_g, tab_b2) in enumerate(tabulated):
        matches = [
            j
            for j, (gen_g, gen_b2) in enumerate(all_found)
            if len(gen_g) == len(tab_g) and are_marked_isomorphic(tab_g, tab_b2, gen_g, gen_b2)
        ]
        assert len(matches) == 1, f"Tabulated shore #{idx} matched {len(matches)} census graphs"

    print(f"PASS: census confirmed 15/15 shores match Section 8.1 ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
