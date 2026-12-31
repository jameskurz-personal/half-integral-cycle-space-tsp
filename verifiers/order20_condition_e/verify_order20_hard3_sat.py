"""Independent SAT verification (PySAT / CaDiCaL) for the 3 hard order-20 shores.

Encodes the exact necessary conditions from Section 8.1 directly as a Boolean
satisfiability instance on 20 vertices:
  - One binary variable per available matching edge on K_20 excluding E(G[S2]),
  - Exactly one incident matching edge at each of the 20 vertices,
  - At least five matching edges crossing between S1 and S2,
  - Exactly one matching edge leaving each odd cycle O in O(S2).

Certifies UNSAT on all 3 hard shores (s10_0, s12_4, s12_11).
Requires `python-sat` (`pip install python-sat`).
"""

from __future__ import annotations

import sys

from verify_order20_shores import HARD_SHORE_IDS, SHORES, build_shore, enumerate_two_factors


def main() -> int:
    try:
        from pysat.card import CardEnc, EncType
        from pysat.formula import CNF, IDPool
        from pysat.solvers import Solver
    except ImportError as exc:
        print(f"ERROR: python-sat is required for SAT verification: {exc}", file=sys.stderr)
        return 2

    for sid, h, g6, edge, is_double, _, _ in SHORES:
        if sid not in HARD_SHORE_IDS:
            continue
        _, shore, b2 = build_shore(g6, edge, is_double)
        n_s2 = len(shore)
        n_total = 20
        s2_nodes = set(range(n_s2))
        s1_nodes = set(range(n_s2, n_total))

        factors = enumerate_two_factors(shore, b2)
        two_cyc = [c for c in factors if len(c) == 2]
        odd_sets = sorted(
            {frozenset([c for c in cyc if len(c) % 2 == 1][0]) for cyc in two_cyc},
            key=lambda s: sorted(s),
        )

        vpool = IDPool()
        cnf = CNF()
        edge_vars: dict[tuple[int, int], int] = {}
        inc: dict[int, list[int]] = {v: [] for v in range(n_total)}
        cross_vars: list[int] = []

        for u in range(n_total):
            for v in range(u + 1, n_total):
                if u in s2_nodes and v in s2_nodes and v in shore[u]:
                    continue
                var = vpool.id((u, v))
                edge_vars[(u, v)] = var
                inc[u].append(var)
                inc[v].append(var)
                if (u in s2_nodes) != (v in s2_nodes):
                    cross_vars.append(var)

        # Perfect matching on all 20 vertices
        for v in range(n_total):
            cnf.extend(CardEnc.equals(lits=inc[v], bound=1, vpool=vpool, encoding=EncType.seqcounter).clauses)

        # At least 5 matching edges between S1 and S2
        cnf.extend(CardEnc.atleast(lits=cross_vars, bound=5, vpool=vpool, encoding=EncType.seqcounter).clauses)

        # Exactly 1 matching edge leaving each odd cycle O in O(S2)
        for odd_o in odd_sets:
            cut_lits = [
                var for (u, v), var in edge_vars.items() if (u in odd_o) != (v in odd_o)
            ]
            cnf.extend(CardEnc.equals(lits=cut_lits, bound=1, vpool=vpool, encoding=EncType.seqcounter).clauses)

        with Solver(name="cadical195", bootstrap_with=cnf.clauses) as solver:
            sat = solver.solve()
        assert not sat, f"{sid}: unexpected SAT assignment found!"
        print(
            f"{sid:6s} |S1|={len(s1_nodes)} |S2|={n_s2:2d} "
            f"vars={len(edge_vars):3d} clauses={len(cnf.clauses):5d} -> UNSAT"
        )

    print("PASS: all 3 hard shores certified UNSAT independently by CaDiCaL.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
