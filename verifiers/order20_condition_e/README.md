# Order-20 Condition E Verification Scripts

This directory archives the reproducible verification scripts for the finite check at even order 20 in Section 8.1 (Theorem 8.1) of the manuscript. No other proof in the paper uses a computation.

## What is verified

By Lemma 8.2 (proved by hand), any minimal order-20 counterexample to Condition E has a unique bridge separating a Hamiltonian smaller shore S1 (order 7 or 9) from a non-Hamiltonian larger shore S2 (order 13 or 11). Up to isomorphism fixing the bridge vertex, there are 4 shores of order 7, 18 of order 9, 2 non-Hamiltonian shores of order 11, and 13 non-Hamiltonian shores of order 13 (11 from simple 12-vertex cubic bases and 2 from bases with a doubled marked edge), giving 18 * 2 + 4 * 13 = 88 candidate shore pairs.

- **`verify_order20_shores.py`**: Pure Python standard library script (no third-party packages). Rebuilds all 15 non-Hamiltonian larger shores from their graph6 strings, checks simplicity, bridgelessness, non-Hamiltonicity, pairwise non-isomorphism, and two-cycle 2-factor counts, and verifies that 12 of the 15 shores (62 of 88 pairs) close immediately by the cut-count contradiction 3 + 1 = 4 < 6.
- **`verify_order20_hard3_enum.py`**: Pure Python standard library script (no third-party packages). Independent exhaustive enumeration of all admissible matching patterns (T, N) on the remaining 3 hard shores (26 of 88 pairs), reproducing the exact pattern counts 3,087, 56,952, and 56,950 and certifying 0 survivors under both the literal bridgeless definition and the connected-bridgeless definition.
- **`verify_order20_hard3_sat.py`**: Independent second verification using Boolean satisfiability (`python-sat` with CaDiCaL) on the same 3 hard shores, certifying UNSAT directly from the 20-vertex matching and odd-cycle boundary constraints.
- **`verify_order20_census_geng.py`** *(optional, requires nauty's `geng`)*: Pure Python standard library driver calling `geng` to independently recount all non-Hamiltonian shores at base orders 6, 8, 10, and 12 (confirming 0, 0, 2, and 13 = 11 simple + 2 double) and verify a 1-to-1 isomorphism match with the 15 tabulated shores.

## Usage

The core shore and exhaustive-enumeration scripts require only Python 3.10+ (zero external packages):

```sh
python3 verifiers/order20_condition_e/verify_order20_shores.py
python3 verifiers/order20_condition_e/verify_order20_hard3_enum.py
```

If `python-sat` is installed, run the independent SAT verification:

```sh
python3 verifiers/order20_condition_e/verify_order20_hard3_sat.py
```

If `geng` (from `nauty`) is installed on `PATH`, you can also verify the shore census:

```sh
python3 verifiers/order20_condition_e/verify_order20_census_geng.py
```
