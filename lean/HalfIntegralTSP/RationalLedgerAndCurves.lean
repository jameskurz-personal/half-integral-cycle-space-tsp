module
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact Rational Ledger and Coupling Curves for Half-Integral Metric TSP

This module machine-checks over `ℚ` the exact rational constants, mixture identities,
charging inequalities, monotonicity properties, and threshold crossings used in the
four-cut cycle-space coupling method for half-integral subtour points:

1. **Symmetric-star `10/7` coupling:** `S(z)` probabilities, `(4/7) U + (3/7) Y = S(4/7)`,
   expected label load `1/2 + 2*(3/28) = 5/7`, half-integral ratio `10/7`, and the
   doubled-triangle symmetric-star floor `z ≤ 4/7`.
2. **The `ρ(ζ) = (8 - 7ζ) / (5 - 4ζ)` curve on `[13/21, 2/3]`:** exact values at
   `2/3`, `32/49`, `16/25`, `5/8`, `13/21`, strict antitone monotonicity, validity window
   inequalities, and the exact crossing `ζ > 547/869` below `1041/719`.
3. **Bipartite `7/5`, girth-5 `43/31`, and global ratio hierarchy:** complete charging
   table verification across degrees `d = 4, 6, d ≥ 8`, `p = 3` base cases, odd-sector
   deviation bounds, and strict rational ordering `4/3 < 43/31 < 7/5 < 10/7 < 56/39 <
   88/61 < 13/9 < 1041/719 < 5841/4000 < 3/2`.
4. **Flat cubic-skeleton `10/7` cancellation:** exact slope cancellation
   `43/448 + (3/7) * (5/192) = 3/28` and negative constant margins.
5. **Sharp `13/128` doubled-square chain formulas:** exact threshold equivalences
   `(13*L + 35) / (128*(L + 4)) > 3/32 ↔ 14 ≤ L`, `> 1/10 ↔ 82 ≤ L`, exact transfer-matrix
   formula `(52*L + 143) / (512*(L + 4)) > 1/10 ↔ 78 ≤ L`, and convergence to `13/128`.
6. **Global `1041/719` unconditional mixture verification:** `z = 397/719 < 4/7`,
   `2 - z = 1041/719`, `C_* = 2982/8485 > 35144/100000`, and circuit-length debit slack
   `0.103 * (1/4 - h_j) - ε_j / 2 > 0.0004` for every `j ≥ 5` (with exact zero at `j = 4`).
-/

namespace HalfIntegralTSP.RationalLedger

/-! ### Part 1: Symmetric-star law `S(z)` and the `10/7` coupling -/

/-- Probability assigned by the symmetric star law `S(z)` to each of the six pairs. -/
def starPairProb (z : ℚ) : ℚ := z / 4

/-- Probability assigned by `S(z)` to each of the empty and full stars. -/
def starEmptyProb (z : ℚ) : ℚ := 1 / 2 - 3 * z / 4

theorem star_law_identities (z : ℚ) :
    2 * starEmptyProb z + 6 * starPairProb z = 1 ∧
    starEmptyProb z + 3 * starPairProb z = 1 / 2 ∧
    4 * starPairProb z = z := by
  unfold starPairProb starEmptyProb
  constructor <;> [ring; constructor <;> ring]

/-- Mixing `(4/7) U + (3/7) Y` where `U` has `S(1/2)` and `Y` has `S(2/3)` produces
    exact `S(4/7)` (`1/14` on empty and full, `1/7` on each of the six pairs),
    completion rate `β = 3/28`, label load `5/7`, and edge ratio `10/7`. -/
theorem ten_sevenths_coupling :
    (4 / 7 : ℚ) * starEmptyProb (1 / 2) + (3 / 7 : ℚ) * starEmptyProb (2 / 3) = 1 / 14 ∧
    (4 / 7 : ℚ) * starPairProb (1 / 2) + (3 / 7 : ℚ) * starPairProb (2 / 3) = 1 / 7 ∧
    starEmptyProb (4 / 7) = 1 / 14 ∧
    starPairProb (4 / 7) = 1 / 7 ∧
    ((1 : ℚ) - 4 / 7) / 4 = 3 / 28 ∧
    (1 / 2 : ℚ) + 2 * (3 / 28) = 5 / 7 ∧
    (2 : ℚ) * (5 / 7) = 10 / 7 := by
  unfold starPairProb starEmptyProb
  norm_num

/-- Sharp symmetric-star floor on a doubled triangle: `3z/2 ≤ 2(1 - z)` iff `z ≤ 4/7`,
    forcing `2 - z ≥ 10/7`. -/
theorem symmetric_floor_doubled_triangle (z : ℚ) :
    (3 * z / 2 ≤ 2 * (1 - z) ↔ z ≤ 4 / 7) ∧
    (z ≤ 4 / 7 → (10 / 7 : ℚ) ≤ 2 - z) := by
  constructor
  · constructor <;> intro h <;> linarith
  · intro h; linarith

/-! ### Part 2: The `ρ(ζ) = (8 - 7ζ) / (5 - 4ζ)` curve on `[13/21, 2/3]` -/

/-- Ratio curve `ρ(ζ) = (8 - 7ζ) / (5 - 4ζ)` obtained from an `S(ζ)` atom law. -/
def rhoCurve (ζ : ℚ) : ℚ := (8 - 7 * ζ) / (5 - 4 * ζ)

/-- Optimal mixture weight `w(ζ) = 1 / (5 - 4ζ)` on the `S(ζ)` factor law. -/
def mixWeight (ζ : ℚ) : ℚ := 1 / (5 - 4 * ζ)

/-- Mixed star parameter `z(ζ) = (2 - ζ) / (5 - 4ζ)`. -/
def mixedZ (ζ : ℚ) : ℚ := (2 - ζ) / (5 - 4 * ζ)

/-- Mixed spanning-tree completion rate `β(ζ) = 3(1 - ζ) / (4(5 - 4ζ))`. -/
def mixedBeta (ζ : ℚ) : ℚ := 3 * (1 - ζ) / (4 * (5 - 4 * ζ))

theorem rhoCurve_coupling_identities {ζ : ℚ} (hζ : 5 - 4 * ζ ≠ 0) :
    (1 - mixWeight ζ) * (1 / 2) + mixWeight ζ * ζ = mixedZ ζ ∧
    2 - mixedZ ζ = rhoCurve ζ ∧
    (1 - mixedZ ζ) / 4 = mixedBeta ζ ∧
    1 / 2 + 2 * mixedBeta ζ = rhoCurve ζ / 2 := by
  unfold rhoCurve mixWeight mixedZ mixedBeta
  have h4ζ : 4 * (5 - 4 * ζ) ≠ 0 := mul_ne_zero (by norm_num) hζ
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hζ
    have hmul : (1 / (5 - 4 * ζ)) * (5 - 4 * ζ) = 1 := one_div_mul_cancel hζ
    calc
      ((1 - 1 / (5 - 4 * ζ)) * (1 / 2) + 1 / (5 - 4 * ζ) * ζ) * (5 - 4 * ζ)
          = (5 - 4 * ζ) * (1 / 2) - (1 / (5 - 4 * ζ) * (5 - 4 * ζ)) * (1 / 2) +
            (1 / (5 - 4 * ζ) * (5 - 4 * ζ)) * ζ := by ring
      _ = 2 - ζ := by rw [hmul]; ring
      _ = (2 - ζ) / (5 - 4 * ζ) * (5 - 4 * ζ) := (div_mul_cancel₀ (2 - ζ) hζ).symm
  · apply mul_right_cancel₀ hζ
    rw [sub_mul, div_mul_cancel₀ _ hζ, div_mul_cancel₀ _ hζ]
    ring
  · apply mul_right_cancel₀ h4ζ
    rw [div_mul_cancel₀ _ h4ζ]
    calc
      (1 - (2 - ζ) / (5 - 4 * ζ)) / 4 * (4 * (5 - 4 * ζ))
          = (1 - (2 - ζ) / (5 - 4 * ζ)) * (5 - 4 * ζ) := by ring
      _ = 1 * (5 - 4 * ζ) - (2 - ζ) / (5 - 4 * ζ) * (5 - 4 * ζ) := by ring
      _ = 3 * (1 - ζ) := by rw [div_mul_cancel₀ _ hζ]; ring
  · apply mul_right_cancel₀ h4ζ
    calc
      (1 / 2 + 2 * (3 * (1 - ζ) / (4 * (5 - 4 * ζ)))) * (4 * (5 - 4 * ζ))
          = 2 * (5 - 4 * ζ) + 2 * (3 * (1 - ζ) / (4 * (5 - 4 * ζ)) * (4 * (5 - 4 * ζ))) := by ring
      _ = 2 * (8 - 7 * ζ) := by rw [div_mul_cancel₀ _ h4ζ]; ring
      _ = (8 - 7 * ζ) / (5 - 4 * ζ) * (5 - 4 * ζ) * 2 := by rw [div_mul_cancel₀ _ hζ]; ring
      _ = (8 - 7 * ζ) / (5 - 4 * ζ) / 2 * (4 * (5 - 4 * ζ)) := by ring

/-- Exact values of `ρ(ζ)` at key structural ceilings and cutoffs. -/
theorem rhoCurve_exact_values :
    rhoCurve (2 / 3) = 10 / 7 ∧
    rhoCurve (32 / 49) = 56 / 39 ∧
    rhoCurve (16 / 25) = 88 / 61 ∧
    rhoCurve (13 / 21) = 77 / 53 ∧
    rhoCurve (5 / 8) = 29 / 20 ∧
    rhoCurve (19 / 29) = 33 / 23 := by
  unfold rhoCurve
  norm_num

/-- Strict antitone monotonicity of `ρ(ζ)` on `(-∞, 5/4)`, in particular on `[13/21, 2/3]`. -/
theorem rhoCurve_strictAnti {ζ₁ ζ₂ : ℚ} (h12 : ζ₁ < ζ₂) (h2 : ζ₂ < 5 / 4) :
    rhoCurve ζ₂ < rhoCurve ζ₁ := by
  unfold rhoCurve
  have hd1 : 0 < 5 - 4 * ζ₁ := by linarith
  have hd2 : 0 < 5 - 4 * ζ₂ := by linarith
  rw [div_lt_div_iff₀ hd2 hd1]
  nlinarith

/-- Sharp validity window `[13/21, 2/3]` for the `ρ(ζ)` discharging proof and exact
    crossover `ζ > 547/869` where `ρ(ζ) < 1041/719`. -/
theorem rhoCurve_validity_window (ζ : ℚ) :
    ((5 / 4 : ℚ) * (1 - ζ) + 2 / 3 ≥ 3 * (1 - ζ) ↔ 13 / 21 ≤ ζ) ∧
    ((5 / 8 : ℚ) * (1 - ζ) + 13 / 24 ≤ (9 / 4 : ℚ) * (1 - ζ) ↔ ζ ≤ 2 / 3) ∧
    (ζ < 5 / 4 → (rhoCurve ζ < 1041 / 719 ↔ 547 / 869 < ζ)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro hlt
    unfold rhoCurve
    have hd : 0 < 5 - 4 * ζ := by linarith
    rw [div_lt_iff₀ hd]
    constructor <;> intro h <;> linarith

/-! ### Part 3: Ratio hierarchy and exact bipartite `7/5` and girth-5 `43/31` ledgers -/

/-- Strict rational hierarchy of half-integral TSP ratios. -/
theorem ratio_hierarchy :
    (4 / 3 : ℚ) < 43 / 31 ∧
    (43 / 31 : ℚ) < 7 / 5 ∧
    (7 / 5 : ℚ) < 10 / 7 ∧
    (10 / 7 : ℚ) < 56 / 39 ∧
    (56 / 39 : ℚ) < 88 / 61 ∧
    (88 / 61 : ℚ) < 13 / 9 ∧
    (13 / 9 : ℚ) < 1041 / 719 ∧
    (1041 / 719 : ℚ) < 5841 / 4000 ∧
    (5841 / 4000 : ℚ) < 3 / 2 := by
  norm_num

/-- Exact parameter table and charging inequalities for bipartite atoms (`g = 4`, ratio `7/5`). -/
theorem bipartite_seven_fifths_ledger (d : ℚ) (hd : 8 ≤ d) :
    let y : ℚ := 1 / 5
    let z : ℚ := (1 + y) / 2
    let β : ℚ := (1 - z) / 4
    let ρ : ℚ := 2 - z
    let a : ℚ := 4
    let b : ℚ := 1
    let c : ℚ := 1 / 2
    z = 3 / 5 ∧ β = 1 / 10 ∧ ρ = 7 / 5 ∧ (1 / 2 : ℚ) + 2 * β = ρ / 2 ∧
    a * (3 / 16) + b * (1 / 4) ≤ 4 * c / 2 ∧
    a * (5 / 32) + b * (3 / 4) ≤ 6 * c / 2 ∧
    a * (d / 32 + 1 / 64) + b * (3 / 4) ≤ d * c / 2 ∧
    5 * a / 16 + b ≥ 4 * c ∧
    a * (9 / 32) + b * 0 ≤ c * (7 - 4) ∧
    a * (6 / 32) + b * 1 ≤ c * (8 - 4) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by linarith, by norm_num,
          by norm_num, by norm_num⟩

/-- Exact parameter table, charging inequalities, and odd-sector deviation bounds for
    girth-5 monochromatic circuits (`g = 5`, ratio `43/31`). -/
theorem girth_five_forty_three_thirty_firsts_ledger (d : ℚ) (hd : 8 ≤ d) :
    let y : ℚ := 7 / 31
    let z : ℚ := (1 + y) / 2
    let β : ℚ := (1 - z) / 4
    let ρ : ℚ := 2 - z
    let a : ℚ := 24
    let b : ℚ := 7
    let c : ℚ := 3
    z = 19 / 31 ∧ β = 3 / 31 ∧ ρ = 43 / 31 ∧ (1 / 2 : ℚ) + 2 * β = ρ / 2 ∧
    a * (3 / 16) + b * (1 / 5) ≤ 4 * c / 2 ∧
    a * (5 / 32) + b * (3 / 4) = 6 * c / 2 ∧
    a * (d / 32 + 1 / 64) + b * (3 / 4) ≤ d * c / 2 ∧
    5 * a / 16 + b ≥ 4 * c ∧
    a * (9 / 32) + b * 0 ≤ c * (7 - 4) ∧
    a * (6 / 32) + b * 1 ≤ c * (8 - 4) ∧
    (2 * z - 1) / (2 * z) = 7 / 38 ∧
    (2 : ℚ) * (7 / 38) + 7 / 76 ≤ 1 / 2 ∧
    (2 : ℚ) * (7 / 38) ≤ 1 / 2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by linarith, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact charging inequalities for the `g = 3` (ratio `10/7`) balanced-coloring row. -/
theorem girth_three_ten_sevenths_ledger (d : ℚ) (hd : 8 ≤ d) :
    let a : ℚ := 6
    let b : ℚ := 1
    let c : ℚ := 3 / 4
    a * (3 / 16) + b * (1 / 3) = 35 / 24 ∧
    (35 / 24 : ℚ) + 1 / 24 = 4 * c / 2 ∧
    a * (5 / 32) + b * (3 / 4) = 27 / 16 ∧
    (27 / 16 : ℚ) + 1 / 24 ≤ 6 * c / 2 ∧
    a * (d / 32 + 1 / 64) + b * (3 / 4) + 1 / 24 ≤ d * c / 2 ∧
    5 * a / 16 + b + 3 * (1 / 24) = 4 * c ∧
    a * (9 / 32) + b * 0 ≤ c * (7 - 4) ∧
    a * (6 / 32) + b * 1 ≤ c * (8 - 4) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by linarith, by norm_num, by norm_num, by norm_num⟩

/-! ### Part 4: Flat cubic-skeleton `10/7` exact slope cancellation -/

/-- Exact slope cancellation and negative constant terms for flat instances with
    cubic skeleton under `X = (4 U + 3 ν) / 7`. -/
theorem flat_cubic_skeleton_cancellation :
    (43 / 448 : ℚ) + (3 / 7 : ℚ) * (5 / 192) = 3 / 28 ∧
    (-21 / 64 : ℚ) + (3 / 7 : ℚ) * (1 / 2) = -51 / 448 ∧
    (-51 / 448 : ℚ) < 0 ∧
    (-21 / 64 : ℚ) + (3 / 7 : ℚ) * (1 / 4) = -99 / 448 ∧
    (-99 / 448 : ℚ) < 0 ∧
    (4 / 7 : ℚ) * (1 / 8) + (3 / 7 : ℚ) * (1 / 2) = 2 / 7 ∧
    (2 / 7 : ℚ) ≤ 3 * 4 / 28 := by
  norm_num

/-! ### Part 5: Sharp `13/128` doubled-square chain and exact transfer-matrix formulas -/

/-- Join-lower-bound uniform excess per edge on the `L`-layer doubled-square chain `G_L`. -/
def chainLB (L : ℕ) : ℚ := (13 * (L : ℚ) + 35) / (128 * ((L : ℚ) + 4))

/-- Exact uniform excess per edge on `G_L` including the two `K_5`-to-`2C_4` end-join terms. -/
def chainExact (L : ℕ) : ℚ := (52 * (L : ℚ) + 143) / (512 * ((L : ℚ) + 4))

theorem chainLB_algebraic_forms (L : ℕ) :
    chainLB L = (26 * (L : ℚ) + 70) / (64 * (4 * (L : ℚ) + 16)) ∧
    chainLB L = 1 / 10 + (4 * (L : ℚ) - 324) / (640 * (4 * (L : ℚ) + 16)) ∧
    13 / 128 - chainLB L = 17 / (128 * ((L : ℚ) + 4)) ∧
    chainLB L < 13 / 128 := by
  unfold chainLB
  have hpos : (0 : ℚ) < (L : ℚ) + 4 := by positivity
  have hne1 : (L : ℚ) + 4 ≠ 0 := ne_of_gt hpos
  have hne2 : 4 * (L : ℚ) + 16 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · have hgap : 0 < 17 / (128 * ((L : ℚ) + 4)) := by positivity
    have heq : 13 / 128 - (13 * (L : ℚ) + 35) / (128 * ((L : ℚ) + 4)) =
        17 / (128 * ((L : ℚ) + 4)) := by
      field_simp; ring
    linarith

theorem chainLB_thresholds (L : ℕ) :
    (chainLB L > 3 / 32 ↔ 14 ≤ L) ∧
    (chainLB L > 1 / 10 ↔ 82 ≤ L) := by
  unfold chainLB
  have hpos : (0 : ℚ) < 128 * ((L : ℚ) + 4) := by positivity
  constructor
  · rw [gt_iff_lt, lt_div_iff₀ hpos]
    constructor
    · intro h
      have h' : (13 : ℚ) < (L : ℚ) := by linarith
      exact_mod_cast (show (13 : ℕ) < L by exact_mod_cast h')
    · intro h
      have h' : (14 : ℚ) ≤ (L : ℚ) := by exact_mod_cast h
      linarith
  · rw [gt_iff_lt, lt_div_iff₀ hpos]
    constructor
    · intro h
      have h' : (81 : ℚ) < (L : ℚ) := by linarith
      exact_mod_cast (show (81 : ℕ) < L by exact_mod_cast h')
    · intro h
      have h' : (82 : ℚ) ≤ (L : ℚ) := by exact_mod_cast h
      linarith

theorem chainExact_algebraic_forms (L : ℕ) :
    chainExact L - chainLB L = 3 / (512 * ((L : ℚ) + 4)) ∧
    13 / 128 - chainExact L = 65 / (512 * ((L : ℚ) + 4)) ∧
    chainExact L < 13 / 128 ∧
    chainExact 2 = 247 / 3072 ∧
    chainExact 3 = 299 / 3584 := by
  unfold chainExact chainLB
  have hpos : (0 : ℚ) < (L : ℚ) + 4 := by positivity
  have hne : (L : ℚ) + 4 ≠ 0 := ne_of_gt hpos
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · field_simp; ring
  · field_simp; ring
  · have hgap : 0 < 65 / (512 * ((L : ℚ) + 4)) := by positivity
    have heq : 13 / 128 - (52 * (L : ℚ) + 143) / (512 * ((L : ℚ) + 4)) =
        65 / (512 * ((L : ℚ) + 4)) := by
      field_simp; ring
    linarith

theorem chainExact_thresholds (L : ℕ) :
    (chainExact L > 3 / 32 ↔ 13 ≤ L) ∧
    (chainExact L > 1 / 10 ↔ 78 ≤ L) := by
  unfold chainExact
  have hpos : (0 : ℚ) < 512 * ((L : ℚ) + 4) := by positivity
  constructor
  · rw [gt_iff_lt, lt_div_iff₀ hpos]
    constructor
    · intro h
      have h' : (12 : ℚ) < (L : ℚ) := by linarith
      exact_mod_cast (show (12 : ℕ) < L by exact_mod_cast h')
    · intro h
      have h' : (13 : ℚ) ≤ (L : ℚ) := by exact_mod_cast h
      linarith
  · rw [gt_iff_lt, lt_div_iff₀ hpos]
    constructor
    · intro h
      have h' : (77 : ℚ) < (L : ℚ) := by linarith
      exact_mod_cast (show (77 : ℕ) < L by exact_mod_cast h')
    · intro h
      have h' : (78 : ℚ) ≤ (L : ℚ) := by exact_mod_cast h
      linarith

/-- Both `chainLB L` and `chainExact L` converge to `13/128` as `L → ∞`. -/
theorem chain_converges_to_thirteen_over_128 :
    ∀ ε : ℚ, 0 < ε →
      ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
        0 < 13 / 128 - chainLB L ∧ 13 / 128 - chainLB L < ε ∧
        0 < 13 / 128 - chainExact L ∧ 13 / 128 - chainExact L < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun L hL => ?_⟩
  have hLB := (chainLB_algebraic_forms L).2.2.1
  have hEX := (chainExact_algebraic_forms L).2.1
  have hLpos : (0 : ℚ) < (L : ℚ) + 4 := by positivity
  have hNL : (N : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have h1 : 1 < ε * ((L : ℚ) + 4) := by
    have hinv : 1 < ε * (N : ℚ) := by
      have := (div_lt_iff₀ hε).mp hN
      linarith
    have hle : ε * (N : ℚ) ≤ ε * ((L : ℚ) + 4) := by nlinarith
    linarith
  refine ⟨by rw [hLB]; positivity, ?_, by rw [hEX]; positivity, ?_⟩
  · rw [hLB, div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [hEX, div_lt_iff₀ (by positivity)]
    nlinarith

/-! ### Part 6: Global `1041/719` unconditional mixture verification -/

/-- Exact mixture identities for the unconditional global bound `1041/719`. -/
theorem global_1041_719_mixture :
    let wU : ℚ := 1576 / 1000
    let wL : ℚ := 13 / 10
    let W : ℚ := wU + wL
    let z : ℚ := (wU * (1 / 2) + wL * (8 / 13)) / W
    W = 2876 / 1000 ∧
    z = 397 / 719 ∧
    (1 / 2 : ℚ) < z ∧
    z < 4 / 7 ∧
    2 - z = 1041 / 719 ∧
    1 - z / 2 = 1041 / 1438 ∧
    (1 / 3 : ℚ) ≤ z / (2 * (1 - z)) ∧
    z / (2 * (1 - z)) ≤ 2 / 3 := by
  dsimp only
  norm_num

/-- Exact combination of the uniform and weighted-rank bounds in the global `1041/719` theorem. -/
theorem global_1041_719_budget_combination (k b t : ℚ) (ht : 0 ≤ t) (htb : t ≤ b) :
    let z : ℚ := 397 / 719
    let W : ℚ := 2876 / 1000
    (985 / 1000 : ℚ) * k - 197 / 1000 - (197 / 1000) * b + (985 / 10000) * t +
      ((603 / 1000) * k + 45 / 100 - (52 / 100) * t - (23 / 1000) * b) ≥
      W * (z * k - (1 - z) * b / 2) := by
  dsimp only
  nlinarith

/-- Exact weighted-rank square constant `C_* = 2 u v' / (2 u + v') = 2982 / 8485 > 0.35144`
    and opposite-edge square-slack inequalities. -/
theorem global_rank_squares_constants :
    let u : ℚ := 6 / 10
    let v' : ℚ := 497 / 1000
    let Cstar : ℚ := 2 * u * v' / (2 * u + v')
    Cstar = 2982 / 8485 ∧
    (35144 / 100000 : ℚ) < Cstar ∧
    (455 / 100000 : ℚ) ^ 2 ≤ (16 / 10) * (13 / 1000000) ∧
    (65 / 100000 : ℚ) * 923 = 59995 / 100000 ∧
    (65 / 100000 : ℚ) * (12 / 100) = 78 / 1000000 := by
  dsimp only
  norm_num

/-- Truncated reciprocal circuit charge `h_j = 1 / min(j, 14)`. -/
def circuitH (j : ℕ) : ℚ := 1 / ((Nat.min j 14 : ℕ) : ℚ)

/-- Cyclic-word error tolerance `ε_j` across circuit lengths `j`. -/
def circuitEps (j : ℕ) : ℚ :=
  if j ≤ 9 then 0
  else if j = 10 then 1 / 50
  else if j = 11 then 3 / 110
  else if j = 12 then 1 / 30
  else if j = 13 then 2 / 65
  else 3 / 85

/-- Exact circuit-length debit inequality: zero at `j = 4`, and strictly greater than `0.0004`
    for every integer `j ≥ 5`. -/
theorem circuit_debit_slack_all :
    (103 / 1000 : ℚ) * (1 / 4 - circuitH 4) - circuitEps 4 / 2 = 0 ∧
    ∀ j : ℕ, 5 ≤ j →
      (4 / 10000 : ℚ) < (103 / 1000 : ℚ) * (1 / 4 - circuitH j) - circuitEps j / 2 := by
  constructor
  · unfold circuitH circuitEps
    norm_num
  · intro j hj
    by_cases h9 : j ≤ 9
    · have hmin : Nat.min j 14 = j := Nat.min_eq_left (by omega)
      unfold circuitH circuitEps
      rw [hmin]
      simp only [h9, ↓reduceIte]
      have hjq : (5 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      have hjpos : (0 : ℚ) < (j : ℚ) := by linarith
      have hrec : (1 : ℚ) / (j : ℚ) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hjpos (by norm_num)]
        linarith
      linarith
    · by_cases h14 : j < 14
      · have hcases : j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;>
          (unfold circuitH circuitEps; norm_num)
      · have hmin : Nat.min j 14 = 14 := Nat.min_eq_right (by omega)
        unfold circuitH circuitEps
        rw [hmin]
        have hnot9 : ¬ j ≤ 9 := by omega
        have hnot10 : j ≠ 10 := by omega
        have hnot11 : j ≠ 11 := by omega
        have hnot12 : j ≠ 12 := by omega
        have hnot13 : j ≠ 13 := by omega
        simp [hnot9, hnot10, hnot11, hnot12, hnot13]
        norm_num

end HalfIntegralTSP.RationalLedger
