module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Global `677/468` Corner-Transfer Engine, Fixed-Flow Floor `35/24`, Order-20 Bridge Criterion, and Near-Bipartite Four-Edge Shapes

This module formalizes three major components of the `v2.0.0` half-integral metric TSP results:

1. **Local Quadratic Corner-Transfer Inequality (over `ℝ`):**
   - For all `u, h, C, p, w, f : ℝ` with `0 < h`, `4 * h ≤ u`, `0 < C`, `0 ≤ p`,
     `0 ≤ w ≤ 1`, `0 ≤ f ≤ 1`, `w * (1 + f) ≤ 1`:
     `((u + 2 * h) * w^2 - 2 * C * p * w) * (1 - f^2) - 4 * h * w^2 + 2 * h * w ≥ -(C * p - h)^2 / (u - 2 * h)`.
   - Full geometric corollary for corner transfer parameters `T_ij, x_i, x_j, r_ij, r_ji`
     and corner penalty `P_ij = ((1 - 2 r_ij)^2 + (1 - 2 r_ji)^2) / 4`, plus the ordinary-pair
     bound `u T^2 - 4 C T x_i x_j ≥ -C^2 p^2 / u` and the opposite-pair square penalty
     bound `(1 - r_1 - r_2)^2 ≤ ((1 - 2 r_1)^2 + (1 - 2 r_2)^2) / 2`.

2. **Exact Table (B.9), Global `677/468 < 1041/719`, and Fixed-Flow Dilution Floor `35/24`:**
   - Complete rational verification of all 6 rows (`SS, SB, SL, BB, BL, LL`) of the quadratic
     minimum `F_{ij}(p; C)` over all `p : ℚ`, credit-adjusted uniform floor `≥ 0.3745`, and
     exact `BB` minimum `1182397/3156000 > 0.37465`.
   - Lemma B.2 / (B.3) (`1.3 G_L ≥ 0.6115 k + 0.4 - 0.55 t - 0.05 b`), star law `S(8/13)` for
     `1.3 L = Z + 0.3 B_0`, exact mixture `2.808 Y = 1.508 U + Z + 0.3 B_0` giving
     `z = 259/468` and `2 - z = 677/468 < 1041/719 < 3/2`, the `k ≥ 2` combination, and all
     three `k = 1` cases.
   - Proposition B.4 (`prop:fixed-flow`): `X = (1/7) B_0 + (2/7) ∑ L_ℓ` has star law `S(4/7)`,
     exact dilution threshold `λ ≤ 7/12` (`2 - z = 35/24`), explicit failure for every
     `λ > 7/12`, `k = 3` failure at `10/7`, and the `K_{3,3}` block cut bound.

3. **Order-20 Bridge Criterion, `K_4` 4-Cut Exclusion, and Near-Bipartite 8-of-11 Shapes:**
   - `K_4` 4-cut exclusion (`4 · 4 - 2 · 6 = 4 < 6`), leaf-count bound (`3 · 7 = 21 > 20`),
     and complete arithmetic classification of Order-20 block decompositions.
   - Exact 3-vertex contracted multigraph bridge criterion: under `d_0 ≥ 5` and `Even d_2`,
     having a bridge is equivalent to `d_1 = 1`; and `d_G(C) = 3 ∧ d_M(C) = 1 → d_H(C) = 4`.
   - Near-bipartite (`|Y| = n/2 - 1`) degree-sum identity (`|E(X)| = 4`), bridge-shore
     equation `3(a - b) = 2j ± 1` (`0 ≤ j ≤ 3`), no-matching lock, and concrete finite-graph
     certification of all 11 simple isolate-free 4-edge graphs: proving the exact 8 shapes
     settled by Cases A/B/C and proving none of the 3 residual shapes (`P_4 ⊔ K_2`,
     `P_3 ⊔ 2K_2`, `4K_2`) admits an adjacent-pair witness.
-/

namespace HalfIntegralTSP.GlobalCornerTransferAndOrder20

/-! ### Section 1: Local Quadratic Corner-Transfer Inequality (over `ℝ`) -/

/-- Exact opposite-pair square penalty bound:
`(1 - r_1 - r_2)^2 ≤ ((1 - 2 r_1)^2 + (1 - 2 r_2)^2) / 2`. -/
theorem square_opposite_pair_penalty_bound (r1 r2 : ℝ) :
    (1 - r1 - r2) ^ 2 ≤ ((1 - 2 * r1) ^ 2 + (1 - 2 * r2) ^ 2) / 2 := by
  have h : ((1 - 2 * r1) ^ 2 + (1 - 2 * r2) ^ 2) / 2 - (1 - r1 - r2) ^ 2 = (r1 - r2) ^ 2 := by
    ring
  linarith [sq_nonneg (r1 - r2)]

/-- Ordinary-pair quadratic lower bound (no penalty):
`u * T^2 - 4 * C * T * x_i * x_j ≥ -C^2 * (x_i^2 + x_j^2)^2 / u` for `u > 0`, `0 ≤ C`, `0 ≤ T`. -/
theorem ordinary_pair_quadratic_bound {u C T xi xj : ℝ} (hu : 0 < u)
    (hC : 0 ≤ C) (hT : 0 ≤ T) :
    -(C ^ 2 * (xi ^ 2 + xj ^ 2) ^ 2 / u) ≤ u * T ^ 2 - 4 * C * T * xi * xj := by
  have h2 : 2 * xi * xj ≤ xi ^ 2 + xj ^ 2 := by nlinarith [sq_nonneg (xi - xj)]
  have hstep : u * T ^ 2 - 2 * C * (xi ^ 2 + xj ^ 2) * T ≤ u * T ^ 2 - 4 * C * T * xi * xj := by
    nlinarith [mul_nonneg hC hT]
  have hsq : 0 ≤ (u * T - C * (xi ^ 2 + xj ^ 2)) ^ 2 / u := by positivity
  have hid : u * T ^ 2 - 2 * C * (xi ^ 2 + xj ^ 2) * T + C ^ 2 * (xi ^ 2 + xj ^ 2) ^ 2 / u =
      (u * T - C * (xi ^ 2 + xj ^ 2)) ^ 2 / u := by
    field_simp
    ring
  linarith

/-- Main local quadratic corner-transfer inequality over `ℝ` (Appendix B):
for all `u, h, C, p, w, f : ℝ` with `0 < h`, `4 * h ≤ u`, `0 < C`, `0 ≤ p`,
`0 ≤ w ≤ 1`, `0 ≤ f ≤ 1`, and `w * (1 + f) ≤ 1`:
`((u + 2*h)*w^2 - 2*C*p*w)*(1 - f^2) - 4*h*w^2 + 2*h*w ≥ -(C*p - h)^2 / (u - 2*h)`. -/
theorem corner_transfer_quadratic_ineq {u h C p w f : ℝ}
    (hh : 0 < h) (hu : 4 * h ≤ u) (_hC : 0 < C) (_hp : 0 ≤ p)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hwf : w * (1 + f) ≤ 1) :
    -((C * p - h) ^ 2 / (u - 2 * h)) ≤
      ((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - f ^ 2) - 4 * h * w ^ 2 + 2 * h * w := by
  have hu2h : 0 < u - 2 * h := by linarith
  -- Value at t = 0 (i.e. f = 0):
  have hg0 : -((C * p - h) ^ 2 / (u - 2 * h)) ≤
      ((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - 0) - 4 * h * w ^ 2 + 2 * h * w := by
    have hsq : 0 ≤ ((u - 2 * h) * w - (C * p - h)) ^ 2 / (u - 2 * h) := by positivity
    have hid : ((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - 0) - 4 * h * w ^ 2 + 2 * h * w +
        (C * p - h) ^ 2 / (u - 2 * h) =
        ((u - 2 * h) * w - (C * p - h)) ^ 2 / (u - 2 * h) := by
      field_simp [ne_of_gt hu2h]
      ring
    linarith
  by_cases hwhalf : w ≤ 1 / 2
  · -- Case 1: w ≤ 1/2. Endpoint t = 1 gives 2*h*w*(1 - 2*w) ≥ 0.
    have hg1 : -((C * p - h) ^ 2 / (u - 2 * h)) ≤ -4 * h * w ^ 2 + 2 * h * w := by
      have h12w : 0 ≤ 1 - 2 * w := by linarith
      have h1 : 0 ≤ -4 * h * w ^ 2 + 2 * h * w := by
        have : -4 * h * w ^ 2 + 2 * h * w = 2 * h * w * (1 - 2 * w) := by ring
        rw [this]
        positivity
      have h2 : 0 ≤ (C * p - h) ^ 2 / (u - 2 * h) := by positivity
      linarith
    have hf2_0 : 0 ≤ f ^ 2 := sq_nonneg f
    have hf2_1 : f ^ 2 ≤ 1 := by nlinarith
    have hconv : ((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - f ^ 2) - 4 * h * w ^ 2 + 2 * h * w =
        (1 - f ^ 2) * (((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - 0) - 4 * h * w ^ 2 + 2 * h * w) +
        f ^ 2 * (-4 * h * w ^ 2 + 2 * h * w) := by
      ring
    rw [hconv]
    nlinarith
  · -- Case 2: w > 1/2. Endpoint f_max = (1 - w) / w, a = 2*w - 1 ∈ (0, 1].
    have hwhalf' : 1 / 2 < w := lt_of_not_ge hwhalf
    have hwpos : 0 < w := by linarith
    set fmax : ℝ := (1 - w) / w
    have hfmax_nonneg : 0 ≤ fmax := div_nonneg (by linarith) (le_of_lt hwpos)
    have hf_le_fmax : f ≤ fmax := by
      rw [le_div_iff₀ hwpos]
      linarith
    have hf2_le : f ^ 2 ≤ fmax ^ 2 := by nlinarith
    set a : ℝ := 2 * w - 1
    have ha0 : 0 < a := by linarith
    have ha1 : a ≤ 1 := by linarith
    have h1a : 0 < 1 + a := by linarith
    have hw_a : w = (1 + a) / 2 := by linarith
    have hgmax : -((C * p - h) ^ 2 / (u - 2 * h)) ≤
        ((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - fmax ^ 2) - 4 * h * w ^ 2 + 2 * h * w := by
      have hid : ((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - fmax ^ 2) - 4 * h * w ^ 2 + 2 * h * w +
          (C * p - h) ^ 2 / (u - 2 * h) =
          ((C * p - h) - 2 * a * (u - 2 * h) / (1 + a)) ^ 2 / (u - 2 * h) +
          a * (1 - a) ^ 2 * (u - h * (3 + a)) / (1 + a) ^ 2 := by
        simp only [fmax, hw_a]
        have h1a_ne : (1 + a) ≠ 0 := ne_of_gt h1a
        have hu2h_ne : (u - 2 * h) ≠ 0 := ne_of_gt hu2h
        field_simp [h1a_ne, hu2h_ne]
        ring
      have hterm1 : 0 ≤ ((C * p - h) - 2 * a * (u - 2 * h) / (1 + a)) ^ 2 / (u - 2 * h) := by
        positivity
      have hterm2 : 0 ≤ a * (1 - a) ^ 2 * (u - h * (3 + a)) / (1 + a) ^ 2 := by
        have h3a : 0 ≤ u - h * (3 + a) := by nlinarith
        have hsq1 : 0 ≤ (1 - a) ^ 2 := sq_nonneg (1 - a)
        have hsq2 : 0 < (1 + a) ^ 2 := by positivity
        exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt ha0) hsq1) h3a) (le_of_lt hsq2)
      linarith
    by_cases hfmax0 : fmax = 0
    · have hf_eq : f = 0 := by nlinarith
      rw [hf_eq]
      have : (1 - (0 : ℝ) ^ 2) = 1 - 0 := by ring
      rw [this]
      exact hg0
    · have hfmax2_pos : 0 < fmax ^ 2 := sq_pos_of_ne_zero hfmax0
      set lam : ℝ := f ^ 2 / fmax ^ 2
      have hlam0 : 0 ≤ lam := div_nonneg (sq_nonneg f) (le_of_lt hfmax2_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hfmax2_pos).mpr hf2_le
      have hconv : ((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - f ^ 2) - 4 * h * w ^ 2 + 2 * h * w =
          (1 - lam) * (((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - 0) - 4 * h * w ^ 2 + 2 * h * w) +
          lam * (((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - fmax ^ 2) - 4 * h * w ^ 2 + 2 * h * w) := by
        simp only [lam]
        field_simp [ne_of_gt hfmax2_pos]
        ring
      rw [hconv]
      nlinarith

/-- Geometric corner-transfer penalty inequality ((B.6) in terms of `T, x_i, x_j, r_{ij}, r_{ji}`):
if `p = x_i^2 + x_j^2`, `r_ij, r_ji ∈ [0, 1]`, `T^2 = r_ij * r_ji`, `r_ij * x_j^2 = r_ji * x_i^2 = T * x_i * x_j`,
and `P = ((1 - 2 r_ij)^2 + (1 - 2 r_ji)^2) / 4`, then
`u * T^2 - h * P - 4 * C * T * x_i * x_j ≥ -h/2 - (C*p - h)^2 / (u - 2*h)`. -/
theorem corner_transfer_penalty_bound {u h C T xi xj rij rji : ℝ}
    (hh : 0 < h) (hu : 4 * h ≤ u) (hC : 0 < C)
    (hrij0 : 0 ≤ rij) (hrij1 : rij ≤ 1) (hrji0 : 0 ≤ rji) (hrji1 : rji ≤ 1)
    (hT2 : T ^ 2 = rij * rji)
    (hbal1 : rij * xj ^ 2 = T * xi * xj) (hbal2 : rji * xi ^ 2 = T * xi * xj) :
    let p : ℝ := xi ^ 2 + xj ^ 2
    let P : ℝ := ((1 - 2 * rij) ^ 2 + (1 - 2 * rji) ^ 2) / 4
    (-h / 2) - (C * p - h) ^ 2 / (u - 2 * h) ≤ u * T ^ 2 - h * P - 4 * C * T * xi * xj := by
  dsimp only
  set p : ℝ := xi ^ 2 + xj ^ 2
  set P : ℝ := ((1 - 2 * rij) ^ 2 + (1 - 2 * rji) ^ 2) / 4
  have hu2h : 0 < u - 2 * h := by linarith
  by_cases hp0 : p = 0
  · have hxi0 : xi = 0 := by nlinarith [sq_nonneg xi, sq_nonneg xj]
    have hxj0 : xj = 0 := by nlinarith [sq_nonneg xi, sq_nonneg xj]
    have hP_le : P ≤ 1 / 2 := by
      simp only [P]
      have h1 : (1 - 2 * rij) ^ 2 ≤ 1 := by nlinarith
      have h2 : (1 - 2 * rji) ^ 2 ≤ 1 := by nlinarith
      linarith
    have hu_pos : 0 < u := by linarith
    have hT2_nonneg : 0 ≤ T ^ 2 := sq_nonneg T
    have hpen : 0 ≤ (C * p - h) ^ 2 / (u - 2 * h) := by positivity
    rw [hxi0, hxj0]
    nlinarith
  · have hp_pos : 0 < p := lt_of_le_of_ne (by positivity) (Ne.symm hp0)
    set w : ℝ := (rij + rji) / 2
    set f : ℝ := |xi ^ 2 - xj ^ 2| / p
    have hw0 : 0 ≤ w := by simp only [w]; linarith
    have hw1 : w ≤ 1 := by simp only [w]; linarith
    have hf0 : 0 ≤ f := div_nonneg (abs_nonneg _) (le_of_lt hp_pos)
    have hf1 : f ≤ 1 := by
      rw [div_le_one hp_pos, abs_le]
      constructor <;> nlinarith [sq_nonneg xi, sq_nonneg xj]
    -- Show r_ij = 2*w*xi^2/p and r_ji = 2*w*xj^2/p
    have hrij_eq : rij * p = (rij + rji) * xi ^ 2 := by
      have : rij * (xi ^ 2 + xj ^ 2) = rij * xi ^ 2 + rji * xi ^ 2 := by linarith
      linarith
    have hrji_eq : rji * p = (rij + rji) * xj ^ 2 := by
      have : rji * (xi ^ 2 + xj ^ 2) = rji * xi ^ 2 + rji * xj ^ 2 := by ring
      linarith
    have hrij_val : rij = 2 * w * xi ^ 2 / p := by
      rw [eq_div_iff (ne_of_gt hp_pos)]; simp only [w]; linarith
    have hrji_val : rji = 2 * w * xj ^ 2 / p := by
      rw [eq_div_iff (ne_of_gt hp_pos)]; simp only [w]; linarith
    have hwf : w * (1 + f) ≤ 1 := by
      have hmax : w * (1 + f) = max rij rji := by
        rw [hrij_val, hrji_val]
        have h1 : w * (1 + f) = (w * p + w * |xi ^ 2 - xj ^ 2|) / p := by
          simp only [f]; field_simp [ne_of_gt hp_pos]
        rw [h1]
        rcases le_total (xj ^ 2) (xi ^ 2) with hle | hle
        · rw [abs_of_nonneg (by linarith), max_eq_left]
          · field_simp [ne_of_gt hp_pos]; simp only [p]; ring
          · exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp_pos)
        · rw [abs_of_nonpos (by linarith), max_eq_right]
          · field_simp [ne_of_gt hp_pos]; simp only [p]; ring
          · exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp_pos)
      rw [hmax]
      exact max_le hrij1 hrji1
    have hTxi_eq : 4 * T * xi * xj = 2 * p * w * (1 - f ^ 2) := by
      have h4 : 4 * xi ^ 2 * xj ^ 2 = p ^ 2 * (1 - f ^ 2) := by
        simp only [f, div_pow, sq_abs]
        field_simp [ne_of_gt hp_pos]
        simp only [p]; ring
      have hmul : 4 * (rij * xj ^ 2) = 2 * p * w * (1 - f ^ 2) := by
        rw [hrij_val]
        have : 4 * (2 * w * xi ^ 2 / p * xj ^ 2) = 2 * w * (4 * xi ^ 2 * xj ^ 2) / p := by
          field_simp [ne_of_gt hp_pos]
        rw [this, h4]
        field_simp [ne_of_gt hp_pos]
      linarith
    have hT2_eq : T ^ 2 = w ^ 2 * (1 - f ^ 2) := by
      rw [hT2, hrij_val, hrji_val]
      have h4 : 4 * xi ^ 2 * xj ^ 2 = p ^ 2 * (1 - f ^ 2) := by
        simp only [f, div_pow, sq_abs]
        field_simp [ne_of_gt hp_pos]
        simp only [p]; ring
      have : (2 * w * xi ^ 2 / p) * (2 * w * xj ^ 2 / p) = w ^ 2 * (4 * xi ^ 2 * xj ^ 2) / p ^ 2 := by
        field_simp [ne_of_gt hp_pos]; ring
      rw [this, h4]
      field_simp [ne_of_gt hp_pos]
    have hP_eq : P = 1 / 2 - 2 * w + 2 * w ^ 2 * (1 + f ^ 2) := by
      have hsq : rij ^ 2 + rji ^ 2 = 2 * w ^ 2 * (1 + f ^ 2) := by
        rw [hrij_val, hrji_val]
        have hsum : (xi ^ 2) ^ 2 + (xj ^ 2) ^ 2 = p ^ 2 * (1 + f ^ 2) / 2 := by
          simp only [f, div_pow, sq_abs]
          field_simp [ne_of_gt hp_pos]
          simp only [p]; ring
        have : (2 * w * xi ^ 2 / p) ^ 2 + (2 * w * xj ^ 2 / p) ^ 2 =
            4 * w ^ 2 * ((xi ^ 2) ^ 2 + (xj ^ 2) ^ 2) / p ^ 2 := by
          field_simp [ne_of_gt hp_pos]; ring
        rw [this, hsum]
        field_simp [ne_of_gt hp_pos]; ring
      simp only [P]
      have : ((1 - 2 * rij) ^ 2 + (1 - 2 * rji) ^ 2) / 4 =
          1 / 2 - (rij + rji) + (rij ^ 2 + rji ^ 2) := by ring
      rw [this, hsq]
      simp only [w]; ring
    have hmain := corner_transfer_quadratic_ineq hh hu hC (le_of_lt hp_pos) hw0 hw1 hf0 hf1 hwf
    have hrew : u * T ^ 2 - h * P - 4 * C * T * xi * xj + h / 2 =
        ((u + 2 * h) * w ^ 2 - 2 * C * p * w) * (1 - f ^ 2) - 4 * h * w ^ 2 + 2 * h * w := by
      rw [hT2_eq, hP_eq]
      have hCmul : 4 * C * T * xi * xj = C * (4 * T * xi * xj) := by ring
      rw [hCmul, hTxi_eq]
      ring
    linarith

/-! ### Section 2: Exact Table (B.9), Global `677/468 < 1041/719`, and Fixed-Flow Floor `35/24` -/

/-- The three circuit types used in the `677/468` weighted-rank analysis:
- `S`: intact square or intact pentagon (`d = 0.1, h = 0.1, U = 0.3`),
- `B`: other square/pentagon or lengths 6–9 (`d = 0, h = 0, U = 0.6`),
- `L`: length at least 10 (`d = -0.036, h = 0, U = 0.636`). -/
inductive CircuitType
  | S | B | L
  deriving DecidableEq, Repr

def ctD : CircuitType → ℚ
  | .S => 1 / 10
  | .B => 0
  | .L => -36 / 1000

def ctH : CircuitType → ℚ
  | .S => 1 / 10
  | .B => 0
  | .L => 0

def ctU : CircuitType → ℚ
  | .S => 3 / 10
  | .B => 6 / 10
  | .L => 636 / 1000

def ctV (i j : CircuitType) : ℚ := 526 / 1000 - (ctD i + ctD j) / 2

/-- Chosen rational `C` parameter for each unordered pair of types in Table (B.9). -/
def ctC : CircuitType → CircuitType → ℚ
  | .S, .S => 340 / 1000
  | .S, .B => 355 / 1000
  | .B, .S => 355 / 1000
  | .S, .L => 355 / 1000
  | .L, .S => 355 / 1000
  | .B, .B => 370 / 1000
  | .B, .L => 370 / 1000
  | .L, .B => 370 / 1000
  | .L, .L => 370 / 1000

/-- Allocated factor credit per light visit (`0` for `S`, `0.0045` for `B`, `0.0111` for `L`). -/
def ctCredit : CircuitType → ℚ
  | .S => 0
  | .B => 45 / 10000
  | .L => 111 / 10000

/-- The light-vertex quadratic lower bound `F_{ij}(p; C)` of (B.8). -/
def Fpair (i j : CircuitType) (p C : ℚ) : ℚ :=
  2 * C + (ctD i - ctH i + ctD j - ctH j) / 2 -
    (C * p - ctH i) ^ 2 / ctU i -
    (C * (1 - p) - ctH j) ^ 2 / ctU j -
    4 * C ^ 2 * p * (1 - p) / ctV i j

/-- Consistency of `ctU i = 0.6 - ctD i - 2 * ctH i` and `ctH i = max (ctD i) 0`. -/
theorem circuitType_parameter_identities :
    ∀ i : CircuitType,
      ctH i = max (ctD i) 0 ∧ ctU i = 6 / 10 - ctD i - 2 * ctH i := by
  intro i; cases i <;> norm_num [ctD, ctH, ctU]

/-- Completing-the-square lower bound for `F_{ij}(p; C)` around `p = 1/2`:
for any `i, j, C, p`, letting `M = 4 / v - 1 / U_i - 1 / U_j` and
`B = (C/2 - h_j)/U_j - (C/2 - h_i)/U_i`, if `M > 0`, then
`F_{ij}(p; C) ≥ F_{ij}(1/2; C) - B^2 / M`. -/
theorem Fpair_ge_midpoint_sub_loss (i j : CircuitType) (p C : ℚ)
    (hM : 0 < 4 / ctV i j - 1 / ctU i - 1 / ctU j) :
    let M := 4 / ctV i j - 1 / ctU i - 1 / ctU j
    let B := (C / 2 - ctH j) / ctU j - (C / 2 - ctH i) / ctU i
    Fpair i j (1 / 2) C - B ^ 2 / M ≤ Fpair i j p C := by
  dsimp only
  set M : ℚ := 4 / ctV i j - 1 / ctU i - 1 / ctU j
  set B : ℚ := (C / 2 - ctH j) / ctU j - (C / 2 - ctH i) / ctU i
  have hUi : ctU i ≠ 0 := by cases i <;> norm_num [ctU]
  have hUj : ctU j ≠ 0 := by cases j <;> norm_num [ctU]
  have hV : ctV i j ≠ 0 := by cases i <;> cases j <;> norm_num [ctV, ctD]
  have hMne : M ≠ 0 := ne_of_gt hM
  have hquad : Fpair i j p C - Fpair i j (1 / 2) C =
      C ^ 2 * M * (p - 1 / 2) ^ 2 + 2 * C * B * (p - 1 / 2) := by
    unfold Fpair
    simp only [M, B]
    field_simp [hUi, hUj, hV]
    ring
  have hsq : C ^ 2 * M * (p - 1 / 2) ^ 2 + 2 * C * B * (p - 1 / 2) + B ^ 2 / M =
      (C * M * (p - 1 / 2) + B) ^ 2 / M := by
    field_simp [hMne]
    ring
  have hnn : 0 ≤ (C * M * (p - 1 / 2) + B) ^ 2 / M := div_nonneg (sq_nonneg _) (le_of_lt hM)
  linarith

/-- Exact Table (B.9) bounds across all 6 unordered pairs `(SS, SB, SL, BB, BL, LL)`,
valid for ALL `p : ℚ`, together with the exact `BB` credit-adjusted floor `1182397/3156000 > 0.37465`
and the uniform credit-adjusted lower bound `≥ 0.3745` across all 9 ordered pairs. -/
theorem table_nine_all_six_rows :
    (∀ p : ℚ, 3759 / 10000 ≤ Fpair .S .S p (340 / 1000)) ∧
    (∀ p : ℚ, 3721 / 10000 ≤ Fpair .S .B p (355 / 1000)) ∧
    (∀ p : ℚ, 3670 / 10000 ≤ Fpair .S .L p (355 / 1000)) ∧
    (∀ p : ℚ, 3656 / 10000 ≤ Fpair .B .B p (370 / 1000)) ∧
    (∀ p : ℚ, 3593 / 10000 ≤ Fpair .B .L p (370 / 1000)) ∧
    (∀ p : ℚ, 3527 / 10000 ≤ Fpair .L .L p (370 / 1000)) ∧
    (Fpair .B .B (1 / 2) (370 / 1000) + 2 * ctCredit .B = 1182397 / 3156000 ∧
      (37465 / 100000 : ℚ) < 1182397 / 3156000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have h := Fpair_ge_midpoint_sub_loss .S .S p (340 / 1000) (by norm_num [ctV, ctD, ctU])
    norm_num [Fpair, ctV, ctD, ctH, ctU] at h ⊢
    linarith
  · intro p
    have h := Fpair_ge_midpoint_sub_loss .S .B p (355 / 1000) (by norm_num [ctV, ctD, ctU])
    norm_num [Fpair, ctV, ctD, ctH, ctU] at h ⊢
    linarith
  · intro p
    have h := Fpair_ge_midpoint_sub_loss .S .L p (355 / 1000) (by norm_num [ctV, ctD, ctU])
    norm_num [Fpair, ctV, ctD, ctH, ctU] at h ⊢
    linarith
  · intro p
    have h := Fpair_ge_midpoint_sub_loss .B .B p (370 / 1000) (by norm_num [ctV, ctD, ctU])
    norm_num [Fpair, ctV, ctD, ctH, ctU] at h ⊢
    linarith
  · intro p
    have h := Fpair_ge_midpoint_sub_loss .B .L p (370 / 1000) (by norm_num [ctV, ctD, ctU])
    norm_num [Fpair, ctV, ctD, ctH, ctU] at h ⊢
    linarith
  · intro p
    have h := Fpair_ge_midpoint_sub_loss .L .L p (370 / 1000) (by norm_num [ctV, ctD, ctU])
    norm_num [Fpair, ctV, ctD, ctH, ctU] at h ⊢
    linarith
  · simp only [Fpair, ctD, ctH, ctU, ctV, ctCredit]
    norm_num

/-- Uniform credit-adjusted floor `F_{ij}(p; C_{ij}) + credit_i + credit_j ≥ 0.3745`
for ALL ordered pairs `(i, j)` and ALL `p : ℚ`, plus credit margin checks. -/
theorem table_nine_credit_adjusted_floor :
    (∀ i j : CircuitType, ∀ p : ℚ,
      3745 / 10000 ≤ Fpair i j p (ctC i j) + ctCredit i + ctCredit j) ∧
    (74 / 1000 : ℚ) / 12 > 61 / 10000 ∧
    (74 / 1000 : ℚ) * (1 / 4 - 1 / 10) = 111 / 10000 ∧
    (74 / 1000 : ℚ) / 20 = 37 / 10000 ∧
    (45 / 10000 : ℚ) - 37 / 10000 = 8 / 10000 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro i j p
  have h := Fpair_ge_midpoint_sub_loss i j p (ctC i j) (by cases i <;> cases j <;> norm_num [ctV, ctD, ctU])
  cases i <;> cases j <;> (norm_num [Fpair, ctC, ctV, ctD, ctH, ctU, ctCredit] at h ⊢; linarith)

/-- Exact star-law verification for `1.3 L = Z + 0.3 B_0`:
`Z` has odd-block probabilities `(4/5, 1/2, 1/2)` and `B_0` has `(0, 1, 1)`,
so `L` has symmetric star law `S(8/13)`. -/
theorem law_L_star_S_eight_thirteenths :
    ((4 / 5 : ℚ) + (3 / 10) * 0) / (13 / 10) = 8 / 13 ∧
    ((1 / 2 : ℚ) + (3 / 10) * 1) / (13 / 10) = 8 / 13 := by
  norm_num

/-- Lemma B.2 / (B.3) (`lem:rank-input`):
combining the rank lower bound, light credit floor `0.3745 s`, factor count `0.074 (k/2 + 1 - 9t/7)`,
heavy end debit `0.009 (4t + 2b)`, and interrupted-circuit debits `0.0135 (2 + 2t + b) + 0.018 b`
with `s = k + 1 - t` yields `1.3 G_L ≥ 0.6115 k + 0.4 - 0.55 t - 0.05 b`. -/
theorem proposition_one_rank_bound (k t b : ℚ) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    let s := k + 1 - t
    (6115 / 10000 : ℚ) * k + 4 / 10 - (55 / 100) * t - (5 / 100) * b ≤
      (2 / 10) * k + (3745 / 10000) * s + (74 / 1000) * (k / 2 + 1 - 9 * t / 7) -
        (9 / 1000) * (4 * t + 2 * b) - (135 / 10000) * (2 + 2 * t + b) - (18 / 1000) * b := by
  dsimp only
  linarith

/-- Global `677/468 < 1041/719` mixture identities, `k ≥ 2` combination of `1.508 U + Z + 0.3 B_0`,
and all three `k = 1` rooted-test cases. -/
theorem global_677_468_mixture_and_combination :
    let wU : ℚ := 1508 / 1000
    let wL : ℚ := 13 / 10
    let W : ℚ := wU + wL
    let z : ℚ := (wU * (1 / 2) + wL * (8 / 13)) / W
    W = 2808 / 1000 ∧
    z = 259 / 468 ∧
    (1 / 2 : ℚ) < z ∧
    z < 4 / 7 ∧
    1 - z / 2 = 677 / 936 ∧
    2 - z = 677 / 468 ∧
    (677 / 468 : ℚ) < 1041 / 719 ∧
    (1041 / 719 : ℚ) < 3 / 2 ∧
    -- k ≥ 2 combination for all 0 ≤ t ≤ b:
    (∀ k b t : ℚ, 0 ≤ t → t ≤ b →
      W * (z * k - (1 - z) * b / 2) ≤
        wU * ((5 / 8) * k - 1 / 8 - (1 / 8) * b + (3 / 16) * t) +
          ((6115 / 10000) * k + 4 / 10 - (55 / 100) * t - (5 / 100) * b)) ∧
    -- All three k = 1 cases at z = 259/468 (with o(z) = 1/2 - 3z/4):
    (2 * (1 / 2 - 3 * z / 4) ≤ 3 * (1 - z) / 4 ∧
     2 * ((1 / 2 - 3 * z / 4) + z / 4) = 4 * (1 - z) / 4 ∧
     (1 / 2 : ℚ) ≤ 5 * (1 - z) / 4) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, by norm_num⟩
  intro k b t ht htb
  linarith

/-- Proposition B.4 (`prop:fixed-flow`): fixed-flow `S(4/7)` law `X = (1/7) B_0 + (2/7) ∑ L_ℓ`,
dilution `F_λ = (1 - λ) U + λ X` with `z = 1/2 + λ/14`, exact threshold `λ ≤ 7/12`
(ratio floor `35/24`), explicit failure at large `k` for every `λ > 7/12`, `k = 3` violation
of `10/7`, and the `K_{3,3}` block cut bound. -/
theorem fixed_flow_dilution_floor :
    -- Star law of X = (1/7) B_0 + (2/7) ∑_{ℓ ≠ 0} L_ℓ is S(4/7):
    ((2 / 7 : ℚ) * 2 = 4 / 7 ∧ (1 / 7 : ℚ) + (6 / 7) * (1 / 2) = 4 / 7) ∧
    -- Dilution mixture F_λ = (1 - λ) U + λ X:
    (∀ lam : ℚ, (1 - lam) * (1 / 2 : ℚ) + lam * (4 / 7) = 1 / 2 + lam / 14 ∧
      (1 - (1 / 2 + lam / 14)) / 4 = 1 / 8 - lam / 56) ∧
    -- Limiting excess per crossing edge vs β(λ):
    (∀ lam : ℚ, (1 + 3 * lam) / 24 ≤ 1 / 8 - lam / 56 ↔ lam ≤ 7 / 12) ∧
    -- Ratio at λ = 7/12 is 35/24:
    (2 - (1 / 2 + (7 / 12 : ℚ) / 14) = 35 / 24) ∧
    -- Violation for every λ > 7/12 (λ ≤ 1) on the k-block family (m_P = 3k - 1):
    (∀ lam : ℚ, 7 / 12 < lam → lam ≤ 1 →
      ∃ k : ℕ, 3 ≤ k ∧
        (1 / 8 - lam / 56) * (3 * (k : ℚ) - 1) <
          (1 - lam) * ((k : ℚ) / 8 - 1 / 2 + (1 / 2) * (3 / 4 : ℚ) ^ k) +
            lam * (((k : ℚ) - 1) / 2)) ∧
    -- Already k = 3 violates 10/7 (β = 3/28) at λ = 1:
    ((3 / 28 : ℚ) * (3 * 3 - 1) < ((3 : ℚ) - 1) / 2) ∧
    -- K_{3,3} split-block cut bound: for s ∈ {1..5}, internal cut ≥ 3; for s ∈ {2..5}, cut + s ≥ 6:
    (∀ s : ℕ, 1 ≤ s → s ≤ 5 → 3 ≤ 3 * s - 2 * (s ^ 2 / 4)) ∧
    (∀ s : ℕ, 2 ≤ s → s ≤ 5 → 6 ≤ 3 * s - 2 * (s ^ 2 / 4) + s) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · intro lam; constructor <;> ring
  · intro lam; constructor <;> intro h <;> linarith
  · intro lam hgt hle
    have hslope : (0 : ℚ) < (12 * lam - 7) / 28 := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (((3 / 8 : ℚ) + lam / 56) / ((12 * lam - 7) / 28))
    refine ⟨max N 3, le_max_right _ _, ?_⟩
    have hNle : (N : ℚ) ≤ ((max N 3 : ℕ) : ℚ) := by exact_mod_cast le_max_left N 3
    have h1 : ((3 / 8 : ℚ) + lam / 56) / ((12 * lam - 7) / 28) < ((max N 3 : ℕ) : ℚ) :=
      lt_of_lt_of_le hN hNle
    have h2 : (3 / 8 : ℚ) + lam / 56 < ((max N 3 : ℕ) : ℚ) * ((12 * lam - 7) / 28) :=
      (div_lt_iff₀ hslope).mp h1
    have hpow_nonneg : (0 : ℚ) ≤ (1 - lam) * ((1 / 2) * (3 / 4 : ℚ) ^ (max N 3)) := by
      have : (0 : ℚ) ≤ 1 - lam := by linarith
      positivity
    have hdiff : (1 - lam) * (((max N 3 : ℕ) : ℚ) / 8 - 1 / 2 + (1 / 2) * (3 / 4 : ℚ) ^ (max N 3)) +
        lam * ((((max N 3 : ℕ) : ℚ) - 1) / 2) -
        (1 / 8 - lam / 56) * (3 * ((max N 3 : ℕ) : ℚ) - 1) =
      ((max N 3 : ℕ) : ℚ) * ((12 * lam - 7) / 28) - ((3 / 8) + lam / 56) +
        (1 - lam) * ((1 / 2) * (3 / 4 : ℚ) ^ (max N 3)) := by
      ring
    linarith
  · intro s hs1 hs5; interval_cases s <;> decide
  · intro s hs2 hs5; interval_cases s <;> decide

/-! ### Section 3: Order-20 Bridge Criterion, `K_4` Exclusion, and 8-of-11 Near-Bipartite Shapes -/

/-- `K_4` 4-cut exclusion in a quartic atom: a 4-vertex subgraph with 6 internal edges has
boundary `4 · 4 - 2 · 6 = 4 < 6`, violating the atom cut bound. -/
theorem K4_four_cut_exclusion : 4 * 4 - 2 * 6 = 4 ∧ 4 < 6 := by decide

/-- Order-20 block decomposition arithmetic (`lem:twenty-blocks`):
1. With every leaf block of odd order `≥ 7`, at most `2` leaves fit in `20` vertices (`3 * 7 = 21 > 20`).
2. Disconnected `G = H - M` (two odd leaf blocks `≥ 7`, one cubic block of even order `≥ 6`):
   uniquely `(7, 7, 6)`.
3. Connected `G = H - M` with 2 bridges (two odd leaf blocks `≥ 7`, one even internal block `≥ 4`):
   uniquely `(7, 4, 9)` (up to reversal) or `(7, 6, 7)`.
4. Connected `G = H - M` with 1 bridge (two odd shores `7 ≤ s_1 ≤ s_2`):
   uniquely `(7, 13)` or `(9, 11)`. -/
theorem order20_block_arithmetic :
    (∀ L : ℕ, 7 * L ≤ 20 → L ≤ 2) ∧
    (∀ a b c : ℕ, 7 ≤ a → 7 ≤ b → 6 ≤ c → Odd a → Odd b → Even c → a + b + c = 20 →
      a = 7 ∧ b = 7 ∧ c = 6) ∧
    (∀ a m b : ℕ, 7 ≤ a → 7 ≤ b → 4 ≤ m → Odd a → Odd b → Even m → a ≤ b → a + m + b = 20 →
      (a = 7 ∧ m = 4 ∧ b = 9) ∨ (a = 7 ∧ m = 6 ∧ b = 7)) ∧
    (∀ s1 s2 : ℕ, 7 ≤ s1 → s1 ≤ s2 → Odd s1 → Odd s2 → s1 + s2 = 20 →
      (s1 = 7 ∧ s2 = 13) ∨ (s1 = 9 ∧ s2 = 11)) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro a b c ha hb hc ⟨ka, hka⟩ ⟨kb, hkb⟩ ⟨kc, hkc⟩ hsum; omega
  · intro a m b ha hb hm ⟨ka, hka⟩ ⟨kb, hkb⟩ ⟨km, hkm⟩ hab hsum; omega
  · intro s1 s2 h7 hle ⟨k1, hk1⟩ ⟨k2, hk2⟩ hsum; omega

/-- A loopless multigraph on 3 vertices `{0, 1, 2}` specified by its three edge multiplicities
`e01, e02, e12`. Its three nontrivial cut sizes are its three vertex degrees
`d0 = e01 + e02`, `d1 = e01 + e12`, `d2 = e02 + e12`. -/
def hasBridge3 (e01 e02 e12 : ℕ) : Prop :=
  e01 + e02 = 1 ∨ e01 + e12 = 1 ∨ e02 + e12 = 1

/-- Order-20 3-vertex contracted bridge criterion (`eq:twenty-obstruction`):
in the 3-vertex contraction of `H - M'` onto `{C_1, C, C'}`, where `d_0 = |δ_M(S_1)| ≥ 5`
and `d_2 = d_M(C')` is even, `H - M'` has a bridge iff `d_1 = d_M(C) = 1`.
Moreover, if `d_G(C) = 3` and `d_M(C) = 1`, then `d_H(C) = 4`, contradicting the atom cut bound. -/
theorem order20_three_vertex_bridge_criterion (e01 e02 e12 : ℕ)
    (hd0 : 5 ≤ e01 + e02) (hd2_even : Even (e02 + e12)) :
    (hasBridge3 e01 e02 e12 ↔ e01 + e12 = 1) ∧
    (∀ dG : ℕ, dG = 3 → e01 + e12 = 1 → dG + (e01 + e12) = 4) := by
  constructor
  · unfold hasBridge3
    have h0 : e01 + e02 ≠ 1 := by omega
    have h2 : e02 + e12 ≠ 1 := by rcases hd2_even with ⟨k, hk⟩; omega
    tauto
  · intro dG hdG hd1; omega

/-- Order-20 shore-pair census arithmetic:
`18 * 2 + 4 * 13 = 88` total shore pairs; `18 + 11 * 4 = 62` eliminated immediately by
`d_G(C) = 3`; leaving `26 = 18 + 4 + 4` remaining shore pairs. -/
theorem order20_shore_census_counts :
    18 * 2 + 4 * 13 = 88 ∧
    18 + 11 * 4 = 62 ∧
    88 - 62 = 26 ∧
    18 + 4 + 4 = 26 := by
  decide

/-! #### Near-Bipartite `|Y| = n/2 - 1` (Section 8, Theorem 8.3) -/

/-- Exact degree-sum and matching internal-edge counts for a 4-regular graph with independent
set `Y` of size `|Y| = n/2 - 1` and `X = V \ Y` of size `|X| = n/2 + 1`:
- `2 * e_X = 4 * |X| - 4 * |Y| = 8`, so `e_X = 4`,
- any perfect matching `M` uses `m_X = (|X| - |Y|) / 2 = 1` edge inside `X`, leaving `3` in `G`. -/
theorem near_bipartite_four_edge_counts (xSize ySize eX mX : ℕ)
    (hdiff : xSize = ySize + 2)
    (hdeg : 4 * xSize = 4 * ySize + 2 * eX)
    (hmatch : xSize = ySize + 2 * mX) :
    eX = 4 ∧ mX = 1 ∧ eX - mX = 3 := by
  omega

/-- Exact bridge-shore equation `3(a - b) = 2j ± 1` for `0 ≤ j ≤ 3`:
- With `+1` (exit from `X`): uniquely forces `j = 1` and `a = b + 1`.
- With `-1` (exit from `Y`): uniquely forces `j = 2` and `a = b + 1` (so the opposite shore
  has `3 - j = 1` and exits from `X`).
- No-matching lock: if `a = b + 1` and a matching uses an internal `X`-edge inside `S`,
  only `a - 2 = b - 1 < b` vertices remain in `S ∩ X` to match `S ∩ Y`. -/
theorem near_bipartite_bridge_shore_equation :
    (∀ a b j : ℤ, 0 ≤ j → j ≤ 3 → 3 * (a - b) = 2 * j + 1 → j = 1 ∧ a = b + 1) ∧
    (∀ a b j : ℤ, 0 ≤ j → j ≤ 3 → 3 * (a - b) = 2 * j - 1 → j = 2 ∧ a = b + 1 ∧ 3 - j = 1) ∧
    (∀ a b : ℤ, a = b + 1 → a - 2 < b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b j hj0 hj3 h; omega
  · intro a b j hj0 hj3 h; omega
  · intro a b h; omega

/-- The 11 simple isolate-free 4-edge graphs for the near-bipartite `|Y| = n/2 - 1` class. -/
inductive FourEdgeShape
  | K14            -- 5-vertex star (settled: Case A, K_{1,3})
  | paw            -- triangle + pendant edge (settled: Case A, K_3)
  | subdividedClaw -- claw with one edge subdivided (settled: Case A, K_{1,3})
  | K13_K2         -- claw ⊔ K_2 (settled: Case A, K_{1,3})
  | K3_K2          -- triangle ⊔ K_2 (settled: Case A, K_3)
  | C4             -- 4-cycle (settled: Case B, P_4)
  | P5             -- 5-vertex path (settled: Case B, P_4)
  | twoP3          -- 2 P_3 (settled: Case C, P_3 ⊔ K_2)
  | P4_K2          -- P_4 ⊔ K_2 (residual 1)
  | P3_2K2         -- P_3 ⊔ 2 K_2 (residual 2)
  | fourK2         -- 4 K_2 (residual 3)
  deriving DecidableEq, Repr

/-- Explicit 4-edge lists on `Fin 8` (every edge `(u, v)` with `u < v`) for all 11 shapes. -/
def shapeEdges : FourEdgeShape → List (Fin 8 × Fin 8)
  | .K14            => [(0, 1), (0, 2), (0, 3), (0, 4)]
  | .paw            => [(0, 1), (1, 2), (0, 2), (2, 3)]
  | .subdividedClaw => [(0, 1), (0, 2), (0, 3), (3, 4)]
  | .K13_K2         => [(0, 1), (0, 2), (0, 3), (4, 5)]
  | .K3_K2          => [(0, 1), (1, 2), (0, 2), (3, 4)]
  | .C4             => [(0, 1), (1, 2), (2, 3), (0, 3)]
  | .P5             => [(0, 1), (1, 2), (2, 3), (3, 4)]
  | .twoP3          => [(0, 1), (1, 2), (3, 4), (4, 5)]
  | .P4_K2          => [(0, 1), (1, 2), (2, 3), (4, 5)]
  | .P3_2K2         => [(0, 1), (1, 2), (3, 4), (5, 6)]
  | .fourK2         => [(0, 1), (2, 3), (4, 5), (6, 7)]

def allShapes : List FourEdgeShape :=
  [.K14, .paw, .subdividedClaw, .K13_K2, .K3_K2, .C4, .P5, .twoP3, .P4_K2, .P3_2K2, .fourK2]

/-- Depth-8 binary-tree universal quantifier over all 256 vertex subsets `0 ≤ mask < 256`
of `Fin 8`. Avoids 256-deep list recursion in kernel reduction. -/
def allSubsetsAux : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, acc, p => p acc
  | n + 1, acc, p => allSubsetsAux n (acc * 2) p && allSubsetsAux n (acc * 2 + 1) p

def allMasks8 (p : ℕ → Bool) : Bool := allSubsetsAux 8 0 p

/-- Soundness of the depth-8 binary-tree universal quantifier: `allMasks8 p = true` iff
`p m = true` for every `m < 256`. -/
theorem allSubsetsAux_eq_true (n : ℕ) :
    ∀ acc (p : ℕ → Bool),
      allSubsetsAux n acc p = true ↔ ∀ m < 2 ^ n, p (acc * 2 ^ n + m) = true := by
  induction n with
  | zero =>
    intro acc p
    simp [allSubsetsAux]
  | succ n ih =>
    intro acc p
    simp only [allSubsetsAux, Bool.and_eq_true, ih]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    constructor
    · rintro ⟨h0, h1⟩ m hm
      by_cases hlt : m < 2 ^ n
      · have := h0 m hlt
        rwa [show acc * 2 ^ (n + 1) + m = acc * 2 * 2 ^ n + m by ring]
      · have hle : 2 ^ n ≤ m := Nat.le_of_not_lt hlt
        have hm' : m - 2 ^ n < 2 ^ n := by omega
        have := h1 (m - 2 ^ n) hm'
        have hidx : acc * 2 ^ (n + 1) + m = (acc * 2 + 1) * 2 ^ n + (m - 2 ^ n) := by
          have hm_eq : m = 2 ^ n + (m - 2 ^ n) := (Nat.add_sub_of_le hle).symm
          conv_lhs => rw [hm_eq]
          ring
        rwa [hidx]
    · intro h
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · have := h m (by omega)
        rwa [show acc * 2 * 2 ^ n + m = acc * 2 ^ (n + 1) + m by ring]
      · have := h (2 ^ n + m) (by omega)
        rwa [show (acc * 2 + 1) * 2 ^ n + m = acc * 2 ^ (n + 1) + (2 ^ n + m) by ring]

theorem allMasks8_iff (p : ℕ → Bool) :
    allMasks8 p = true ↔ ∀ m < 256, p m = true := by
  simpa [allMasks8] using allSubsetsAux_eq_true 8 0 p

/-- Bit `v` of a vertex subset bitmask `mask : ℕ` on `Fin 8`. -/
def bitIn (mask : ℕ) (v : Fin 8) : Bool :=
  (mask >>> v.val) % 2 == 1

def edgeInside (mask : ℕ) (e : Fin 8 × Fin 8) : Bool :=
  bitIn mask e.1 && bitIn mask e.2

def edgeOutside (mask : ℕ) (e : Fin 8 × Fin 8) : Bool :=
  !bitIn mask e.1 && !bitIn mask e.2

def edgeCrosses (mask : ℕ) (e : Fin 8 × Fin 8) : Bool :=
  bitIn mask e.1 != bitIn mask e.2

def edgesMeet (e f : Fin 8 × Fin 8) : Bool :=
  e.1 == f.1 || e.1 == f.2 || e.2 == f.1 || e.2 == f.2

/-- Case A bridge-blocking check on a 3-edge graph `G3`:
every vertex subset `S` containing exactly 1 edge of `G3` has at least 2 edges of `G3`
crossing `S` (impossible for a bridge-shore with total cut 1). -/
def noSingleEdgeBridgeShore (G3 : List (Fin 8 × Fin 8)) : Bool :=
  allMasks8 fun mask =>
    let j := (G3.filter (edgeInside mask)).length
    let c := (G3.filter (edgeCrosses mask)).length
    !(j == 1 && c ≤ 1)

/-- Cases B & C bridge-blocking check on `(G3, f)`:
every vertex subset `S` containing exactly 1 edge of `G3` with at most 1 crossing edge in `G3`
either contains `f` inside `S`, or has its unique crossing edge in `G3` and `f` as the unique
internal edge of `V \ S` (hence a matching of `G` through `f` blocks every bridge). -/
def forcedEdgeBlocksBridge (G3 : List (Fin 8 × Fin 8)) (f : Fin 8 × Fin 8) : Bool :=
  allMasks8 fun mask =>
    let j := (G3.filter (edgeInside mask)).length
    let c := (G3.filter (edgeCrosses mask)).length
    let o := (G3.filter (edgeOutside mask)).length
    !(j == 1 && c ≤ 1) ||
      edgeInside mask f ||
      (c == 1 && o == 1 && edgeOutside mask f)

/-- A 4-edge graph `Γ` is settled by the Theorem 8.3 adjacent-pair mechanism iff either:
- (Case A) some edge `e ∈ Γ` leaves `Γ - e` with `noSingleEdgeBridgeShore`, or
- (Cases B/C) some pair of adjacent edges `e, f ∈ Γ` leaves `Γ - e` blocked by `f`. -/
def settledByTheorem8_3 (s : FourEdgeShape) : Bool :=
  let E := shapeEdges s
  E.any fun e =>
    let G3 := E.erase e
    noSingleEdgeBridgeShore G3 ||
    G3.any fun f => edgesMeet e f && forcedEdgeBlocksBridge G3 f

/-- Complete certification of the near-bipartite `|Y| = n/2 - 1` case split across all 11 simple 4-edge
isolate-free graphs:
1. Every shape has exactly 4 distinct simple edges (`u < v`, no duplicates).
2. Exactly 8 of the 11 shapes are settled by Cases A/B/C:
   - Case A (5 shapes): `K14`, `paw`, `subdividedClaw`, `K13_K2`, `K3_K2`.
   - Case B (2 shapes): `C4`, `P5`.
   - Case C (1 shape): `twoP3`.
3. None of the 3 remaining shapes (`P4_K2`, `P3_2K2`, `fourK2`) satisfies the adjacent-pair
   mechanism. -/
theorem near_bipartite_eight_of_eleven_shapes :
    allShapes.length = 11 ∧
    (allShapes.all fun s => (shapeEdges s).length == 4 && decide (shapeEdges s).Nodup &&
      (shapeEdges s).all fun e => decide (e.1 < e.2)) = true ∧
    (allShapes.filter settledByTheorem8_3).length = 8 ∧
    (allShapes.filter fun s => !settledByTheorem8_3 s) = [.P4_K2, .P3_2K2, .fourK2] ∧
    -- Explicit per-shape Case A/B/C witnesses:
    noSingleEdgeBridgeShore ((shapeEdges .K14).erase (0, 4)) = true ∧
    noSingleEdgeBridgeShore ((shapeEdges .paw).erase (2, 3)) = true ∧
    noSingleEdgeBridgeShore ((shapeEdges .subdividedClaw).erase (3, 4)) = true ∧
    noSingleEdgeBridgeShore ((shapeEdges .K13_K2).erase (4, 5)) = true ∧
    noSingleEdgeBridgeShore ((shapeEdges .K3_K2).erase (3, 4)) = true ∧
    (edgesMeet (0, 3) (0, 1) && forcedEdgeBlocksBridge ((shapeEdges .C4).erase (0, 3)) (0, 1)) = true ∧
    (edgesMeet (0, 1) (1, 2) && forcedEdgeBlocksBridge ((shapeEdges .P5).erase (0, 1)) (1, 2)) = true ∧
    (edgesMeet (0, 1) (1, 2) && forcedEdgeBlocksBridge ((shapeEdges .twoP3).erase (0, 1)) (1, 2)) = true := by
  decide

end HalfIntegralTSP.GlobalCornerTransferAndOrder20
