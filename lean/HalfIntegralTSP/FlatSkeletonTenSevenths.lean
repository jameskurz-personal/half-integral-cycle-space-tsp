module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

@[expose] public section

/-!
# Flat Cubic-Skeleton `10/7` Algebraic and Continuous-Integration Engine

This module formalizes the flat cubic-skeleton theorem and its three core engines:

1. **Continuous-Integration Independent Deletion Inequality (Lemma `independent-deletion`):**
   - Exact multilinear deletion expectation `deletionExpect w x` for deleting edges `e ∈ E`
     independently with probabilities `x e ∈ [0, 1]`.
   - Exact partial-derivative identity (`hasDerivAt_deletionExpect_along`), unit-step bound
     `∂_e F(x) ≤ 1`, and finite-graph cut-boundary Euler inequality
     `∑_e x_e ∂_e F(x) ≥ (k/2) F(x)` on any finite connected multigraph of minimum cut `k ≥ 2`.
   - Piecewise-smooth antiderivative `H(t) = t^(-a) F(x(t)) - (1/a) ∑_e min(q_e, t⁻¹)^a` on
     `[1, ∞)`: continuous everywhere, nonnegative derivative off the finitely many breakpoints
     `{1 / q_e}`, monotone nondecreasing by induction on breakpoints + MVT, and `H(t) → 0`
     as `t → ∞`, yielding `F(q) ≤ (2/k) ∑_e q_e^(k/2)`.

2. **Exact Quadratic Decoupling Inequality (`eq:bead-change`):**
   - For all `x, y ∈ [0, 1]` and `g(t) = max(t², t/2)`:
     `(x + y - x y)² - x y ≤ g(x) + g(y)`.
   - Summed bead-change inequality across a cubic skeleton and hub-table bounds (`5 m_h / 32`).

3. **Exact Flat-Skeleton `10/7` Assembly:**
   - Tight uniform potential parameters (`b = 43/448`, `w_4 = 30/7`).
   - Exact mixture assembly under both `Δ ≤ (5/192) m + 1/4` (yielding `(3/28) m - 99/448`)
     and `Δ ≤ (5/192) m + 1/2` (yielding `(3/28) m - 51/448`), plus `p = 2` boundary case,
     bundle-merge pullback (`3/14 = 2 * 3/28`), expected label load `≤ 5/7`, and tour ratio
     `≤ 10/7`.
-/

namespace HalfIntegralTSP.FlatSkeletonTenSevenths

open Filter Topology

/-! ### Section 1: Multilinear Independent-Deletion Polynomial and Partial Derivatives -/

section Multilinear

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Probability weight of surviving edge set `S` when each edge `e` is deleted independently
with probability `x e` (surviving with probability `1 - x e`). -/
def delProb (x : E → ℝ) (S : Finset E) : ℝ :=
  (∏ e ∈ S, (1 - x e)) * (∏ e ∈ Sᶜ, x e)

/-- Multilinear expectation `F(x) = ∑_{S ⊆ E} P_x(S) w(S)`. -/
def deletionExpect (w : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ S : Finset E, delProb x S * w S

/-- Exact partial derivative `∂_e F(x)`: expected marginal drop `w(S) - w(insert e S)`
conditioned on `e` being removed from the surviving set. -/
def partialDel (w : Finset E → ℝ) (e : E) (x : E → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
    (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e') * (w S - w (insert e S))

/-- `delProb x S ≥ 0` whenever `x e ∈ [0, 1]` for all `e`. -/
lemma delProb_nonneg {x : E → ℝ} (hx0 : ∀ e, 0 ≤ x e) (hx1 : ∀ e, x e ≤ 1) (S : Finset E) :
    0 ≤ delProb x S := by
  unfold delProb
  exact mul_nonneg
    (Finset.prod_nonneg fun e _ => by linarith [hx1 e])
    (Finset.prod_nonneg fun e _ => hx0 e)

/-- Elementary product bound on `[0, 1]`. -/
lemma finset_prod_le_one_of_mem_Icc {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Elementary product rule for `HasDerivAt` over a finite set `s`. -/
lemma hasDerivAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun r => ∏ i ∈ s, f i r)
      (∑ i ∈ s, f' i t * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a t) t := hf a (Finset.mem_insert_self a s)
    have hfs : HasDerivAt (fun r => ∏ i ∈ s, f i r)
        (∑ i ∈ s, f' i t * ∏ j ∈ s.erase i, f j t) t :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfun : (fun r => ∏ i ∈ insert a s, f i r) = fun r => f a r * ∏ i ∈ s, f i r := by
      funext r
      exact Finset.prod_insert ha
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    have ha_not : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    have herase : (insert a s).erase i = insert a (s.erase i) :=
      Finset.erase_insert_of_ne hne.symm
    rw [herase, Finset.prod_insert ha_not]
    ring

/-- Elementary `ContinuousOn` for `min` of two real-valued functions via `min a b = (a + b - |a - b|) / 2`. -/
lemma continuousOn_min' {f g : ℝ → ℝ} {U : Set ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ContinuousOn (fun r => min (f r) (g r)) U := by
  have heq : (fun r => min (f r) (g r)) = fun r => (f r + g r - |f r - g r|) / 2 := by
    funext r
    rcases le_total (f r) (g r) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [heq]
  exact ((hf.add hg).sub (hf.sub hg).abs).div_const 2

/-- Elementary `ContinuousOn` for finite sums. -/
lemma continuousOn_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (U : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun r => ∑ i ∈ s, f i r) U := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun r => ∑ i ∈ insert a s, f i r) = fun r => f a r + ∑ i ∈ s, f i r := by
      funext r; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Elementary `ContinuousOn` for finite products. -/
lemma continuousOn_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (U : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun r => ∏ i ∈ s, f i r) U := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun r => ∏ i ∈ insert a s, f i r) = fun r => f a r * ∏ i ∈ s, f i r := by
      funext r; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Elementary `Tendsto` for finite sums tending to `0`. -/
lemma tendsto_sum_zero' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun r => ∑ i ∈ s, f i r) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun r => ∑ i ∈ insert a s, f i r) = fun r => f a r + ∑ i ∈ s, f i r := by
      funext r; exact Finset.sum_insert ha
    rw [hfun]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The deletion probabilities `delProb x S` sum to `1` over all `S : Finset E`. -/
lemma sum_delProb_eq_one (x : E → ℝ) : ∑ S : Finset E, delProb x S = 1 := by
  have hpow :
      ∏ e : E, ((1 - x e) + x e) =
      ∑ S ∈ (Finset.univ : Finset E).powerset,
        (∏ e ∈ S, (1 - x e)) * (∏ e ∈ (Finset.univ : Finset E) \ S, x e) :=
    Finset.prod_add (fun e => 1 - x e) x Finset.univ
  have h1 : ∏ e : E, ((1 - x e) + x e) = 1 := by simp
  rw [h1] at hpow
  rw [hpow, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [delProb, Finset.compl_eq_univ_sdiff]

/-- On the sub-hypercube without edge `e`, the marginal weights also sum to `1`. -/
lemma sum_marginalProb_eq_one (e : E) (x : E → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
      (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e') = 1 := by
  let U : Finset E := Finset.univ.erase e
  have hpow :
      ∏ e' ∈ U, ((1 - x e') + x e') =
      ∑ S ∈ U.powerset, (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ U \ S, x e') :=
    Finset.prod_add (fun e' => 1 - x e') x U
  have h1 : ∏ e' ∈ U, ((1 - x e') + x e') = 1 := by simp
  rw [h1] at hpow
  have hset : Finset.univ.filter (fun S : Finset E => e ∉ S) = U.powerset := by
    ext S
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_erase, and_true]
    constructor
    · intro h a ha heq; exact h (heq ▸ ha)
    · intro h he; exact h he rfl
  calc
    ∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
        (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e')
      = ∑ S ∈ U.powerset, (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ U \ S, x e') := by
        rw [hset]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hEq : Sᶜ.erase e = U \ S := by
          ext a
          simp only [U, Finset.mem_erase, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ,
            and_true]
        rw [hEq]
    _ = 1 := hpow.symm

/-- **Unit-Step Partial Derivative Bound (`∂_e F(x) ≤ 1`):**
If inserting an edge `e` lowers `w` by at most `1`, then `∂_e F(x) ≤ 1` for all `x ∈ [0, 1]^E`. -/
theorem partialDel_le_one (w : Finset E → ℝ) (e : E) (x : E → ℝ)
    (hx0 : ∀ e', 0 ≤ x e') (hx1 : ∀ e', x e' ≤ 1)
    (hstep : ∀ S : Finset E, e ∉ S → w S - w (insert e S) ≤ 1) :
    partialDel w e x ≤ 1 := by
  unfold partialDel
  calc
    ∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
        (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e') * (w S - w (insert e S))
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
        (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e') * 1 := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hnot : e ∉ S := (Finset.mem_filter.mp hS).2
        have hnonneg : 0 ≤ (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e') :=
          mul_nonneg
            (Finset.prod_nonneg fun a _ => by linarith [hx1 a])
            (Finset.prod_nonneg fun a _ => hx0 a)
        exact mul_le_mul_of_nonneg_left (hstep S hnot) hnonneg
    _ = 1 := by
        simp [sum_marginalProb_eq_one]

/-- Exact Euler identity: `∑_e x_e ∂_e F(x)` equals the expectation over `S` of the sum
`∑_{e ∈ Sᶜ} (w S - w (insert e S))`. -/
theorem sum_mul_partialDel_eq (w : Finset E → ℝ) (x : E → ℝ) :
    ∑ e : E, x e * partialDel w e x =
    ∑ S : Finset E, delProb x S * ∑ e ∈ Sᶜ, (w S - w (insert e S)) := by
  simp_rw [partialDel, Finset.mul_sum]
  have hterm : ∀ (e : E) (S : Finset E), e ∉ S →
      x e * ((∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e') * (w S - w (insert e S))) =
      delProb x S * (w S - w (insert e S)) := by
    intro e S hnot
    have hec : e ∈ Sᶜ := Finset.mem_compl.mpr hnot
    have hprod : x e * ∏ e' ∈ Sᶜ.erase e, x e' = ∏ e' ∈ Sᶜ, x e' :=
      Finset.mul_prod_erase Sᶜ x hec
    unfold delProb
    calc
      x e * ((∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e') * (w S - w (insert e S)))
        = (∏ e' ∈ S, (1 - x e')) * (x e * ∏ e' ∈ Sᶜ.erase e, x e') * (w S - w (insert e S)) := by
          ring
      _ = (∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ, x e') * (w S - w (insert e S)) := by
          rw [hprod]
  have hL :
      ∑ e : E, ∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
        x e * ((∏ e' ∈ S, (1 - x e')) * (∏ e' ∈ Sᶜ.erase e, x e') * (w S - w (insert e S))) =
      ∑ e : E, ∑ S : Finset E,
        if e ∉ S then delProb x S * (w S - w (insert e S)) else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hnot : e ∉ S
    · simp only [hnot]
      exact hterm e S hnot
    · simp only [hnot, ite_false]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun e : E => e ∉ S) = Sᶜ := by
    ext e; simp
  rw [hfilt]

/-- Derivative of `t ↦ delProb (fun e => x e t) S`. -/
lemma hasDerivAt_delProb (x x' : E → ℝ → ℝ) (t : ℝ)
    (hx : ∀ e, HasDerivAt (x e) (x' e t) t) (S : Finset E) :
    HasDerivAt (fun s => delProb (fun e => x e s) S)
      ((∑ e ∈ S, (-x' e t) * (∏ e' ∈ S.erase e, (1 - x e' t))) * (∏ e' ∈ Sᶜ, x e' t) +
       (∏ e' ∈ S, (1 - x e' t)) * (∑ e ∈ Sᶜ, x' e t * (∏ e' ∈ Sᶜ.erase e, x e' t))) t := by
  unfold delProb
  have h1 : HasDerivAt (fun s => ∏ e ∈ S, (1 - x e s))
      (∑ e ∈ S, (-x' e t) * ∏ e' ∈ S.erase e, (1 - x e' t)) t :=
    hasDerivAt_finset_prod' S (fun e s => 1 - x e s) (fun e s => -x' e s) t fun e _ =>
      ((hasDerivAt_const t (1 : ℝ)).sub (hx e)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => ∏ e ∈ Sᶜ, x e s)
      (∑ e ∈ Sᶜ, x' e t * ∏ e' ∈ Sᶜ.erase e, x e' t) t :=
    hasDerivAt_finset_prod' Sᶜ x x' t fun e _ => hx e
  exact h1.mul h2

/-- **Exact Chain-Rule Derivative for Multilinear Deletion Expectation:**
If each coordinate curve `x e` has derivative `x' e t` at `t`, then
`(d/dt) F(x(t)) = ∑_e x'_e(t) * ∂_e F(x(t))`. -/
theorem hasDerivAt_deletionExpect_along (w : Finset E → ℝ) (x x' : E → ℝ → ℝ) (t : ℝ)
    (hx : ∀ e, HasDerivAt (x e) (x' e t) t) :
    HasDerivAt (fun s => deletionExpect w (fun e => x e s))
      (∑ e : E, x' e t * partialDel w e (fun e' => x e' t)) t := by
  have hsum : HasDerivAt (fun s => ∑ S : Finset E, delProb (fun e => x e s) S * w S)
      (∑ S : Finset E,
        (((∑ e ∈ S, (-x' e t) * (∏ e' ∈ S.erase e, (1 - x e' t))) * (∏ e' ∈ Sᶜ, x e' t) +
          (∏ e' ∈ S, (1 - x e' t)) * (∑ e ∈ Sᶜ, x' e t * (∏ e' ∈ Sᶜ.erase e, x e' t))) * w S)) t :=
    HasDerivAt.fun_sum fun S _ => (hasDerivAt_delProb x x' t hx S).mul_const (w S)
  refine hsum.congr_deriv ?_
  have hsplit :
      ∑ S : Finset E,
        (((∑ e ∈ S, (-x' e t) * (∏ e' ∈ S.erase e, (1 - x e' t))) * (∏ e' ∈ Sᶜ, x e' t) +
          (∏ e' ∈ S, (1 - x e' t)) * (∑ e ∈ Sᶜ, x' e t * (∏ e' ∈ Sᶜ.erase e, x e' t))) * w S) =
      (∑ S : Finset E, ∑ e ∈ Sᶜ,
          x' e t * ((∏ e' ∈ S, (1 - x e' t)) * (∏ e' ∈ Sᶜ.erase e, x e' t) * w S)) -
      (∑ S : Finset E, ∑ e ∈ S,
          x' e t * ((∏ e' ∈ S.erase e, (1 - x e' t)) * (∏ e' ∈ Sᶜ, x e' t) * w S)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    have hneg :
        ∑ e ∈ S, (-x' e t) * (∏ e' ∈ S.erase e, (1 - x e' t)) * (∏ e' ∈ Sᶜ, x e' t) * w S =
        -(∑ e ∈ S, x' e t * ((∏ e' ∈ S.erase e, (1 - x e' t)) * (∏ e' ∈ Sᶜ, x e' t) * w S)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hpos :
        ∑ e ∈ Sᶜ, (∏ e' ∈ S, (1 - x e' t)) * (x' e t * (∏ e' ∈ Sᶜ.erase e, x e' t)) * w S =
        ∑ e ∈ Sᶜ, x' e t * ((∏ e' ∈ S, (1 - x e' t)) * (∏ e' ∈ Sᶜ.erase e, x e' t) * w S) := by
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hneg, hpos]
    ring
  rw [hsplit]
  have hpos_swap :
      ∑ S : Finset E, ∑ e ∈ Sᶜ,
          x' e t * ((∏ e' ∈ S, (1 - x e' t)) * (∏ e' ∈ Sᶜ.erase e, x e' t) * w S) =
      ∑ e : E, ∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
          x' e t * ((∏ e' ∈ S, (1 - x e' t)) * (∏ e' ∈ Sᶜ.erase e, x e' t) * w S) := by
    trans (∑ S : Finset E, ∑ e : E,
      if e ∉ S then x' e t * ((∏ e' ∈ S, (1 - x e' t)) * (∏ e' ∈ Sᶜ.erase e, x e' t) * w S) else 0)
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter]
  have hneg_swap :
      ∑ S : Finset E, ∑ e ∈ S,
          x' e t * ((∏ e' ∈ S.erase e, (1 - x e' t)) * (∏ e' ∈ Sᶜ, x e' t) * w S) =
      ∑ e : E, ∑ S ∈ Finset.univ.filter (fun S : Finset E => e ∉ S),
          x' e t * ((∏ e' ∈ S, (1 - x e' t)) * (∏ e' ∈ Sᶜ.erase e, x e' t) * w (insert e S)) := by
    trans (∑ S : Finset E, ∑ e : E,
      if e ∈ S then x' e t * ((∏ e' ∈ S.erase e, (1 - x e' t)) * (∏ e' ∈ Sᶜ, x e' t) * w S) else 0)
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij (fun S => insert e S) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact Finset.mem_insert_self e S
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
        have h := congrArg (fun T => T.erase e) heq
        simpa [Finset.erase_insert hS₁, Finset.erase_insert hS₂] using h
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨T.erase e, ?_, Finset.insert_erase hT⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.notMem_erase e T
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have h1 : (insert e S).erase e = S := Finset.erase_insert hS
        have h2 : (insert e S)ᶜ = Sᶜ.erase e := by
          ext a
          simp [Finset.mem_erase]
        rw [h1, h2]
  rw [hpos_swap, hneg_swap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [partialDel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Boundedness of `deletionExpect w x` on `[0, 1]^E`. -/
lemma abs_deletionExpect_le (w : Finset E → ℝ) (x : E → ℝ)
    (hx0 : ∀ e, 0 ≤ x e) (hx1 : ∀ e, x e ≤ 1) :
    |deletionExpect w x| ≤ ∑ S : Finset E, |w S| := by
  unfold deletionExpect
  calc
    |∑ S : Finset E, delProb x S * w S|
      ≤ ∑ S : Finset E, |delProb x S * w S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : Finset E, |w S| := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [abs_mul, abs_of_nonneg (delProb_nonneg hx0 hx1 S)]
        have hle1 : delProb x S ≤ 1 := by
          unfold delProb
          have hA : ∏ e ∈ S, (1 - x e) ≤ 1 :=
            finset_prod_le_one_of_mem_Icc S (fun e => 1 - x e)
              (fun e _ => by linarith [hx1 e]) (fun e _ => by linarith [hx0 e])
          have hB : ∏ e ∈ Sᶜ, x e ≤ 1 :=
            finset_prod_le_one_of_mem_Icc Sᶜ x (fun e _ => hx0 e) (fun e _ => hx1 e)
          have hB0 : 0 ≤ ∏ e ∈ Sᶜ, x e := Finset.prod_nonneg fun e _ => hx0 e
          nlinarith
        nlinarith [abs_nonneg (w S)]

end Multilinear

/-! ### Section 2: Piecewise-Smooth Antiderivative and Continuous-Integration Deletion Lemma -/

/-- **Piecewise Monotonicity off a Finite Breakpoint Set:**
If `H : ℝ → ℝ` is continuous on `[a₀, ∞)` and has a nonnegative derivative at every `t > a₀`
outside a finite set `B : Finset ℝ`, then `H` is monotone nondecreasing on `[a₀, ∞)`. -/
theorem monotoneOn_of_hasDerivAt_nonneg_off_finset
    {H : ℝ → ℝ} {a₀ : ℝ} {B : Finset ℝ}
    (hcont : ContinuousOn H (Set.Ici a₀))
    (hderiv : ∀ t, a₀ < t → t ∉ B → ∃ d ≥ 0, HasDerivAt H d t) :
    MonotoneOn H (Set.Ici a₀) := by
  have haux : ∀ n : ℕ, ∀ u v : ℝ, a₀ ≤ u → u ≤ v →
      (B.filter fun b => u < b ∧ b < v).card = n → H u ≤ H v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hu huv hcard
      by_cases heq : u = v
      · subst heq; exact le_rfl
      by_cases hempty : (B.filter fun b => u < b ∧ b < v) = ∅
      · have hnoB : ∀ t ∈ Set.Ioo u v, t ∉ B := by
          intro t ht htB
          have hmem : t ∈ B.filter (fun b => u < b ∧ b < v) :=
            Finset.mem_filter.mpr ⟨htB, ht.1, ht.2⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty t hmem
        have hcont_uv : ContinuousOn H (Set.Icc u v) :=
          hcont.mono fun t ht => le_trans hu ht.1
        have hdiff_uv : DifferentiableOn ℝ H (interior (Set.Icc u v)) := by
          rw [interior_Icc]
          intro t ht
          obtain ⟨d, _, hd⟩ := hderiv t (lt_of_le_of_lt hu ht.1) (hnoB t ht)
          exact hd.differentiableAt.differentiableWithinAt
        have hder_nonneg : ∀ t ∈ interior (Set.Icc u v), 0 ≤ deriv H t := by
          rw [interior_Icc]
          intro t ht
          obtain ⟨d, hd0, hd⟩ := hderiv t (lt_of_le_of_lt hu ht.1) (hnoB t ht)
          rw [hd.deriv]
          exact hd0
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc u v) hcont_uv hdiff_uv hder_nonneg
        exact hmono (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv
      · have hne : (B.filter fun b => u < b ∧ b < v).Nonempty :=
          Finset.ne_empty_iff_nonempty.mp hempty
        let b := (B.filter fun b => u < b ∧ b < v).min' hne
        have hb_mem : b ∈ B.filter fun b => u < b ∧ b < v := Finset.min'_mem _ hne
        have hub : u < b := (Finset.mem_filter.mp hb_mem).2.1
        have hbv : b < v := (Finset.mem_filter.mp hb_mem).2.2
        have hleft_empty : (B.filter fun c => u < c ∧ c < b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hc' := Finset.mem_filter.mp hc
          have hc_in : c ∈ B.filter fun x => u < x ∧ x < v :=
            Finset.mem_filter.mpr ⟨hc'.1, hc'.2.1, lt_trans hc'.2.2 hbv⟩
          have hble : b ≤ c := Finset.min'_le _ c hc_in
          linarith [hc'.2.2]
        have hright_ssub : (B.filter fun c => b < c ∧ c < v) ⊂ (B.filter fun c => u < c ∧ c < v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro c hc
            have hc' := Finset.mem_filter.mp hc
            exact Finset.mem_filter.mpr ⟨hc'.1, lt_trans hub hc'.2.1, hc'.2.2⟩
          · intro heq'
            have : b ∈ B.filter fun c => b < c ∧ c < v := heq' ▸ hb_mem
            exact lt_irrefl b (Finset.mem_filter.mp this).2.1
        have hleft_lt : (B.filter fun c => u < c ∧ c < b).card < n := by
          rw [hleft_empty, Finset.card_empty, ← hcard]
          exact Finset.card_pos.mpr hne
        have hright_lt : (B.filter fun c => b < c ∧ c < v).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hright_ssub
        have h1 : H u ≤ H b := ih _ hleft_lt u b hu hub.le rfl
        have h2 : H b ≤ H v := ih _ hright_lt b v (le_trans hu hub.le) hbv.le rfl
        exact le_trans h1 h2
  intro u hu v _ huv
  exact haux _ u v hu huv rfl

/-- **Continuous-Integration Independent-Deletion Inequality (Abstract Multilinear Form):**
For any multilinear expectation `F(x) = deletionExpect w x` satisfying the unit-step property
`w(S) - w(insert e S) ≤ 1` and the cut-boundary Euler inequality
`∑_e x_e ∂_e F(x) ≥ (k/2) F(x)` on `[0, 1]^E` (with `k ≥ 2`), every deletion vector
`q : E → [0, 1]` satisfies
`F(q) ≤ (2 / k) * ∑_e q_e^(k / 2)`. -/
theorem continuous_integration_deletion_ineq {E : Type*} [Fintype E] [DecidableEq E]
    (w : Finset E → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hstep : ∀ S : Finset E, ∀ e : E, e ∉ S → w S - w (insert e S) ≤ 1)
    (heuler : ∀ x : E → ℝ, (∀ e, 0 ≤ x e) → (∀ e, x e ≤ 1) →
      ((k : ℝ) / 2) * deletionExpect w x ≤ ∑ e : E, x e * partialDel w e x)
    (q : E → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) :
    deletionExpect w q ≤ (2 / (k : ℝ)) * ∑ e : E, (q e) ^ ((k : ℝ) / 2) := by
  let a : ℝ := (k : ℝ) / 2
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  let xcurve : E → ℝ → ℝ := fun e t => min 1 (t * q e)
  let f : ℝ → ℝ := fun t => deletionExpect w (fun e => xcurve e t)
  let H : ℝ → ℝ := fun t =>
    t ^ (-a) * f t - (1 / a) * ∑ e : E, (min (q e) t⁻¹) ^ a
  let B : Finset ℝ := Finset.univ.image (fun e : E => (q e)⁻¹)
  -- 1. Continuity of H on [1, ∞)
  have hcont_x : ∀ e, ContinuousOn (xcurve e) (Set.Ici (1 : ℝ)) := fun e =>
    continuousOn_min' continuousOn_const (continuousOn_id.mul continuousOn_const)
  have hcont_f : ContinuousOn f (Set.Ici (1 : ℝ)) := by
    unfold f deletionExpect delProb
    refine continuousOn_sum' Finset.univ _ _ fun S _ => ?_
    refine ContinuousOn.mul ?_ continuousOn_const
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_prod' S _ _ fun e _ => continuousOn_const.sub (hcont_x e)
    · exact continuousOn_prod' Sᶜ _ _ fun e _ => hcont_x e
  have hcont_H : ContinuousOn H (Set.Ici (1 : ℝ)) := by
    unfold H
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul ?_ hcont_f
      exact continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
    · refine ContinuousOn.mul continuousOn_const ?_
      refine continuousOn_sum' Finset.univ _ _ fun e _ => ?_
      have hmin : ContinuousOn (fun t : ℝ => min (q e) t⁻¹) (Set.Ici (1 : ℝ)) :=
        continuousOn_min' continuousOn_const
          (continuousOn_id.inv₀ fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
      exact hmin.rpow_const fun _ _ => Or.inr ha_pos.le
  -- 2. Nonnegative derivative off B for t > 1
  have hderiv_H : ∀ t : ℝ, 1 < t → t ∉ B → ∃ d ≥ 0, HasDerivAt H d t := by
    intro t ht1 htB
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hneq : ∀ e : E, t * q e ≠ 1 := by
      intro e heq
      have hq_ne : q e ≠ 0 := by
        intro hq0'
        rw [hq0', mul_zero] at heq
        norm_num at heq
      have ht_eq : t = (q e)⁻¹ := by
        field_simp [hq_ne] at heq ⊢
        linarith
      exact htB (ht_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ e))
    let x' : E → ℝ → ℝ := fun e _ => if t * q e < 1 then q e else 0
    have hx_deriv : ∀ e : E, HasDerivAt (xcurve e) (x' e t) t := by
      intro e
      by_cases hlt : t * q e < 1
      · have hopen : ∀ᶠ s in 𝓝 t, s * q e < 1 :=
          (continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds hlt)
        have hev : xcurve e =ᶠ[𝓝 t] fun s => s * q e := by
          filter_upwards [hopen] with s hs
          simp [xcurve, min_eq_right hs.le]
        have hlin : HasDerivAt (fun s => s * q e) (q e) t := by
          simpa using (hasDerivAt_id t).mul_const (q e)
        have hres := hlin.congr_of_eventuallyEq hev
        simpa [x', hlt] using hres
      · have hgt : 1 < t * q e := lt_of_le_of_ne (not_lt.mp hlt) (hneq e).symm
        have hopen : ∀ᶠ s in 𝓝 t, 1 < s * q e :=
          (continuous_id.mul continuous_const).continuousAt.eventually (lt_mem_nhds hgt)
        have hev : xcurve e =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [hopen] with s hs
          simp [xcurve, min_eq_left hs.le]
        have hcon : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
        have hres := hcon.congr_of_eventuallyEq hev
        simpa [x', hlt] using hres
    have hf_deriv : HasDerivAt f
        (∑ e : E, x' e t * partialDel w e (fun e' => xcurve e' t)) t :=
      hasDerivAt_deletionExpect_along w xcurve x' t hx_deriv
    have hpow_deriv : HasDerivAt (fun s : ℝ => s ^ (-a)) ((-a) * t ^ (-a - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_ne)
    have hterm1 : HasDerivAt (fun s : ℝ => s ^ (-a) * f s)
        ((-a) * t ^ (-a - 1) * f t +
          t ^ (-a) * ∑ e : E, x' e t * partialDel w e (fun e' => xcurve e' t)) t :=
      hpow_deriv.mul hf_deriv
    let h' : E → ℝ := fun e => if t * q e < 1 then 0 else (-a) * t ^ (-a - 1)
    have hmin_deriv : ∀ e : E, HasDerivAt (fun s : ℝ => (min (q e) s⁻¹) ^ a) (h' e) t := by
      intro e
      by_cases hlt : t * q e < 1
      · have hopen : ∀ᶠ s in 𝓝 t, 0 < s ∧ s * q e < 1 :=
          (continuous_id.continuousAt.eventually (lt_mem_nhds ht_pos)).and
            ((continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds hlt))
        have hev : (fun s : ℝ => (min (q e) s⁻¹) ^ a) =ᶠ[𝓝 t] fun _ => (q e) ^ a := by
          filter_upwards [hopen] with s hs
          have hle : q e ≤ s⁻¹ := by
            rw [← one_div, le_div_iff₀ hs.1]
            linarith [hs.2]
          simp [min_eq_left hle]
        have hcon := (hasDerivAt_const t ((q e) ^ a)).congr_of_eventuallyEq hev
        simpa [h', hlt] using hcon
      · have hgt : 1 < t * q e := lt_of_le_of_ne (not_lt.mp hlt) (hneq e).symm
        have hopen : ∀ᶠ s in 𝓝 t, 0 < s ∧ 1 < s * q e :=
          (continuous_id.continuousAt.eventually (lt_mem_nhds ht_pos)).and
            ((continuous_id.mul continuous_const).continuousAt.eventually (lt_mem_nhds hgt))
        have hev : (fun s : ℝ => (min (q e) s⁻¹) ^ a) =ᶠ[𝓝 t] fun s => s ^ (-a) := by
          filter_upwards [hopen] with s hs
          have hle : s⁻¹ ≤ q e := by
            have h1 : 1 / s ≤ q e := (div_le_iff₀ hs.1).mpr (by linarith [hs.2])
            simpa [one_div] using h1
          rw [min_eq_right hle, Real.inv_rpow hs.1.le, Real.rpow_neg hs.1.le]
        have hres := hpow_deriv.congr_of_eventuallyEq hev
        simpa [h', hlt] using hres
    have hterm2 : HasDerivAt (fun s : ℝ => (1 / a) * ∑ e : E, (min (q e) s⁻¹) ^ a)
        ((1 / a) * ∑ e : E, h' e) t :=
      (HasDerivAt.fun_sum fun e _ => hmin_deriv e).const_mul (1 / a)
    have hH_deriv := hterm1.sub hterm2
    refine ⟨_, ?_, hH_deriv⟩
    have hx0' : ∀ e, 0 ≤ xcurve e t := fun e =>
      le_min zero_le_one (mul_nonneg ht_pos.le (hq0 e))
    have hx1' : ∀ e, xcurve e t ≤ 1 := fun e => min_le_left 1 _
    have heul := heuler (fun e => xcurve e t) hx0' hx1'
    have hpart_le : ∀ e, partialDel w e (fun e' => xcurve e' t) ≤ 1 := fun e =>
      partialDel_le_one w e _ hx0' hx1' fun S hnot => hstep S e hnot
    have hrpow_split : t ^ (-a) = t * t ^ (-a - 1) := by
      have : t ^ (1 : ℝ) * t ^ (-a - 1) = t ^ (1 + (-a - 1)) :=
        (Real.rpow_add ht_pos 1 (-a - 1)).symm
      rw [Real.rpow_one] at this
      have hexp : (1 : ℝ) + (-a - 1) = -a := by ring
      rw [hexp] at this
      exact this.symm
    have hpow_pos : 0 < t ^ (-a - 1) := Real.rpow_pos_of_pos ht_pos (-a - 1)
    have hinner :
        (-a) * f t +
          t * (∑ e : E, x' e t * partialDel w e (fun e' => xcurve e' t)) +
          (∑ e : E, if t * q e < 1 then (0 : ℝ) else 1) ≥ 0 := by
      have hterm_cmp :
          ∑ e : E, (xcurve e t * partialDel w e (fun e' => xcurve e' t)) ≤
          t * (∑ e : E, x' e t * partialDel w e (fun e' => xcurve e' t)) +
            ∑ e : E, if t * q e < 1 then (0 : ℝ) else 1 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hlt : t * q e < 1
        · simp only [xcurve, x', hlt, ↓reduceIte, min_eq_right hlt.le, add_zero]
          linarith
        · have hge : 1 ≤ t * q e := not_lt.mp hlt
          simp only [xcurve, x', hlt, ↓reduceIte, min_eq_left hge, mul_zero, zero_mul, zero_add,
            one_mul]
          exact hpart_le e
      dsimp [f, a] at heul ⊢
      linarith
    have hsimp2 : (1 / a) * ∑ e : E, h' e =
        -(t ^ (-a - 1) * ∑ e : E, if t * q e < 1 then (0 : ℝ) else 1) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have hrewrite : ∑ e : E, h' e =
          ((-a) * t ^ (-a - 1)) * ∑ e : E, if t * q e < 1 then (0 : ℝ) else 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hlt : t * q e < 1 <;> simp [h', hlt]
      rw [hrewrite]
      field_simp [ha_ne]
    rw [hsimp2, hrpow_split]
    have hfactor :
        (-a) * t ^ (-a - 1) * f t +
          t * t ^ (-a - 1) * ∑ e : E, x' e t * partialDel w e (fun e' => xcurve e' t) -
          -(t ^ (-a - 1) * ∑ e : E, if t * q e < 1 then (0 : ℝ) else 1) =
        t ^ (-a - 1) *
          ((-a) * f t +
            t * ∑ e : E, x' e t * partialDel w e (fun e' => xcurve e' t) +
            ∑ e : E, if t * q e < 1 then (0 : ℝ) else 1) := by
      ring
    rw [hfactor]
    exact mul_nonneg hpow_pos.le hinner
  -- 3. H is monotone nondecreasing on [1, ∞)
  have hmono : MonotoneOn H (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_hasDerivAt_nonneg_off_finset hcont_H hderiv_H
  -- 4. H(t) → 0 as t → ∞
  have htpow_zero : Tendsto (fun t : ℝ => t ^ (-a)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop ha_pos
  have hH_zero : Tendsto H atTop (nhds 0) := by
    let M : ℝ := ∑ S : Finset E, |w S|
    have hf_lim : Tendsto (fun t : ℝ => t ^ (-a) * f t) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using htpow_zero.mul_const M)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hpow0 : 0 ≤ t ^ (-a) := Real.rpow_nonneg ht_pos.le (-a)
      have hfb : |f t| ≤ M := abs_deletionExpect_le w (fun e => xcurve e t)
        (fun e => le_min zero_le_one (mul_nonneg ht_pos.le (hq0 e)))
        (fun e => min_le_left 1 _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow0]
      exact mul_le_mul_of_nonneg_left hfb hpow0
    have hsum_lim : Tendsto (fun t : ℝ => (1 / a) * ∑ e : E, (min (q e) t⁻¹) ^ a) atTop (nhds 0) := by
      have heach : ∀ e : E, Tendsto (fun t : ℝ => (min (q e) t⁻¹) ^ a) atTop (nhds 0) := by
        intro e
        refine squeeze_zero' ?_ ?_ htpow_zero
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
          exact Real.rpow_nonneg (le_min (hq0 e) (inv_nonneg.mpr ht_pos.le)) a
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
          have hle : min (q e) t⁻¹ ≤ t⁻¹ := min_le_right _ _
          have h0 : 0 ≤ min (q e) t⁻¹ := le_min (hq0 e) (inv_nonneg.mpr ht_pos.le)
          calc
            (min (q e) t⁻¹) ^ a ≤ (t⁻¹) ^ a := Real.rpow_le_rpow h0 hle ha_pos.le
            _ = t ^ (-a) := by rw [Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
      have hsum0 : Tendsto (fun t : ℝ => ∑ e : E, (min (q e) t⁻¹) ^ a) atTop (nhds 0) :=
        tendsto_sum_zero' Finset.univ _ fun e _ => heach e
      simpa using hsum0.const_mul (1 / a)
    simpa [H] using hf_lim.sub hsum_lim
  -- 5. Conclude H(1) ≤ 0
  have hH1_le : H 1 ≤ 0 := by
    refine ge_of_tendsto hH_zero ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact hmono (show (1 : ℝ) ∈ Set.Ici (1 : ℝ) from le_rfl) ht ht
  have hH1_eq : H 1 = deletionExpect w q - (1 / a) * ∑ e : E, (q e) ^ a := by
    have hxq : (fun e => xcurve e 1) = q := by
      funext e
      simp [xcurve, min_eq_right (hq1 e)]
    have hmin1 : ∀ e, min (q e) (1 : ℝ)⁻¹ = q e := fun e => by
      rw [inv_one, min_eq_left (hq1 e)]
    simp only [H, f, Real.one_rpow, one_mul, hxq, hmin1]
  rw [hH1_eq] at hH1_le
  have hinv_a : 1 / a = 2 / (k : ℝ) := by
    dsimp [a]
    field_simp
  rw [hinv_a] at hH1_le
  linarith

/-! ### Section 3: Concrete Finite Multigraph Minimum-Cut Instantiation of Lemma 1 -/

/-- A finite multigraph with vertex set `V` and edge set `E`. -/
structure FiniteMultigraph (V E : Type*) where
  src : E → V
  dst : E → V

/-- Spanning simple graph formed by the surviving edge subset `S ⊆ E` of `G`. -/
def survivingGraph {V E : Type*} (G : FiniteMultigraph V E) (S : Finset E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e ∈ S, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Number of connected components of the surviving subgraph `S`. -/
noncomputable def compCount {V E : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultigraph V E) (S : Finset E) : ℕ :=
  Nat.card (survivingGraph G S).ConnectedComponent

/-- Component excess `w(S) = κ(S) - 1` of the surviving subgraph `S`. -/
noncomputable def compExcess {V E : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteMultigraph V E) (S : Finset E) : ℝ :=
  (compCount G S : ℝ) - 1

/-- Minimum-cut condition: every nonempty proper vertex subset `A ⊂ V` has at least `k`
incident crossing edges in `G`. -/
def MinCutGe {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FiniteMultigraph V E) (k : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
    k ≤ (Finset.univ.filter fun e : E => (G.src e ∈ A) ≠ (G.dst e ∈ A)).card

/-- Helper: inserting edge `e` into `S` produces a monotonic subgraph
`survivingGraph G S ≤ survivingGraph G (insert e S)`. -/
lemma survivingGraph_le_insert {V E : Type*} [DecidableEq E]
    (G : FiniteMultigraph V E) (S : Finset E) (e : E) :
    survivingGraph G S ≤ survivingGraph G (insert e S) := by
  intro x y hab
  rcases hab with ⟨hne, e', he', h⟩
  exact ⟨hne, e', Finset.mem_insert_of_mem he', h⟩

/-- Helper: reachability in `survivingGraph G (insert e S)` relates `x` and `y` iff they are
either already reachable in `S`, or one reaches `src e` and the other reaches `dst e` in `S`. -/
lemma reachable_insert_iff {V E : Type*} [DecidableEq E]
    (G : FiniteMultigraph V E) (S : Finset E) (e : E) (x y : V) :
    (survivingGraph G (insert e S)).Reachable x y ↔
      (survivingGraph G S).Reachable x y ∨
      ((survivingGraph G S).Reachable x (G.src e) ∧ (survivingGraph G S).Reachable (G.dst e) y) ∨
      ((survivingGraph G S).Reachable x (G.dst e) ∧ (survivingGraph G S).Reachable (G.src e) y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      rcases hab with ⟨hne, e', he', hend⟩
      have he_cases : e' = e ∨ e' ∈ S := Finset.mem_insert.mp he'
      rcases he_cases with rfl | heS
      · rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst ha; subst hb
          rcases ih with hbc | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hbc⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
          · exact Or.inl h2
        · subst ha; subst hb
          rcases ih with hbc | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, hbc⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
      · have habS : (survivingGraph G S).Reachable a b :=
          SimpleGraph.Adj.reachable ⟨hne, e', heS, hend⟩
        rcases ih with hbc | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (habS.trans hbc)
        · exact Or.inr (Or.inl ⟨habS.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨habS.trans h1, h2⟩)
  · intro h
    have hmono : ∀ {u v : V}, (survivingGraph G S).Reachable u v →
        (survivingGraph G (insert e S)).Reachable u v :=
      fun hr => hr.mono (survivingGraph_le_insert G S e)
    have hedge : (survivingGraph G (insert e S)).Reachable (G.src e) (G.dst e) := by
      by_cases hsd : G.src e = G.dst e
      · rw [hsd]
      · exact SimpleGraph.Adj.reachable ⟨hsd, e, Finset.mem_insert_self e S, Or.inl ⟨rfl, rfl⟩⟩
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hmono h1
    · exact (hmono h1).trans (hedge.trans (hmono h2))
    · exact (hmono h1).trans (hedge.symm.trans (hmono h2))

/-- Exact drop in component count when inserting edge `e`: `0` if `src e` and `dst e` are already
in the same component of `S`, and `1` if they lie in distinct components. -/
theorem compCount_insert_eq {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : FiniteMultigraph V E) (S : Finset E) (e : E) :
    ((survivingGraph G S).Reachable (G.src e) (G.dst e) →
      compCount G S = compCount G (insert e S)) ∧
    (¬ (survivingGraph G S).Reachable (G.src e) (G.dst e) →
      compCount G S = compCount G (insert e S) + 1) := by
  classical
  let H := survivingGraph G S
  let H' := survivingGraph G (insert e S)
  let f : H.ConnectedComponent → H'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (survivingGraph_le_insert G S e))
  have hf_surj : Function.Surjective f := by
    intro c'
    obtain ⟨v, hv⟩ := c'.exists_rep
    exact ⟨H.connectedComponentMk v, by rw [← hv]; rfl⟩
  let cU : H.ConnectedComponent := H.connectedComponentMk (G.src e)
  let cV : H.ConnectedComponent := H.connectedComponentMk (G.dst e)
  have hf_eq_iff : ∀ a b : H.ConnectedComponent,
      f a = f b ↔ a = b ∨ (a = cU ∧ b = cV) ∨ (a = cV ∧ b = cU) := by
    intro a b
    obtain ⟨x, hx⟩ := a.exists_rep
    obtain ⟨y, hy⟩ := b.exists_rep
    rw [← hx, ← hy]
    change H'.connectedComponentMk x = H'.connectedComponentMk y ↔
      H.connectedComponentMk x = H.connectedComponentMk y ∨
      (H.connectedComponentMk x = H.connectedComponentMk (G.src e) ∧
       H.connectedComponentMk y = H.connectedComponentMk (G.dst e)) ∨
      (H.connectedComponentMk x = H.connectedComponentMk (G.dst e) ∧
       H.connectedComponentMk y = H.connectedComponentMk (G.src e))
    simp only [SimpleGraph.ConnectedComponent.eq]
    rw [reachable_insert_iff G S e x y]
    constructor
    · intro h
      rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · intro h
      rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
  constructor
  · intro hreach
    have hUV : cU = cV := SimpleGraph.ConnectedComponent.eq.mpr hreach
    have hf_inj : Function.Injective f := by
      intro a b hab
      rcases (hf_eq_iff a b).mp hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact hUV
      · exact hUV.symm
    exact Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  · intro hreach
    have hUV : cU ≠ cV := fun h => hreach (SimpleGraph.ConnectedComponent.eq.mp h)
    let g : {c : H.ConnectedComponent // c ≠ cV} → H'.ConnectedComponent := fun x => f x.1
    have hg_inj : Function.Injective g := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      apply Subtype.ext
      rcases (hf_eq_iff a b).mp hab with h1 | ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact h1
      · exact absurd rfl hb
      · exact absurd rfl ha
    have hg_surj : Function.Surjective g := by
      intro c'
      obtain ⟨a, rfl⟩ := hf_surj c'
      by_cases ha : a = cV
      · subst ha
        refine ⟨⟨cU, hUV⟩, ?_⟩
        exact (hf_eq_iff cU cV).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact ⟨⟨a, ha⟩, rfl⟩
    have hbij : Nat.card {c : H.ConnectedComponent // c ≠ cV} = Nat.card H'.ConnectedComponent :=
      Nat.card_congr (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)
    unfold compCount
    rw [← hbij]
    have hfin : Finite H.ConnectedComponent := Finite.of_surjective _ (fun c => c.exists_rep)
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcard_sub : Fintype.card {c : H.ConnectedComponent // c ≠ cV} =
        (Finset.univ.erase cV).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext c
      simp
    rw [hcard_sub, Finset.card_erase_of_mem (Finset.mem_univ cV), Finset.card_univ]
    have hpos : 0 < Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cV⟩
    change Fintype.card H.ConnectedComponent = Fintype.card H.ConnectedComponent - 1 + 1
    omega

/-- **Graph-Theoretic Independent Deletion Theorem (Lemma `independent-deletion`):**
On any finite connected multigraph `G` of minimum cut `k ≥ 2`, deleting each edge `e`
independently with probability `q e ∈ [0, 1]` yields expected component excess
`E[κ(S) - 1] ≤ (2 / k) * ∑_e q_e^(k / 2)`. -/
theorem graph_independent_deletion_bound {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
    (G : FiniteMultigraph V E) (k : ℕ) (hk : 2 ≤ k) (hcut : MinCutGe G k)
    (q : E → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) :
    deletionExpect (compExcess G) q ≤ (2 / (k : ℝ)) * ∑ e : E, (q e) ^ ((k : ℝ) / 2) := by
  classical
  have hstep_eq : ∀ S : Finset E, ∀ e : E,
      compExcess G S - compExcess G (insert e S) =
        if (survivingGraph G S).Reachable (G.src e) (G.dst e) then (0 : ℝ) else 1 := by
    intro S e
    unfold compExcess
    have hc := compCount_insert_eq G S e
    by_cases h : (survivingGraph G S).Reachable (G.src e) (G.dst e)
    · simp only [h, ite_true, hc.1 h, sub_self]
    · simp only [h, ite_false]
      have hc' : (compCount G S : ℝ) = (compCount G (insert e S) : ℝ) + 1 := by
        exact_mod_cast hc.2 h
      linarith
  have hstep : ∀ S : Finset E, ∀ e : E, e ∉ S → compExcess G S - compExcess G (insert e S) ≤ 1 := by
    intro S e _
    rw [hstep_eq]
    split_ifs <;> norm_num
  have heuler : ∀ x : E → ℝ, (∀ e, 0 ≤ x e) → (∀ e, x e ≤ 1) →
      ((k : ℝ) / 2) * deletionExpect (compExcess G) x ≤
        ∑ e : E, x e * partialDel (compExcess G) e x := by
    intro x hx0 hx1
    rw [sum_mul_partialDel_eq, deletionExpect, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hprob := delProb_nonneg hx0 hx1 S
    have hpoint : ((k : ℝ) / 2) * compExcess G S ≤
        ∑ e ∈ Sᶜ, (compExcess G S - compExcess G (insert e S)) := by
      simp_rw [hstep_eq]
      let H := survivingGraph G S
      have hfin : Finite H.ConnectedComponent := Finite.of_surjective _ (fun c => c.exists_rep)
      let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
      have hcomp_eq : compCount G S = Fintype.card H.ConnectedComponent := by
        unfold compCount
        exact Nat.card_eq_fintype_card
      by_cases hconn : Fintype.card H.ConnectedComponent ≤ 1
      · have hnonneg : 0 ≤ ∑ e ∈ Sᶜ, if H.Reachable (G.src e) (G.dst e) then (0 : ℝ) else 1 :=
          Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
        have hex0 : compExcess G S ≤ 0 := by
          unfold compExcess
          rw [hcomp_eq]
          have : (Fintype.card H.ConnectedComponent : ℝ) ≤ 1 := by exact_mod_cast hconn
          linarith
        have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
        nlinarith
      · have hge2 : 2 ≤ Fintype.card H.ConnectedComponent := by omega
        let compVerts (c : H.ConnectedComponent) : Finset V :=
          Finset.univ.filter fun v => H.connectedComponentMk v = c
        let cutEdges (c : H.ConnectedComponent) : Finset E :=
          Finset.univ.filter fun e => (G.src e ∈ compVerts c) ≠ (G.dst e ∈ compVerts c)
        have hcut_ge : ∀ c : H.ConnectedComponent, k ≤ (cutEdges c).card := by
          intro c
          obtain ⟨v₀, hv₀⟩ := c.exists_rep
          have hne : (compVerts c).Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
          have hex_other : ∃ c' : H.ConnectedComponent, c' ≠ c := by
            by_contra hall
            push Not at hall
            have hle1 : Fintype.card H.ConnectedComponent ≤ 1 := by
              rw [Fintype.card_le_one_iff]
              intro a b
              rw [hall a, hall b]
            omega
          obtain ⟨c', hc'⟩ := hex_other
          obtain ⟨v₁, hv₁⟩ := c'.exists_rep
          have hne_compl : (compVerts c)ᶜ.Nonempty := by
            refine ⟨v₁, Finset.mem_compl.mpr ?_⟩
            intro hmem
            have hmk : H.connectedComponentMk v₁ = c := (Finset.mem_filter.mp hmem).2
            exact hc' (hv₁.symm.trans hmk)
          exact hcut (compVerts c) hne hne_compl
        have hsum_ge : k * Fintype.card H.ConnectedComponent ≤
            ∑ c : H.ConnectedComponent, (cutEdges c).card := by
          calc
            k * Fintype.card H.ConnectedComponent
              = ∑ _c : H.ConnectedComponent, k := by simp [mul_comm]
            _ ≤ ∑ c : H.ConnectedComponent, (cutEdges c).card :=
                Finset.sum_le_sum fun c _ => hcut_ge c
        let crossS : Finset E :=
          Sᶜ.filter fun e => ¬ H.Reachable (G.src e) (G.dst e)
        have hdouble :
            ∑ c : H.ConnectedComponent, (cutEdges c).card = 2 * crossS.card := by
          have hrewrite :
              ∑ c : H.ConnectedComponent, (cutEdges c).card =
              ∑ e : E, (Finset.univ.filter fun c : H.ConnectedComponent => e ∈ cutEdges c).card := by
            calc
              ∑ c : H.ConnectedComponent, (cutEdges c).card
                = ∑ c : H.ConnectedComponent, ∑ e : E, if e ∈ cutEdges c then 1 else 0 := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                    Finset.sum_const, smul_eq_mul, mul_one]
              _ = ∑ e : E, ∑ c : H.ConnectedComponent, if e ∈ cutEdges c then 1 else 0 :=
                  Finset.sum_comm
              _ = ∑ e : E, (Finset.univ.filter fun c : H.ConnectedComponent => e ∈ cutEdges c).card := by
                  refine Finset.sum_congr rfl fun e _ => ?_
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hrewrite]
          have hterm_e : ∀ e : E,
              (Finset.univ.filter fun c : H.ConnectedComponent => e ∈ cutEdges c).card =
              if e ∈ crossS then 2 else 0 := by
            intro e
            let c1 := H.connectedComponentMk (G.src e)
            let c2 := H.connectedComponentMk (G.dst e)
            by_cases hsame : H.Reachable (G.src e) (G.dst e)
            · have heq : H.connectedComponentMk (G.src e) = H.connectedComponentMk (G.dst e) :=
                SimpleGraph.ConnectedComponent.eq.mpr hsame
              have hnotcross : e ∉ crossS := by simp [crossS, hsame]
              simp only [hnotcross, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro c _ hmem
              simp only [cutEdges, compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              exact hmem (by rw [heq])
            · have hne : c1 ≠ c2 := fun h => hsame (SimpleGraph.ConnectedComponent.eq.mp h)
              have he_notS : e ∉ S := by
                intro heS
                apply hsame
                by_cases hsd : G.src e = G.dst e
                · rw [hsd]
                · have hadj : H.Adj (G.src e) (G.dst e) :=
                    ⟨hsd, e, heS, Or.inl ⟨rfl, rfl⟩⟩
                  exact hadj.reachable
              have hincross : e ∈ crossS :=
                Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr he_notS, hsame⟩
              simp only [hincross, ↓reduceIte]
              have hpair : (Finset.univ.filter fun c : H.ConnectedComponent => e ∈ cutEdges c) =
                  ({c1, c2} : Finset H.ConnectedComponent) := by
                ext c
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, cutEdges, compVerts,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro h
                  by_cases h1 : c1 = c
                  · exact Or.inl h1.symm
                  · by_cases h2 : c2 = c
                    · exact Or.inr h2.symm
                    · exfalso; exact h (propext (iff_of_false h1 h2))
                · rintro (rfl | rfl)
                  · exact fun h => hne (h.mp rfl).symm
                  · exact fun h => hne (h.mpr rfl)
              rw [hpair, Finset.card_pair hne]
          simp_rw [hterm_e, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp [mul_comm]
        have hcross_sum :
            (crossS.card : ℝ) =
            ∑ e ∈ Sᶜ, if H.Reachable (G.src e) (G.dst e) then (0 : ℝ) else 1 := by
          unfold crossS
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
        have hineq_nat : k * Fintype.card H.ConnectedComponent ≤ 2 * crossS.card := by
          omega
        have hineq_real : (k : ℝ) * (Fintype.card H.ConnectedComponent : ℝ) ≤ 2 * (crossS.card : ℝ) := by
          exact_mod_cast hineq_nat
        unfold compExcess
        rw [hcomp_eq, ← hcross_sum]
        have hk_pos : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
    calc
      (k : ℝ) / 2 * (delProb x S * compExcess G S)
        = delProb x S * ((k : ℝ) / 2 * compExcess G S) := by ring
      _ ≤ delProb x S * ∑ e ∈ Sᶜ, (compExcess G S - compExcess G (insert e S)) :=
          mul_le_mul_of_nonneg_left hpoint hprob
  exact continuous_integration_deletion_ineq (compExcess G) k hk hstep heuler q hq0 hq1

/-! ### Section 4: Exact Quadratic Decoupling Inequality (`eq:bead-change`) -/

/-- Decoupling envelope `g(t) = max(t², t/2)`. -/
noncomputable def decouplingG (t : ℝ) : ℝ :=
  max (t ^ 2) (t / 2)

/-- **Exact Quadratic Decoupling Inequality:**
For all `x, y ∈ [0, 1]`, `(x + y - x y)² - x y ≤ g(x) + g(y)` where `g(t) = max(t², t/2)`. -/
theorem quadratic_decoupling_ineq (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (x + y - x * y) ^ 2 - x * y ≤ decouplingG x + decouplingG y := by
  by_cases hx : (1 / 2 : ℝ) ≤ x
  · have hgx : x ^ 2 ≤ decouplingG x := le_max_left _ _
    have hgy : y ^ 2 ≤ decouplingG y := le_max_left _ _
    have hid : (x + y - x * y) ^ 2 - x * y - (x ^ 2 + y ^ 2) =
        x * y * ((1 - 2 * x) - y * (2 - x)) := by ring
    have hfac : (1 - 2 * x) - y * (2 - x) ≤ 0 := by nlinarith
    have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
    have hprod : x * y * ((1 - 2 * x) - y * (2 - x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxy hfac
    linarith
  · by_cases hy : (1 / 2 : ℝ) ≤ y
    · have hgx : x ^ 2 ≤ decouplingG x := le_max_left _ _
      have hgy : y ^ 2 ≤ decouplingG y := le_max_left _ _
      have hid : (x + y - x * y) ^ 2 - x * y - (x ^ 2 + y ^ 2) =
          x * y * ((1 - 2 * y) - x * (2 - y)) := by ring
      have hfac : (1 - 2 * y) - x * (2 - y) ≤ 0 := by nlinarith
      have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
      have hprod : x * y * ((1 - 2 * y) - x * (2 - y)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hxy hfac
      linarith
    · have hx' : x ≤ 1 / 2 := le_of_not_ge hx
      have hy' : y ≤ 1 / 2 := le_of_not_ge hy
      have hgx : x / 2 ≤ decouplingG x := le_max_right _ _
      have hgy : y / 2 ≤ decouplingG y := le_max_right _ _
      have hid : (x + y - x * y) ^ 2 - x * y - (x / 2 + y / 2) =
          -(1 - y) ^ 2 * x * (1 / 2 - x) - (1 - 2 * x) * y * (1 / 2 - y) -
          (1 / 2) * x * y * (2 - y) := by ring
      have ht1 : 0 ≤ (1 - y) ^ 2 * x * (1 / 2 - x) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hx0) (by linarith)
      have ht2 : 0 ≤ (1 - 2 * x) * y * (1 / 2 - y) :=
        mul_nonneg (mul_nonneg (by linarith) hy0) (by linarith)
      have ht3 : 0 ≤ (1 / 2) * x * y * (2 - y) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0) hy0) (by linarith)
      linarith

/-- Summed bead-change decoupling over all edges `e` of a cubic skeleton:
`1/2 + (1/6) ∑_e ((x_e + y_e - x_e y_e)² - x_e y_e) ≤ 1/2 + (1/6) ∑_e (g(x_e) + g(y_e))`. -/
theorem bead_change_decoupling_sum {E : Type*} [Fintype E]
    (x y : E → ℝ) (hx0 : ∀ e, 0 ≤ x e) (hx1 : ∀ e, x e ≤ 1)
    (hy0 : ∀ e, 0 ≤ y e) (hy1 : ∀ e, y e ≤ 1) :
    (1 / 2 : ℝ) + (1 / 6) * ∑ e : E, ((x e + y e - x e * y e) ^ 2 - x e * y e) ≤
    (1 / 2 : ℝ) + (1 / 6) * ∑ e : E, (decouplingG (x e) + decouplingG (y e)) := by
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
    quadratic_decoupling_ineq (x e) (y e) (hx0 e) (hx1 e) (hy0 e) (hy1 e)
  linarith

/-- Hub-table arithmetic verification for Lemma `three-terminals`:
with `u₁ = 16/64`, `u₂ = 36/64`, `u₃ = 49/64`, `v = 25/64`, every case satisfies
`∑_i g(d_i) ≤ (5/32) * D` (equivalently `64 * ∑_i g(d_i) ≤ 10 * D`). -/
theorem three_terminals_table_bounds :
    decouplingG (1 / 2) = 16 / 64 ∧
    decouplingG (3 / 4) = 36 / 64 ∧
    decouplingG (7 / 8) = 49 / 64 ∧
    decouplingG (5 / 8) = 25 / 64 ∧
    (3 * 16 ≤ 10 * 5) ∧
    (2 * 16 + 36 ≤ 10 * 7) ∧
    (2 * 16 + 64 ≤ 10 * 10) ∧
    (2 * 25 + 36 ≤ 10 * 9) ∧
    (2 * 25 + 49 ≤ 10 * 10) ∧
    (25 + 2 * 36 ≤ 10 * 11) ∧
    (2 * 36 + 49 ≤ 10 * 13) ∧
    (2 * 36 + 64 ≤ 10 * 14) ∧
    (3 * 49 ≤ 10 * 15) ∧
    (2 * 49 + 64 ≤ 10 * 17) ∧
    (3 * 64 ≤ 10 * 20) := by
  unfold decouplingG
  norm_num

/-! ### Section 5: Exact Flat-Skeleton `10/7` Assembly Theorems -/

/-- **Tight Uniform Core Potential Constants (`b = 43/448`):**
At slope `b = 43/448`, `w_4 = 32 * b * 4 - 8 = 30/7`, the join increment is
`-10 + 2 * w_4 + q = q - 10/7`, and `B_b(J) ≤ -3` yields `D_U(P) ≤ (43/448) m - 21/64`. -/
theorem tight_uniform_potential_constants (m D_U B_J : ℚ)
    (hpot : 64 * D_U ≤ 64 * (43 / 448 : ℚ) * m + B_J - 18)
    (hBJ : B_J ≤ -3) :
    let b : ℚ := 43 / 448
    let w4 : ℚ := 32 * b * 4 - 8
    w4 = 30 / 7 ∧
    -10 + 2 * w4 = -10 / 7 ∧
    D_U ≤ (43 / 448 : ℚ) * m - 21 / 64 := by
  refine ⟨by norm_num, by norm_num, by linarith⟩

/-- **Exact Flat-Skeleton `10/7` Assembly Theorem (Quarter-Offset Version):**
If `Δ ≤ (5/192) m + 1/4` and `D_U ≤ (43/448) m - 21/64`, then the `4:3` mixture
`X = (4 U + 3 ν) / 7` satisfies
`(4/7) D_U + (3/7) (D_U + Δ) ≤ (3/28) m - 99/448 < (3/28) m`,
yielding expected label load `1/2 + 2 * (3/28) = 5/7` and tour ratio `10/7`. -/
theorem flat_skeleton_assembly_quarter (m D_U Δ : ℚ)
    (hΔ : Δ ≤ (5 / 192 : ℚ) * m + 1 / 4)
    (hDU : D_U ≤ (43 / 448 : ℚ) * m - 21 / 64) :
    (4 / 7 : ℚ) * D_U + (3 / 7 : ℚ) * (D_U + Δ) ≤ (3 / 28 : ℚ) * m - 99 / 448 ∧
    (4 / 7 : ℚ) * D_U + (3 / 7 : ℚ) * (D_U + Δ) < (3 / 28 : ℚ) * m ∧
    (1 / 2 : ℚ) + 2 * (3 / 28 : ℚ) = 5 / 7 ∧
    (2 : ℚ) * (5 / 7 : ℚ) = 10 / 7 := by
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

/-- **Exact Flat-Skeleton `10/7` Assembly Theorem (Half-Offset Version):**
Under the full bead-change bound `Δ ≤ (5/192) m + 1/2` and `D_U ≤ (43/448) m - 21/64`,
the `4:3` mixture still satisfies
`(4/7) D_U + (3/7) (D_U + Δ) ≤ (3/28) m - 51/448 < (3/28) m`,
giving expected label load `≤ 5/7` and tour ratio `≤ 10/7`. -/
theorem flat_skeleton_assembly_half (m D_U Δ : ℚ)
    (hΔ : Δ ≤ (5 / 192 : ℚ) * m + 1 / 2)
    (hDU : D_U ≤ (43 / 448 : ℚ) * m - 21 / 64) :
    (4 / 7 : ℚ) * D_U + (3 / 7 : ℚ) * (D_U + Δ) ≤ (3 / 28 : ℚ) * m - 51 / 448 ∧
    (4 / 7 : ℚ) * D_U + (3 / 7 : ℚ) * (D_U + Δ) < (3 / 28 : ℚ) * m ∧
    (1 / 2 : ℚ) + 2 * (3 / 28 : ℚ) = 5 / 7 ∧
    (2 : ℚ) * (5 / 7 : ℚ) = 10 / 7 := by
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

/-- **Two-Part Partition Check (`p = 2`):**
For a bipartition (`m ≥ 4`), empty-cut probabilities are at most `1/8` under `U` and `1/2`
under `ν`, so the `4:3` mixture has excess at most `2/7 ≤ (3/28) m`. -/
theorem flat_skeleton_two_parts (m D_U D_nu : ℚ)
    (hm : 4 ≤ m) (hU : D_U ≤ 1 / 8) (hnu : D_nu ≤ 1 / 2) :
    (4 / 7 : ℚ) * D_U + (3 / 7 : ℚ) * D_nu ≤ 2 / 7 ∧
    (4 / 7 : ℚ) * D_U + (3 / 7 : ℚ) * D_nu ≤ (3 / 28 : ℚ) * m := by
  constructor <;> linarith

/-- **Bundle-Merge Pullback Inequality:**
Under `X = (4 U + 3 ν)/7`, each necklace bundle is odd with probability `(4/7)(1/2) + (3/7)(2/3) = 4/7`,
so by complement symmetry it is empty with probability `(1 - 4/7)/2 = 3/14`. Merging two parts
joined by `a ≥ 2` crossing labels including a bundle changes excess by at most `3/14`, while
removing at least `2` crossing labels of budget `2 * (3/28) = 3/14`, pulling `D_X ≤ (3/28) m`
back from reduced partitions to all partitions. -/
theorem flat_skeleton_bundle_merge_pullback (m a D_P D_P' : ℚ)
    (ha : 2 ≤ a)
    (hstep : D_P ≤ D_P' + (1 - ((4 / 7 : ℚ) * (1 / 2) + (3 / 7) * (2 / 3))) / 2)
    (hred : D_P' ≤ (3 / 28 : ℚ) * (m - a)) :
    D_P ≤ (3 / 28 : ℚ) * m := by
  linarith

end HalfIntegralTSP.FlatSkeletonTenSevenths
