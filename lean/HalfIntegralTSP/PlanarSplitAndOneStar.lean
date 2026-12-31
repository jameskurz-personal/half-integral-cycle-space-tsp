module
public import HalfIntegralTSP.ApexBipartiteObstruction
public import Mathlib.Tactic

@[expose] public section

/-!
# One-Star `U`-Correction, Parallel-Edge Split Cuts, and Facial-Triangle Monochromatic-Cut Parity

This module formalizes three core structural ingredients of the cycle-space coupling framework
for odd quartic atoms and planar half-integral TSP supports:

1. **One-Star `U`-Correction Algebra (`one_star_U_prime_masses`,
   `one_star_X_exact_S_four_sevenths`, `one_star_ordinary_vertex_S_four_sevenths`,
   `one_star_component_excess_monotonicity`, `two_coloring_exceptional_masses`):**
   Given any complement-invariant star law with class masses `(1/3, b_1, b_2, b_3)` at an
   exceptional vertex `w` (`b_i ≥ 0`, `∑ b_i = 2/3`), the reweighted uniform law
   `U' = ∑_i (3 b_i / 2) U(· | L_i = 1)` mixes with `Y` via `X = (4 U' + 3 Y) / 7` to yield
   exact `S(4/7)` at `w` and at every ordinary vertex, without increasing expected component excess.
2. **Parallel-Edge Split Cut Preservation (`split_card_eq_add_one`, `split_four_regular`,
   `split_cut_same_side`, `split_cut_separated_formula`, `split_cut_separated_nontrivial_ge_six`,
   `split_cut_nontrivial_ge_six_of_ne_pair`, `split_four_edge_connected`):**
   Replacing any vertex `w` of a simple quartic atom `H` by two vertices `s, t` joined by
   two parallel edges preserves 4-regularity, flips parity of the vertex count (`n ↦ n + 1`),
   satisfies the exact separated-cut identity `splitCut T + 2 p = 4 + d_H(S) ≥ 6` on all
   nontrivial separated cuts, keeps all other nontrivial cuts besides `{s, t}` at size `≥ 6`
   (with `splitCut {s, t} = 4`), and preserves 4-edge-connectivity across all cuts.
3. **Euler Facial-Triangle Monochromatic-Cut Parity (`color_parity_equation`,
   `port_color_even_of_odd_order`, `two_available_colors_of_diff_ports`,
   `monochromatic_cut_separates_diff_ports`, `facial_triangle_no_separating_monochromatic_cut`,
   `facial_triangle_exists_good_available_color`):**
   In any odd-order 4-regular simple graph with a 4-edge-coloring off `w` giving distinct
   colors to two ports `w a, w b`, if edge `a b` survives in `R_k = (H - w) - M_k` for an
   available color `k`, then NO cut `S ⊆ V(H - w)` with `δ_R(S) ⊆ M_k` can separate the
   four neighbors of `w`.
-/

open Finset
open HalfIntegralTSP.ApexBipartite

namespace HalfIntegralTSP.PlanarSplitAndOneStar

/-! ### Part I: One-Star `U`-Correction Algebra -/

section OneStarAlgebra

/-- The eight even stars at a vertex of degree four:
    the empty star, the full star, and the two complementary pairs of each of the three pairings. -/
inductive EvenStar : Type
  | empty | full | p1a | p1b | p2a | p2b | p3a | p3b
  deriving DecidableEq, Repr

instance instFintypeEvenStar : Fintype EvenStar where
  elems := {.empty, .full, .p1a, .p1b, .p2a, .p2b, .p3a, .p3b}
  complete := by intro s; cases s <;> decide

/-- Complement involution on even stars. -/
def EvenStar.compl : EvenStar → EvenStar
  | .empty => .full
  | .full => .empty
  | .p1a => .p1b
  | .p1b => .p1a
  | .p2a => .p2b
  | .p2b => .p2a
  | .p3a => .p3b
  | .p3b => .p3a

/-- Class index (`0` = empty/full, `1, 2, 3` = the three pairings). -/
def EvenStar.starClass : EvenStar → Fin 4
  | .empty => 0
  | .full => 0
  | .p1a => 1
  | .p1b => 1
  | .p2a => 2
  | .p2b => 2
  | .p3a => 3
  | .p3b => 3

/-- Linear parity functional `L_i` for pairing `i ∈ {0, 1, 2}`:
    equals `true` (odd parity on each block of pairing `i`) iff the star is NOT in class 0
    and NOT in pairing `i`. -/
def L (i : Fin 3) (s : EvenStar) : Bool :=
  match i, s with
  | 0, .p2a | 0, .p2b | 0, .p3a | 0, .p3b => true
  | 1, .p1a | 1, .p1b | 1, .p3a | 1, .p3b => true
  | 2, .p1a | 2, .p1b | 2, .p2a | 2, .p2b => true
  | _, _ => false

/-- Uniform star law `U = S(1/2)` assigning `1/8` to each of the 8 even stars. -/
def UStar (_s : EvenStar) : ℚ := 1 / 8

/-- Conditional uniform star law `U(· | L_i = 1)` at the exceptional vertex `w`. -/
def UCond (i : Fin 3) (s : EvenStar) : ℚ :=
  if L i s then 1 / 4 else 0

/-- Ordinary pair-uniform star law `S(2/3)` assigning `0` to empty/full and `1/6` to each pair. -/
def YOrdinary : EvenStar → ℚ
  | .empty => 0
  | .full => 0
  | _ => 1 / 6

/-- Exceptional complement-invariant star law with class masses `(1/3, b 0, b 1, b 2)` at `w`. -/
def YExceptional (b : Fin 3 → ℚ) : EvenStar → ℚ
  | .empty => 1 / 6
  | .full => 1 / 6
  | .p1a => b 0 / 2
  | .p1b => b 0 / 2
  | .p2a => b 1 / 2
  | .p2b => b 1 / 2
  | .p3a => b 2 / 2
  | .p3b => b 2 / 2

/-- Target symmetric star law `S(4/7)`: `1/14` on empty/full and `1/7` on each of the six pairs. -/
def SFourSevenths : EvenStar → ℚ
  | .empty => 1 / 14
  | .full => 1 / 14
  | _ => 1 / 7

/-- One-star corrected uniform law `U' = ∑_i (3 b_i / 2) U(· | L_i = 1)` at the exceptional star. -/
def UPrime (b : Fin 3 → ℚ) (s : EvenStar) : ℚ :=
  ∑ i : Fin 3, (3 * b i / 2) * UCond i s

/-- Mixed law `X = (4 U' + 3 Y) / 7` at the exceptional star. -/
def XMixed (b : Fin 3 → ℚ) (s : EvenStar) : ℚ :=
  (4 * UPrime b s + 3 * YExceptional b s) / 7

lemma sum_evenStar (f : EvenStar → ℚ) :
    ∑ s : EvenStar, f s =
      f .empty + f .full + f .p1a + f .p1b + f .p2a + f .p2b + f .p3a + f .p3b := by
  change (({EvenStar.empty, .full, .p1a, .p1b, .p2a, .p2b, .p3a, .p3b} : Finset EvenStar).sum f) = _
  simp [add_assoc]

theorem UCond_is_conditional_uniform (i : Fin 3) :
    (∑ s : EvenStar, UCond i s = 1) ∧
    (∑ s ∈ Finset.univ.filter (fun s => L i s = true), UStar s = 1 / 2) ∧
    (∀ s : EvenStar, UCond i s = (if L i s then UStar s else 0) / (1 / 2)) := by
  fin_cases i <;>
    refine ⟨?_, ?_, fun s => by cases s <;> norm_num [UCond, UStar, L]⟩
  · rw [sum_evenStar]; norm_num [UCond, L]
  · rw [sum_filter, sum_evenStar]; norm_num [UStar, L]
  · rw [sum_evenStar]; norm_num [UCond, L]
  · rw [sum_filter, sum_evenStar]; norm_num [UStar, L]
  · rw [sum_evenStar]; norm_num [UCond, L]
  · rw [sum_filter, sum_evenStar]; norm_num [UStar, L]

/-- Exact star masses of the corrected uniform law `U' = ∑_i (3 b_i / 2) U(· | L_i = 1)` at `w`. -/
theorem one_star_U_prime_masses (b : Fin 3 → ℚ)
    (hb_nonneg : ∀ i, 0 ≤ b i) (hb_sum : ∑ i : Fin 3, b i = 2 / 3) :
    (∀ i : Fin 3, 0 ≤ 3 * b i / 2) ∧
    (∑ i : Fin 3, 3 * b i / 2 = 1) ∧
    UPrime b .empty = 0 ∧
    UPrime b .full = 0 ∧
    UPrime b .p1a = 1 / 4 - 3 * b 0 / 8 ∧
    UPrime b .p1b = 1 / 4 - 3 * b 0 / 8 ∧
    UPrime b .p2a = 1 / 4 - 3 * b 1 / 8 ∧
    UPrime b .p2b = 1 / 4 - 3 * b 1 / 8 ∧
    UPrime b .p3a = 1 / 4 - 3 * b 2 / 8 ∧
    UPrime b .p3b = 1 / 4 - 3 * b 2 / 8 ∧
    (∀ s : EvenStar, 0 ≤ UPrime b s) ∧
    (∑ s : EvenStar, UPrime b s = 1) := by
  have hsum3 : b 0 + b 1 + b 2 = 2 / 3 := by
    simpa [Fin.sum_univ_three] using hb_sum
  have hb0 : 0 ≤ b 0 := hb_nonneg 0
  have hb1 : 0 ≤ b 1 := hb_nonneg 1
  have hb2 : 0 ≤ b 2 := hb_nonneg 2
  have hu_e : UPrime b .empty = 0 := by simp [UPrime, UCond, L]
  have hu_f : UPrime b .full = 0 := by simp [UPrime, UCond, L]
  have hu_1a : UPrime b .p1a = 1 / 4 - 3 * b 0 / 8 := by
    simp [UPrime, UCond, L, Fin.sum_univ_three]; linarith
  have hu_1b : UPrime b .p1b = 1 / 4 - 3 * b 0 / 8 := by
    simp [UPrime, UCond, L, Fin.sum_univ_three]; linarith
  have hu_2a : UPrime b .p2a = 1 / 4 - 3 * b 1 / 8 := by
    simp [UPrime, UCond, L, Fin.sum_univ_three]; linarith
  have hu_2b : UPrime b .p2b = 1 / 4 - 3 * b 1 / 8 := by
    simp [UPrime, UCond, L, Fin.sum_univ_three]; linarith
  have hu_3a : UPrime b .p3a = 1 / 4 - 3 * b 2 / 8 := by
    simp [UPrime, UCond, L, Fin.sum_univ_three]; linarith
  have hu_3b : UPrime b .p3b = 1 / 4 - 3 * b 2 / 8 := by
    simp [UPrime, UCond, L, Fin.sum_univ_three]; linarith
  refine ⟨fun i => by linarith [hb_nonneg i], ?_, hu_e, hu_f,
          hu_1a, hu_1b, hu_2a, hu_2b, hu_3a, hu_3b, ?_, ?_⟩
  · simp [Fin.sum_univ_three]; linarith
  · intro s
    cases s <;> simp only [hu_e, hu_f, hu_1a, hu_1b, hu_2a, hu_2b, hu_3a, hu_3b] <;> linarith
  · rw [sum_evenStar, hu_e, hu_f, hu_1a, hu_1b, hu_2a, hu_2b, hu_3a, hu_3b]
    linarith

/-- **One-Star `S(4/7)` Exact Calibration Theorem:**
    For EVERY nonnegative triple `(b 0, b 1, b 2)` summing to `2/3`, the mixture
    `X = (4 U' + 3 Y) / 7` has EXACT `S(4/7)` star probabilities at the exceptional vertex `w`. -/
theorem one_star_X_exact_S_four_sevenths (b : Fin 3 → ℚ)
    (hb_nonneg : ∀ i, 0 ≤ b i) (hb_sum : ∑ i : Fin 3, b i = 2 / 3) (s : EvenStar) :
    XMixed b s = SFourSevenths s := by
  have hU := one_star_U_prime_masses b hb_nonneg hb_sum
  rcases hU with ⟨_, _, hu_e, hu_f, hu_1a, hu_1b, hu_2a, hu_2b, hu_3a, hu_3b, _, _⟩
  unfold XMixed YExceptional SFourSevenths
  cases s
  · rw [hu_e]; norm_num
  · rw [hu_f]; norm_num
  · rw [hu_1a]; ring
  · rw [hu_1b]; ring
  · rw [hu_2a]; ring
  · rw [hu_2b]; ring
  · rw [hu_3a]; ring
  · rw [hu_3b]; ring

/-- At every ordinary vertex `v ≠ w`, where `U_v(· | L_i = 1) = UStar` and `Y_v = YOrdinary`,
    `U'_v = UStar` and `X_v = (4 U'_v + 3 Y_v) / 7` also equals exact `S(4/7)`. -/
theorem one_star_ordinary_vertex_S_four_sevenths (b : Fin 3 → ℚ)
    (hb_sum : ∑ i : Fin 3, b i = 2 / 3) (s : EvenStar) :
    (∑ i : Fin 3, (3 * b i / 2) * UStar s) = UStar s ∧
    (4 * (∑ i : Fin 3, (3 * b i / 2) * UStar s) + 3 * YOrdinary s) / 7 = SFourSevenths s := by
  have hsum3 : b 0 + b 1 + b 2 = 2 / 3 := by
    simpa [Fin.sum_univ_three] using hb_sum
  have hU' : (∑ i : Fin 3, (3 * b i / 2) * UStar s) = UStar s := by
    rw [← sum_mul]
    have hw : (∑ i : Fin 3, 3 * b i / 2) = 1 := by simp [Fin.sum_univ_three]; linarith
    rw [hw, one_mul]
  refine ⟨hU', ?_⟩
  rw [hU']
  cases s <;> norm_num [UStar, YOrdinary, SFourSevenths]

/-- **Component-Excess Monotonicity (`D_{U'} ≤ D_U`):**
    If every non-`w` component event has conditional probability `Pr_U(L_i = 1 | E) ∈ {0, 1/2}`
    (so `2 * p_joint i ≤ p_E`), then its `U'`-probability does not exceed its `U`-probability. -/
theorem one_star_component_excess_monotonicity (b : Fin 3 → ℚ)
    (hb_nonneg : ∀ i, 0 ≤ b i) (hb_sum : ∑ i : Fin 3, b i = 2 / 3)
    (pE : ℚ) (pJoint : Fin 3 → ℚ) (hcond : ∀ i : Fin 3, 2 * pJoint i ≤ pE) :
    (∑ i : Fin 3, (3 * b i / 2) * (2 * pJoint i)) ≤ pE := by
  have hw_nonneg : ∀ i : Fin 3, 0 ≤ 3 * b i / 2 := fun i => by linarith [hb_nonneg i]
  have hw_sum : ∑ i : Fin 3, (3 * b i / 2) = 1 := by
    have hsum3 : b 0 + b 1 + b 2 = 2 / 3 := by simpa [Fin.sum_univ_three] using hb_sum
    simp [Fin.sum_univ_three]; linarith
  calc
    ∑ i : Fin 3, (3 * b i / 2) * (2 * pJoint i)
        ≤ ∑ i : Fin 3, (3 * b i / 2) * pE :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcond i) (hw_nonneg i)
    _ = (∑ i : Fin 3, 3 * b i / 2) * pE := (sum_mul _ _ _).symm
    _ = pE := by rw [hw_sum, one_mul]

/-- Averaging two 4-edge-colorings off `w` with distinct realized pairings `i ≠ j` produces
    an exceptional star law with class masses `1/3` on class 0, `1/3` on `i`, `1/3` on `j`,
    and `0` on the third pairing — satisfying `0 ≤ b_k ≤ 1/3` and `∑ b_k = 2/3`. -/
theorem two_coloring_exceptional_masses (i j : Fin 3) (hij : i ≠ j) :
    let b : Fin 3 → ℚ := fun k => if k = i ∨ k = j then 1 / 3 else 0
    (∀ k : Fin 3, 0 ≤ b k ∧ b k ≤ 1 / 3) ∧ (∑ k : Fin 3, b k = 2 / 3) := by
  dsimp only
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact ⟨fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact ⟨fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact absurd rfl hij
  · exact ⟨fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact ⟨fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact ⟨fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · exact absurd rfl hij

end OneStarAlgebra

/-! ### Part II: Planar Parallel-Edge Split Cut Preservation Lemma -/

section ParallelEdgeSplit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex set of the parallel-edge split at `w`:
    `Sum.inl u` for `u ∈ V \ {w}`, `Sum.inr false` for `s`, and `Sum.inr true` for `t`. -/
abbrev SplitVert (V : Type*) (w : V) : Type _ := {v : V // v ≠ w} ⊕ Bool

/-- Specification of a split of the four neighbors of `w` in `H` into two disjoint pairs
    `{a, b}` (attached to `s`) and `{c, d}` (attached to `t`). -/
structure VertexSplitSpec (H : SimpleGraph V) [DecidableRel H.Adj] (w : V) where
  atom : IsQuarticAtom H
  a : V
  b : V
  c : V
  d : V
  hab : a ≠ b
  hac : a ≠ c
  had : a ≠ d
  hbc : b ≠ c
  hbd : b ≠ d
  hcd : c ≠ d
  hNbrs : ∀ u : V, H.Adj w u ↔ u = a ∨ u = b ∨ u = c ∨ u = d

namespace VertexSplitSpec

variable {H : SimpleGraph V} [DecidableRel H.Adj] {w : V}

lemma ports_ne_w (spec : VertexSplitSpec H w) :
    spec.a ≠ w ∧ spec.b ≠ w ∧ spec.c ≠ w ∧ spec.d ≠ w := by
  have ha : H.Adj w spec.a := (spec.hNbrs spec.a).mpr (Or.inl rfl)
  have hb : H.Adj w spec.b := (spec.hNbrs spec.b).mpr (Or.inr (Or.inl rfl))
  have hc : H.Adj w spec.c := (spec.hNbrs spec.c).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hd : H.Adj w spec.d := (spec.hNbrs spec.d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  exact ⟨ha.ne.symm, hb.ne.symm, hc.ne.symm, hd.ne.symm⟩

/-- Edge multiplicity in the parallel-edge split multigraph `H_split`:
    `s` and `t` are joined by 2 parallel edges; `s` attaches to `{a, b}` and `t` to `{c, d}`;
    all edges of `H - w` are preserved. -/
def splitMult (spec : VertexSplitSpec H w) : SplitVert V w → SplitVert V w → ℕ
  | .inl u, .inl v => if H.Adj u.1 v.1 then 1 else 0
  | .inl u, .inr false => if u.1 = spec.a ∨ u.1 = spec.b then 1 else 0
  | .inr false, .inl u => if u.1 = spec.a ∨ u.1 = spec.b then 1 else 0
  | .inl u, .inr true => if u.1 = spec.c ∨ u.1 = spec.d then 1 else 0
  | .inr true, .inl u => if u.1 = spec.c ∨ u.1 = spec.d then 1 else 0
  | .inr false, .inr true => 2
  | .inr true, .inr false => 2
  | .inr _, .inr _ => 0

lemma splitMult_symm (spec : VertexSplitSpec H w) (x y : SplitVert V w) :
    spec.splitMult x y = spec.splitMult y x := by
  cases x with
  | inl u =>
    cases y with
    | inl v => simp only [splitMult, H.adj_comm]
    | inr b => cases b <;> rfl
  | inr b =>
    cases y with
    | inl v => cases b <;> rfl
    | inr b' => cases b <;> cases b' <;> rfl

lemma splitMult_self (spec : VertexSplitSpec H w) (x : SplitVert V w) :
    spec.splitMult x x = 0 := by
  cases x with
  | inl u => simp [splitMult]
  | inr b => cases b <;> rfl

/-- Degree of a vertex in `H_split`. -/
def splitDeg (spec : VertexSplitSpec H w) (x : SplitVert V w) : ℕ :=
  ∑ y : SplitVert V w, spec.splitMult x y

/-- Cut size `|δ_{H_split}(T)|` counting parallel edge multiplicities. -/
def splitCut (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w)) : ℕ :=
  ∑ x ∈ T, ∑ y ∈ Tᶜ, spec.splitMult x y

lemma splitCut_compl (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w)) :
    spec.splitCut Tᶜ = spec.splitCut T := by
  unfold splitCut
  rw [compl_compl, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => spec.splitMult_symm y x

/-- Replacing `w` by `s, t` increases the vertex count by 1 (so odd order becomes even order). -/
theorem split_card_eq_add_one (_spec : VertexSplitSpec H w) :
    Fintype.card (SplitVert V w) = Fintype.card V + 1 ∧
    (Odd (Fintype.card V) → Even (Fintype.card (SplitVert V w))) := by
  have h1 : Fintype.card {v : V // v ≠ w} = Fintype.card V - 1 := Fintype.card_subtype_compl (· = w)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  have htot : Fintype.card (SplitVert V w) = Fintype.card V + 1 := by
    rw [Fintype.card_sum, h1, Fintype.card_bool]
    omega
  refine ⟨htot, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩

lemma port_indicator_split (spec : VertexSplitSpec H w) (x : V) :
    (if H.Adj x w then 1 else 0) =
      (if x = spec.a ∨ x = spec.b then 1 else 0) +
      (if x = spec.c ∨ x = spec.d then 1 else 0) := by
  have hadj : H.Adj x w ↔ x = spec.a ∨ x = spec.b ∨ x = spec.c ∨ x = spec.d := by
    rw [H.adj_comm, spec.hNbrs x]
  by_cases h1 : x = spec.a ∨ x = spec.b
  · have h2 : ¬ (x = spec.c ∨ x = spec.d) := by
      rcases h1 with ha | hb
      · rw [ha]; push Not; exact ⟨spec.hac, spec.had⟩
      · rw [hb]; push Not; exact ⟨spec.hbc, spec.hbd⟩
    have hw : H.Adj x w := hadj.mpr (by tauto)
    simp [hw, h1, h2]
  · by_cases h2 : x = spec.c ∨ x = spec.d
    · have hw : H.Adj x w := hadj.mpr (by tauto)
      simp [hw, h1, h2]
    · have hnw : ¬ H.Adj x w := fun hx => by
        have := hadj.mp hx
        tauto
      simp [hnw, h1, h2]

/-- Every vertex of `H_split` has exact degree 4. -/
theorem split_four_regular (spec : VertexSplitSpec H w) (x : SplitVert V w) :
    spec.splitDeg x = 4 := by
  unfold splitDeg
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have hne := spec.ports_ne_w
  cases x with
  | inl u =>
    have hport : spec.splitMult (.inl u) (.inr true) + spec.splitMult (.inl u) (.inr false) =
        if H.Adj u.1 w then 1 else 0 := by
      have := spec.port_indicator_split u.1
      simp only [splitMult]
      omega
    rw [hport]
    have hsumV :
        (∑ v : {v : V // v ≠ w}, if H.Adj u.1 v.1 then 1 else 0) + (if H.Adj u.1 w then 1 else 0) =
          ∑ v : V, if H.Adj u.1 v then 1 else 0 := by
      have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset V))
        (f := fun v => if H.Adj u.1 v then 1 else 0) (mem_univ w)
      rw [add_comm] at hsplit
      rw [← hsplit]
      congr 1
      refine Finset.sum_bij (fun (v : {v : V // v ≠ w}) _ => v.1)
        (fun v _ => mem_erase.mpr ⟨v.2, mem_univ v.1⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (mem_erase.mp hv).1⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hdeg4 : (∑ v : V, if H.Adj u.1 v then 1 else 0) = 4 := by
      have hd : H.degree u.1 = (Finset.univ.filter (fun v => H.Adj u.1 v)).card := by
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
        congr 1; ext v; simp
      rw [← card_filter, ← hd]
      exact spec.atom.1 u.1
    simpa [splitMult] using hsumV.trans hdeg4
  | inr b =>
    cases b
    · have hab_sum : (∑ v : {v : V // v ≠ w}, if v.1 = spec.a ∨ v.1 = spec.b then 1 else 0) = 2 := by
        rw [← card_filter]
        have hf : Finset.univ.filter (fun v : {v : V // v ≠ w} => v.1 = spec.a ∨ v.1 = spec.b) =
            {⟨spec.a, hne.1⟩, ⟨spec.b, hne.2.1⟩} := by
          ext v
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Subtype.ext_iff]
        rw [hf, card_pair]
        intro hEq
        exact spec.hab (congrArg Subtype.val hEq)
      simp only [splitMult]
      omega
    · have hcd_sum : (∑ v : {v : V // v ≠ w}, if v.1 = spec.c ∨ v.1 = spec.d then 1 else 0) = 2 := by
        rw [← card_filter]
        have hf : Finset.univ.filter (fun v : {v : V // v ≠ w} => v.1 = spec.c ∨ v.1 = spec.d) =
            {⟨spec.c, hne.2.2.1⟩, ⟨spec.d, hne.2.2.2⟩} := by
          ext v
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Subtype.ext_iff]
        rw [hf, card_pair]
        intro hEq
        exact spec.hcd (congrArg Subtype.val hEq)
      simp only [splitMult]
      omega

/-- Extract the subset `S ⊆ V \ {w}` corresponding to `T : Finset (SplitVert V w)`. -/
def baseShore (T : Finset (SplitVert V w)) : Finset V :=
  Finset.univ.filter (fun u => ∃ h : u ≠ w, Sum.inl ⟨u, h⟩ ∈ T)

lemma w_notMem_baseShore (T : Finset (SplitVert V w)) : w ∉ baseShore T := by
  simp [baseShore]

lemma mem_baseShore_iff (T : Finset (SplitVert V w)) (u : {v : V // v ≠ w}) :
    u.1 ∈ baseShore T ↔ Sum.inl u ∈ T := by
  simp only [baseShore, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨u.2, h⟩

lemma baseShore_card (T : Finset (SplitVert V w)) :
    (baseShore T).card =
      T.card - (if Sum.inr false ∈ T then 1 else 0) - (if Sum.inr true ∈ T then 1 else 0) := by
  have hbij : (baseShore T).card = (T.filter (fun x => x.isLeft = true)).card := by
    refine Finset.card_bij (fun u hu => Sum.inl ⟨u, by
        simp only [baseShore, mem_filter, mem_univ, true_and] at hu
        exact hu.1⟩) ?_ ?_ ?_
    · intro u hu
      simp only [baseShore, mem_filter, mem_univ, true_and] at hu
      rcases hu with ⟨hne, hmem⟩
      exact mem_filter.mpr ⟨hmem, rfl⟩
    · intro u₁ _ u₂ _ hEq
      exact congrArg Subtype.val (Sum.inl.inj hEq)
    · intro x hx
      simp only [mem_filter] at hx
      cases x with
      | inl u =>
        exact ⟨u.1, (mem_baseShore_iff T u).mpr hx.1, rfl⟩
      | inr b => simp at hx
  rw [hbij]
  have hpart := card_filter_add_card_filter_not (s := T)
    (p := fun x : SplitVert V w => x.isLeft = true)
  have hright : (T.filter (fun x : SplitVert V w => ¬ (x.isLeft = true))).card =
      (if Sum.inr false ∈ T then 1 else 0) + (if Sum.inr true ∈ T then 1 else 0) := by
    have hfilt : T.filter (fun x : SplitVert V w => ¬ (x.isLeft = true)) =
        ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)).filter (· ∈ T) := by
      ext x; cases x with
      | inl _ => simp
      | inr b => cases b <;> simp
    rw [hfilt]
    by_cases hs : Sum.inr false ∈ T <;> by_cases ht : Sum.inr true ∈ T
    · have : ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)).filter (· ∈ T) =
          {Sum.inr false, Sum.inr true} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl) <;> exact ⟨by simp, by assumption⟩
      rw [this, card_pair (by simp)]; simp [hs, ht]
    · have : ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)).filter (· ∈ T) =
          {Sum.inr false} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact absurd hx ht
        · rintro rfl; exact ⟨Or.inl rfl, hs⟩
      rw [this, card_singleton]; simp [hs, ht]
    · have : ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)).filter (· ∈ T) =
          {Sum.inr true} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exact absurd hx hs
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, ht⟩
      rw [this, card_singleton]; simp [hs, ht]
    · have : ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)).filter (· ∈ T) = ∅ := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hx⟩ <;> contradiction
      rw [this, card_empty]; simp [hs, ht]
  omega

/-- Helper: `cutCard H S` equals the double sum of adjacency indicators across `(S, Sᶜ)`. -/
lemma cutCard_eq_double_sum (S : Finset V) :
    cutCard H S = ∑ u ∈ S, ∑ v ∈ Sᶜ, if H.Adj u v then 1 else 0 := by
  have h1 := two_mul_internalEdges_eq_sum H S
  have h2 := sum_degree_subset H S
  have hdeg : ∀ u ∈ S,
      H.degree u = (S.filter (fun v => H.Adj u v)).card + (Sᶜ.filter (fun v => H.Adj u v)).card := by
    intro u _
    have hsplit : (Finset.univ.filter (fun v => H.Adj u v)) =
        (S.filter (fun v => H.Adj u v)) ∪ (Sᶜ.filter (fun v => H.Adj u v)) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl]; tauto
    have hdisj : Disjoint (S.filter (fun v => H.Adj u v)) (Sᶜ.filter (fun v => H.Adj u v)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    have hcard_univ : H.degree u = (Finset.univ.filter (fun v => H.Adj u v)).card := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1; ext v; simp
    rw [hcard_univ, hsplit, card_union_of_disjoint hdisj]
  have hsum : ∑ u ∈ S, H.degree u =
      (∑ u ∈ S, (S.filter (fun v => H.Adj u v)).card) +
      (∑ u ∈ S, (Sᶜ.filter (fun v => H.Adj u v)).card) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl hdeg
  have hcut : cutCard H S = ∑ u ∈ S, (Sᶜ.filter (fun v => H.Adj u v)).card := by omega
  rw [hcut]
  exact sum_congr rfl fun u _ => by rw [card_filter]

/-- Decompose `cutCard H S` (for `w ∉ S`) into `R`-cut edges plus ports of `s` and `t` inside `S`. -/
lemma cutCard_decomp_notMem_w (spec : VertexSplitSpec H w) {S : Finset V} (hw : w ∉ S) :
    cutCard H S =
      (∑ u ∈ S, ∑ v ∈ Sᶜ.erase w, if H.Adj u v then 1 else 0) +
      (S.filter (fun u => u = spec.a ∨ u = spec.b)).card +
      (S.filter (fun u => u = spec.c ∨ u = spec.d)).card := by
  rw [cutCard_eq_double_sum]
  have hwC : w ∈ Sᶜ := mem_compl.mpr hw
  have hsplit_inner : ∀ u ∈ S,
      (∑ v ∈ Sᶜ, if H.Adj u v then 1 else 0) =
        (∑ v ∈ Sᶜ.erase w, if H.Adj u v then 1 else 0) + (if H.Adj u w then 1 else 0) := by
    intro u _
    have := Finset.add_sum_erase (s := Sᶜ) (f := fun v => if H.Adj u v then 1 else 0) hwC
    omega
  rw [sum_congr rfl hsplit_inner, sum_add_distrib]
  rw [sum_congr rfl (fun u _ => spec.port_indicator_split u),
      sum_add_distrib, ← card_filter, ← card_filter, add_assoc]

/-- Helper: double sum over `H - w` edges crossing `(T, Tᶜ)` equals the `R`-cut sum of `baseShore T`. -/
lemma split_base_cross_sum (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w)) :
    (∑ u : {v : V // v ≠ w}, ∑ v : {v : V // v ≠ w},
        if Sum.inl u ∈ T ∧ Sum.inl v ∈ Tᶜ then spec.splitMult (.inl u) (.inl v) else 0) =
      ∑ u ∈ baseShore T, ∑ v ∈ (baseShore T)ᶜ.erase w, if H.Adj u v then 1 else 0 := by
  let S := baseShore T
  have h1 : ∀ u : {v : V // v ≠ w},
      (∑ v : {v : V // v ≠ w},
          if Sum.inl u ∈ T ∧ Sum.inl v ∈ Tᶜ then spec.splitMult (.inl u) (.inl v) else 0) =
        if u.1 ∈ S then ∑ v ∈ Sᶜ.erase w, if H.Adj u.1 v then 1 else 0 else 0 := by
    intro u
    by_cases hu : Sum.inl u ∈ T
    · have huS : u.1 ∈ S := (mem_baseShore_iff T u).mpr hu
      simp only [hu, huS, true_and, ↓reduceIte]
      have hinner :
          (∑ v : {v : V // v ≠ w}, if Sum.inl v ∈ Tᶜ then spec.splitMult (.inl u) (.inl v) else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : {v : V // v ≠ w} => Sum.inl v ∈ Tᶜ),
            if H.Adj u.1 v.1 then 1 else 0 := by
        rw [sum_filter]
        exact sum_congr rfl fun v _ => by simp [splitMult]
      rw [hinner]
      refine Finset.sum_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and, mem_compl] at hv
        exact mem_erase.mpr ⟨v.2, mem_compl.mpr (fun hvS => hv ((mem_baseShore_iff T v).mp hvS))⟩
      · intro v hv
        rw [mem_erase, mem_compl] at hv
        refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, mem_compl]
        exact fun hmem => hv.2 ((mem_baseShore_iff T ⟨v, hv.1⟩).mpr hmem)
    · have huS : u.1 ∉ S := fun hmem => hu ((mem_baseShore_iff T u).mp hmem)
      simp [hu, huS]
  rw [sum_congr rfl (fun u _ => h1 u), sum_ite, sum_const_zero, add_zero]
  refine Finset.sum_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro u hu; exact (mem_filter.mp hu).2
  · intro u hu
    have huw : u ≠ w := fun hEq => w_notMem_baseShore T (hEq ▸ hu)
    exact ⟨⟨u, huw⟩, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩

/-- Helper: count of `s`-ports and `t`-ports in `baseShore T` and in `(baseShore T)ᶜ`. -/
lemma port_sums_split (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w)) :
    (∑ u : {v : V // v ≠ w}, if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr false) else 0) =
      ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card ∧
    (∑ u : {v : V // v ≠ w}, if Sum.inl u ∈ Tᶜ then spec.splitMult (.inr false) (.inl u) else 0) =
      2 - ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card ∧
    (∑ u : {v : V // v ≠ w}, if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr true) else 0) =
      ((baseShore T).filter (fun u => u = spec.c ∨ u = spec.d)).card ∧
    (∑ u : {v : V // v ≠ w}, if Sum.inl u ∈ Tᶜ then spec.splitMult (.inr true) (.inl u) else 0) =
      2 - ((baseShore T).filter (fun u => u = spec.c ∨ u = spec.d)).card := by
  have hne := spec.ports_ne_w
  have h1 : (∑ u : {v : V // v ≠ w},
      if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr false) else 0) =
      ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card := by
    have hf : (∑ u : {v : V // v ≠ w},
        if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr false) else 0) =
        (Finset.univ.filter (fun u : {v : V // v ≠ w} =>
          Sum.inl u ∈ T ∧ (u.1 = spec.a ∨ u.1 = spec.b))).card := by
      rw [card_filter]
      refine sum_congr rfl fun u _ => ?_
      simp only [splitMult]
      by_cases hT : Sum.inl u ∈ T <;> by_cases hp : u.1 = spec.a ∨ u.1 = spec.b <;> simp [hT, hp]
    rw [hf]
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact mem_filter.mpr ⟨(mem_baseShore_iff T u).mpr hu.1, hu.2⟩
    · intro u hu
      simp only [mem_filter] at hu
      have huw : u ≠ w := fun hEq => w_notMem_baseShore T (hEq ▸ hu.1)
      exact ⟨⟨u, huw⟩, mem_filter.mpr ⟨mem_univ _, (mem_baseShore_iff T ⟨u, huw⟩).mp hu.1, hu.2⟩, rfl⟩
  have h3 : (∑ u : {v : V // v ≠ w},
      if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr true) else 0) =
      ((baseShore T).filter (fun u => u = spec.c ∨ u = spec.d)).card := by
    have hf : (∑ u : {v : V // v ≠ w},
        if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr true) else 0) =
        (Finset.univ.filter (fun u : {v : V // v ≠ w} =>
          Sum.inl u ∈ T ∧ (u.1 = spec.c ∨ u.1 = spec.d))).card := by
      rw [card_filter]
      refine sum_congr rfl fun u _ => ?_
      simp only [splitMult]
      by_cases hT : Sum.inl u ∈ T <;> by_cases hp : u.1 = spec.c ∨ u.1 = spec.d <;> simp [hT, hp]
    rw [hf]
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact mem_filter.mpr ⟨(mem_baseShore_iff T u).mpr hu.1, hu.2⟩
    · intro u hu
      simp only [mem_filter] at hu
      have huw : u ≠ w := fun hEq => w_notMem_baseShore T (hEq ▸ hu.1)
      exact ⟨⟨u, huw⟩, mem_filter.mpr ⟨mem_univ _, (mem_baseShore_iff T ⟨u, huw⟩).mp hu.1, hu.2⟩, rfl⟩
  have htot_s :
      (∑ u : {v : V // v ≠ w}, if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr false) else 0) +
      (∑ u : {v : V // v ≠ w}, if Sum.inl u ∈ Tᶜ then spec.splitMult (.inr false) (.inl u) else 0) = 2 := by
    rw [← sum_add_distrib]
    have hpt : ∀ u : {v : V // v ≠ w},
        (if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr false) else 0) +
        (if Sum.inl u ∈ Tᶜ then spec.splitMult (.inr false) (.inl u) else 0) =
          if u.1 = spec.a ∨ u.1 = spec.b then 1 else 0 := by
      intro u
      by_cases hu : Sum.inl u ∈ T <;> simp [hu, splitMult]
    rw [sum_congr rfl (fun u _ => hpt u), ← card_filter]
    have hf : Finset.univ.filter (fun v : {v : V // v ≠ w} => v.1 = spec.a ∨ v.1 = spec.b) =
        {⟨spec.a, hne.1⟩, ⟨spec.b, hne.2.1⟩} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Subtype.ext_iff]
    rw [hf, card_pair (fun hEq => spec.hab (congrArg Subtype.val hEq))]
  have htot_t :
      (∑ u : {v : V // v ≠ w}, if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr true) else 0) +
      (∑ u : {v : V // v ≠ w}, if Sum.inl u ∈ Tᶜ then spec.splitMult (.inr true) (.inl u) else 0) = 2 := by
    rw [← sum_add_distrib]
    have hpt : ∀ u : {v : V // v ≠ w},
        (if Sum.inl u ∈ T then spec.splitMult (.inl u) (.inr true) else 0) +
        (if Sum.inl u ∈ Tᶜ then spec.splitMult (.inr true) (.inl u) else 0) =
          if u.1 = spec.c ∨ u.1 = spec.d then 1 else 0 := by
      intro u
      by_cases hu : Sum.inl u ∈ T <;> simp [hu, splitMult]
    rw [sum_congr rfl (fun u _ => hpt u), ← card_filter]
    have hf : Finset.univ.filter (fun v : {v : V // v ≠ w} => v.1 = spec.c ∨ v.1 = spec.d) =
        {⟨spec.c, hne.2.2.1⟩, ⟨spec.d, hne.2.2.2⟩} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Subtype.ext_iff]
    rw [hf, card_pair (fun hEq => spec.hcd (congrArg Subtype.val hEq))]
  exact ⟨h1, by omega, h3, by omega⟩

/-- Expand `splitCut` explicitly by splitting `T` and `Tᶜ` into `V \ {w}` and `{s, t}`. -/
lemma splitCut_expand (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w)) :
    spec.splitCut T =
      (∑ u ∈ baseShore T, ∑ v ∈ (baseShore T)ᶜ.erase w, if H.Adj u v then 1 else 0) +
      (if Sum.inr false ∈ Tᶜ then
        ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card else 0) +
      (if Sum.inr true ∈ Tᶜ then
        ((baseShore T).filter (fun u => u = spec.c ∨ u = spec.d)).card else 0) +
      (if Sum.inr false ∈ T then
        2 - ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card else 0) +
      (if Sum.inr true ∈ T then
        2 - ((baseShore T).filter (fun u => u = spec.c ∨ u = spec.d)).card else 0) +
      (if (Sum.inr false ∈ T ∧ Sum.inr true ∈ Tᶜ) ∨ (Sum.inr true ∈ T ∧ Sum.inr false ∈ Tᶜ)
        then 2 else 0) := by
  have hraw : spec.splitCut T =
      ∑ x : SplitVert V w, ∑ y : SplitVert V w,
        if x ∈ T ∧ y ∈ Tᶜ then spec.splitMult x y else 0 := by
    unfold splitCut
    have houter : ∀ f : SplitVert V w → ℕ,
        ∑ x ∈ T, f x = ∑ x : SplitVert V w, if x ∈ T then f x else 0 := fun f => by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [houter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ T
    · simp only [hx, true_and, ↓reduceIte]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    · simp [hx]
  rw [hraw, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, sum_add_distrib]
  have hbase := spec.split_base_cross_sum T
  have hports := spec.port_sums_split T
  have h1 : (∑ u : {v : V // v ≠ w},
      if Sum.inl u ∈ T ∧ Sum.inr false ∈ Tᶜ then spec.splitMult (.inl u) (.inr false) else 0) =
      if Sum.inr false ∈ Tᶜ then
        ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card else 0 := by
    by_cases h : Sum.inr false ∈ Tᶜ
    · simp only [h, and_true, ↓reduceIte]; exact hports.1
    · simp [h]
  have h2 : (∑ u : {v : V // v ≠ w},
      if Sum.inl u ∈ T ∧ Sum.inr true ∈ Tᶜ then spec.splitMult (.inl u) (.inr true) else 0) =
      if Sum.inr true ∈ Tᶜ then
        ((baseShore T).filter (fun u => u = spec.c ∨ u = spec.d)).card else 0 := by
    by_cases h : Sum.inr true ∈ Tᶜ
    · simp only [h, and_true, ↓reduceIte]; exact hports.2.2.1
    · simp [h]
  have h3 : (∑ v : {v : V // v ≠ w},
      if Sum.inr false ∈ T ∧ Sum.inl v ∈ Tᶜ then spec.splitMult (.inr false) (.inl v) else 0) =
      if Sum.inr false ∈ T then
        2 - ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card else 0 := by
    by_cases h : Sum.inr false ∈ T
    · simp only [h, true_and, ↓reduceIte]; exact hports.2.1
    · simp [h]
  have h4 : (∑ v : {v : V // v ≠ w},
      if Sum.inr true ∈ T ∧ Sum.inl v ∈ Tᶜ then spec.splitMult (.inr true) (.inl v) else 0) =
      if Sum.inr true ∈ T then
        2 - ((baseShore T).filter (fun u => u = spec.c ∨ u = spec.d)).card else 0 := by
    by_cases h : Sum.inr true ∈ T
    · simp only [h, true_and, ↓reduceIte]; exact hports.2.2.2
    · simp [h]
  have h5 :
      (if Sum.inr true ∈ T ∧ Sum.inr true ∈ Tᶜ then spec.splitMult (.inr true) (.inr true) else 0) +
      (if Sum.inr true ∈ T ∧ Sum.inr false ∈ Tᶜ then spec.splitMult (.inr true) (.inr false) else 0) +
      ((if Sum.inr false ∈ T ∧ Sum.inr true ∈ Tᶜ then spec.splitMult (.inr false) (.inr true) else 0) +
      (if Sum.inr false ∈ T ∧ Sum.inr false ∈ Tᶜ then spec.splitMult (.inr false) (.inr false) else 0)) =
      if (Sum.inr false ∈ T ∧ Sum.inr true ∈ Tᶜ) ∨ (Sum.inr true ∈ T ∧ Sum.inr false ∈ Tᶜ)
        then 2 else 0 := by
    by_cases hs : Sum.inr false ∈ T <;> by_cases ht : Sum.inr true ∈ T <;>
      simp [hs, ht, splitMult]
  rw [hbase, h1, h2, h3, h4]
  linarith

/-- When `s` and `t` lie on the same side (`s ∉ T ∧ t ∉ T`), `splitCut T = cutCard H (baseShore T)`. -/
theorem split_cut_same_side (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w))
    (hs : Sum.inr false ∉ T) (ht : Sum.inr true ∉ T) :
    spec.splitCut T = cutCard H (baseShore T) := by
  have h1 := spec.splitCut_expand T
  have h2 := spec.cutCard_decomp_notMem_w (w_notMem_baseShore T)
  have hsC : Sum.inr false ∈ Tᶜ := mem_compl.mpr hs
  have htC : Sum.inr true ∈ Tᶜ := mem_compl.mpr ht
  simp only [hs, ht, hsC, htC, ↓reduceIte, false_and, or_self, add_zero] at h1
  omega

/-- **Exact Separated-Cut Identity:**
    When `s ∈ T` and `t ∉ T`, letting `S = baseShore T` (`w ∉ S`) and
    `p = |S ∩ {a, b}| ∈ {0, 1, 2}`, we have the exact identity
    `splitCut T + 2 * p = 4 + d_H(S)`. -/
theorem split_cut_separated_formula (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w))
    (hs : Sum.inr false ∈ T) (ht : Sum.inr true ∉ T) :
    let S := baseShore T
    let p := (S.filter (fun u => u = spec.a ∨ u = spec.b)).card
    p ≤ 2 ∧ spec.splitCut T + 2 * p = 4 + cutCard H S := by
  dsimp only
  have h1 := spec.splitCut_expand T
  have h2 := spec.cutCard_decomp_notMem_w (w_notMem_baseShore T)
  have hsC : Sum.inr false ∉ Tᶜ := by simp [hs]
  have htC : Sum.inr true ∈ Tᶜ := mem_compl.mpr ht
  have hp_le : ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card ≤ 2 := by
    calc
      ((baseShore T).filter (fun u => u = spec.a ∨ u = spec.b)).card
          ≤ ({spec.a, spec.b} : Finset V).card := by
            refine card_le_card fun u hu => ?_
            simp only [mem_filter] at hu
            simp [hu.2]
      _ = 2 := card_pair spec.hab
  simp only [hs, ht, hsC, htC, ↓reduceIte, and_self, true_or, add_zero] at h1
  omega

lemma singleton_cutCard_eq_four (spec : VertexSplitSpec H w) (u : V) :
    cutCard H {u} = 4 := by
  have hsum := sum_degree_subset H {u}
  have hint0 : internalEdges H {u} = 0 := by
    unfold internalEdges
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he hall
    rcases e with ⟨x, y⟩
    have hxy : x ≠ y := (SimpleGraph.mem_edgeFinset.mp he).ne
    have hx : x = u := mem_singleton.mp (hall x (by simp))
    have hy : y = u := mem_singleton.mp (hall y (by simp))
    exact hxy (hx.trans hy.symm)
  simp only [sum_singleton, spec.atom.1 u, hint0, mul_zero, zero_add] at hsum
  exact hsum.symm

/-- **Exact Cut Lower Bound on Nontrivial Separated Cuts:**
    Whenever `T` separates `s` and `t` and divides `H - w` nontrivially
    (`2 ≤ |T| ≤ (n + 1) - 2`), we have `6 ≤ splitCut T`. -/
theorem split_cut_separated_nontrivial_ge_six (spec : VertexSplitSpec H w)
    (T : Finset (SplitVert V w))
    (hsep : (Sum.inr false ∈ T ∧ Sum.inr true ∉ T) ∨ (Sum.inr false ∉ T ∧ Sum.inr true ∈ T))
    (hlo : 2 ≤ T.card) (hhi : T.card ≤ Fintype.card (SplitVert V w) - 2) :
    6 ≤ spec.splitCut T := by
  have hcardV := (spec.split_card_eq_add_one).1
  have hn5 : 5 ≤ Fintype.card V := spec.atom.2.1
  have hcomp_card : T.card + Tᶜ.card = Fintype.card V + 1 := by
    have := card_add_card_compl T
    omega
  have hcase : ∀ U : Finset (SplitVert V w),
      Sum.inr false ∈ U → Sum.inr true ∉ U → 2 ≤ U.card → U.card ≤ Fintype.card V - 1 →
      6 ≤ spec.splitCut U := by
    intro U hs ht hUlo hUhi
    have hsepU := spec.split_cut_separated_formula U hs ht
    have hS_card : (baseShore U).card = U.card - 1 := by
      have := baseShore_card U
      simp [hs, ht] at this
      exact this
    by_cases h1 : (baseShore U).card = 1
    · obtain ⟨u, hu⟩ := card_eq_one.mp h1
      have hd4 : cutCard H (baseShore U) = 4 := by rw [hu]; exact spec.singleton_cutCard_eq_four u
      have hp1 : ((baseShore U).filter (fun u => u = spec.a ∨ u = spec.b)).card ≤ 1 := by
        calc
          ((baseShore U).filter (fun u => u = spec.a ∨ u = spec.b)).card
              ≤ (baseShore U).card := card_filter_le _ _
          _ = 1 := h1
      omega
    · have hSlo : 2 ≤ (baseShore U).card := by omega
      have hShi : (baseShore U).card ≤ Fintype.card V - 2 := by omega
      have hd6 : 6 ≤ cutCard H (baseShore U) := spec.atom.2.2 (baseShore U) hSlo hShi
      omega
  rcases hsep with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact hcase T hs ht hlo (by omega)
  · rw [← spec.splitCut_compl]
    exact hcase Tᶜ (mem_compl.mpr hs) (by simp [ht]) (by omega) (by omega)

/-- **Nontrivial Cuts Avoiding `{s, t}` Have Size at Least 6:**
    Every nontrivial cut `T` (`2 ≤ |T| ≤ (n + 1) - 2`) except the split-vertex pair
    `T = {s, t}` (or `Tᶜ = {s, t}`, which lifts to `{w}` of cut size 4) has size at least 6. -/
theorem split_cut_nontrivial_ge_six_of_ne_pair (spec : VertexSplitSpec H w)
    (T : Finset (SplitVert V w))
    (hlo : 2 ≤ T.card) (hhi : T.card ≤ Fintype.card (SplitVert V w) - 2)
    (hne1 : T ≠ {Sum.inr false, Sum.inr true})
    (hne2 : Tᶜ ≠ {Sum.inr false, Sum.inr true}) :
    6 ≤ spec.splitCut T := by
  have hcardV := (spec.split_card_eq_add_one).1
  have hn5 : 5 ≤ Fintype.card V := spec.atom.2.1
  have hcomp_card : T.card + Tᶜ.card = Fintype.card V + 1 := by
    have := card_add_card_compl T
    omega
  by_cases hs : Sum.inr false ∈ T <;> by_cases ht : Sum.inr true ∈ T
  · -- Both `s, t ∈ T`, and `T ≠ {s, t}`, so `|T| ≥ 3`, hence `2 ≤ |Tᶜ| ≤ n - 2`.
    have hTge3 : 3 ≤ T.card := by
      have hsub : ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)) ⊆ T := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hs
        · rw [mem_singleton.mp hx']; exact ht
      have hss : ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)) ⊂ T :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne1.symm⟩
      have hlt := card_lt_card hss
      rw [card_pair (by simp)] at hlt
      omega
    rw [← spec.splitCut_compl]
    have hsC : Sum.inr false ∉ Tᶜ := by simp [hs]
    have htC : Sum.inr true ∉ Tᶜ := by simp [ht]
    rw [spec.split_cut_same_side Tᶜ hsC htC]
    have hS_card : (baseShore Tᶜ).card = Tᶜ.card := by
      have := baseShore_card Tᶜ; simp [hsC, htC] at this; exact this
    exact spec.atom.2.2 (baseShore Tᶜ) (by omega) (by omega)
  · exact spec.split_cut_separated_nontrivial_ge_six T (Or.inl ⟨hs, ht⟩) hlo hhi
  · exact spec.split_cut_separated_nontrivial_ge_six T (Or.inr ⟨hs, ht⟩) hlo hhi
  · -- Both `s, t ∉ T`, so `s, t ∈ Tᶜ` and `Tᶜ ≠ {s, t}`, hence `|Tᶜ| ≥ 3` and `2 ≤ |T| ≤ n - 2`.
    have hTCge3 : 3 ≤ Tᶜ.card := by
      have hsC : Sum.inr false ∈ Tᶜ := mem_compl.mpr hs
      have htC : Sum.inr true ∈ Tᶜ := mem_compl.mpr ht
      have hsub : ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)) ⊆ Tᶜ := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hsC
        · rw [mem_singleton.mp hx']; exact htC
      have hss : ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w)) ⊂ Tᶜ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne2.symm⟩
      have hlt := card_lt_card hss
      rw [card_pair (by simp)] at hlt
      omega
    rw [spec.split_cut_same_side T hs ht]
    have hS_card : (baseShore T).card = T.card := by
      have := baseShore_card T; simp [hs, ht] at this; exact this
    exact spec.atom.2.2 (baseShore T) (by omega) (by omega)

/-- **4-Edge-Connectivity of the Parallel-Edge Split:**
    Every nonempty proper cut of `H_split` has size at least 4 (`4` on singletons and `{s, t}`,
    and `≥ 6` on all other cuts). -/
theorem split_four_edge_connected (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w))
    (h1 : T.Nonempty) (h2 : Tᶜ.Nonempty) :
    4 ≤ spec.splitCut T := by
  have hcomp : T.card + Tᶜ.card = Fintype.card (SplitVert V w) := card_add_card_compl T
  have hTpos : 1 ≤ T.card := card_pos.mpr h1
  have hTCpos : 1 ≤ Tᶜ.card := card_pos.mpr h2
  have hsingleton : ∀ x : SplitVert V w, spec.splitCut {x} = 4 := by
    intro x
    unfold splitCut
    rw [sum_singleton]
    have hadd := Finset.add_sum_erase (s := (Finset.univ : Finset (SplitVert V w)))
      (f := fun y => spec.splitMult x y) (mem_univ x)
    have hcompl : ({x} : Finset (SplitVert V w))ᶜ = Finset.univ.erase x := by
      ext y; simp [eq_comm]
    rw [hcompl]
    have hself := spec.splitMult_self x
    have hdeg := spec.split_four_regular x
    unfold splitDeg at hdeg
    omega
  have hpair_cut : spec.splitCut {Sum.inr false, Sum.inr true} = 4 := by
    rw [← spec.splitCut_compl]
    have hsC : Sum.inr false ∉ ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w))ᶜ := by simp
    have htC : Sum.inr true ∉ ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w))ᶜ := by simp
    rw [spec.split_cut_same_side _ hsC htC]
    have hbase : baseShore ({Sum.inr false, Sum.inr true} : Finset (SplitVert V w))ᶜ = ({w} : Finset V)ᶜ := by
      ext u
      simp only [baseShore, mem_filter, mem_univ, true_and, mem_compl, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, _⟩; exact hne
      · intro hne; exact ⟨hne, by simp⟩
    rw [hbase, cutCard_compl]
    exact spec.singleton_cutCard_eq_four w
  by_cases hT1 : T.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hT1
    rw [hsingleton x]
  · by_cases hTC1 : Tᶜ.card = 1
    · obtain ⟨x, hx⟩ := card_eq_one.mp hTC1
      rw [← spec.splitCut_compl, hx, hsingleton x]
    · by_cases hp1 : T = {Sum.inr false, Sum.inr true}
      · rw [hp1, hpair_cut]
      · by_cases hp2 : Tᶜ = {Sum.inr false, Sum.inr true}
        · rw [← spec.splitCut_compl, hp2, hpair_cut]
        · exact le_trans (by norm_num : 4 ≤ 6)
            (spec.split_cut_nontrivial_ge_six_of_ne_pair T (by omega) (by omega) hp1 hp2)

end VertexSplitSpec

end ParallelEdgeSplit

/-! ### Part III: Euler Facial-Triangle Monochromatic-Cut Parity Lemma -/

section FacialTriangleParity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex set of `R = H - w`. -/
abbrev RemVert (V : Type*) (w : V) : Type _ := {v : V // v ≠ w}

/-- A 4-edge-coloring of a 4-regular simple graph `H` that is proper at every vertex `v ≠ w`. -/
structure ColoringOff (H : SimpleGraph V) [DecidableRel H.Adj] (w : V) where
  fourReg : IsFourRegular H
  col : Sym2 V → Fin 4
  proper : ∀ u : V, u ≠ w → ∀ v₁ v₂ : V,
    H.Adj u v₁ → H.Adj u v₂ → v₁ ≠ v₂ → col s(u, v₁) ≠ col s(u, v₂)

namespace ColoringOff

variable {H : SimpleGraph V} [DecidableRel H.Adj] {w : V}

/-- At every vertex `u ≠ w`, each of the 4 colors occurs on a unique edge incident to `u`. -/
lemma unique_color_at_rem (c : ColoringOff H w) (u : RemVert V w) (i : Fin 4) :
    (Finset.univ.filter (fun v : V => H.Adj u.1 v ∧ c.col s(u.1, v) = i)).card = 1 := by
  let N := Finset.univ.filter (fun v : V => H.Adj u.1 v)
  have hN_card : N.card = 4 := by
    have hd : H.degree u.1 = N.card := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1; ext v; simp [N]
    rw [← hd]
    exact c.fourReg u.1
  have hinj : Set.InjOn (fun v : V => c.col s(u.1, v)) (N : Set V) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    by_contra hne
    exact c.proper u.1 u.2 v₁ v₂ (mem_filter.mp hv₁).2 (mem_filter.mp hv₂).2 hne hEq
  have himg_card : (N.image (fun v : V => c.col s(u.1, v))).card = 4 := by
    rw [card_image_of_injOn hinj, hN_card]
  have himg_univ : N.image (fun v : V => c.col s(u.1, v)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using himg_card)
  have hi_mem : i ∈ N.image (fun v : V => c.col s(u.1, v)) := by
    rw [himg_univ]; exact mem_univ i
  obtain ⟨v₀, hv₀N, hv₀col⟩ := mem_image.mp hi_mem
  have hfilt_eq : Finset.univ.filter (fun v : V => H.Adj u.1 v ∧ c.col s(u.1, v) = i) = {v₀} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hadj, hcol⟩
      exact hinj (mem_filter.mpr ⟨mem_univ v, hadj⟩) hv₀N (hcol.trans hv₀col.symm)
    · rintro rfl
      exact ⟨(mem_filter.mp hv₀N).2, hv₀col⟩
  rw [hfilt_eq, card_singleton]

/-- Subgraph `R_i` of `H` consisting of edges of color `i` inside `R = H - w`. -/
def colorGraphR (c : ColoringOff H w) (i : Fin 4) : SimpleGraph (RemVert V w) where
  Adj u v := H.Adj u.1 v.1 ∧ c.col s(u.1, v.1) = i
  symm := ⟨fun u v ⟨hadj, hcol⟩ => ⟨hadj.symm, by simpa [Sym2.eq_swap] using hcol⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ => H.loopless.irrefl u.1 hadj⟩

instance instDecidableColorGraphR (c : ColoringOff H w) (i : Fin 4) :
    DecidableRel (c.colorGraphR i).Adj := fun u v =>
  inferInstanceAs (Decidable (H.Adj u.1 v.1 ∧ c.col s(u.1, v.1) = i))

/-- Number of internal edges of `R[S]` with color `i`. -/
def colorInternal (c : ColoringOff H w) (i : Fin 4) (S : Finset (RemVert V w)) : ℕ :=
  internalEdges (c.colorGraphR i) S

/-- Number of cut edges in `δ_R(S)` with color `i`. -/
def colorCut (c : ColoringOff H w) (i : Fin 4) (S : Finset (RemVert V w)) : ℕ :=
  cutCard (c.colorGraphR i) S

/-- Number of ports `w u` (`u ∈ S`) receiving color `i`. -/
def colorPort (c : ColoringOff H w) (i : Fin 4) (S : Finset (RemVert V w)) : ℕ :=
  (S.filter (fun u => H.Adj w u.1 ∧ c.col s(w, u.1) = i)).card

/-- Total number of ports `w u` (`u ∈ S`). -/
def portCount (S : Finset (RemVert V w)) : ℕ :=
  (S.filter (fun u => H.Adj w u.1)).card

/-- Color `k` is available if it occurs on none of the 4 ports at `w`. -/
def isAvailable (c : ColoringOff H w) (k : Fin 4) : Prop :=
  ∀ u : V, H.Adj w u → c.col s(w, u) ≠ k

/-- **Fundamental Color-Parity Equation:**
    For every subset `S ⊆ V(H - w)` and every color `i : Fin 4`,
    `|S| = 2 * |E_i(R[S])| + |δ_R(S) ∩ E_i(R)| + p_i(S)`. -/
theorem color_parity_equation (c : ColoringOff H w) (i : Fin 4) (S : Finset (RemVert V w)) :
    S.card = 2 * c.colorInternal i S + c.colorCut i S + c.colorPort i S := by
  have hsum := sum_degree_subset (c.colorGraphR i) S
  have hdeg_pt : ∀ u ∈ S,
      (c.colorGraphR i).degree u + (if H.Adj w u.1 ∧ c.col s(w, u.1) = i then 1 else 0) = 1 := by
    intro u _
    have h1 := c.unique_color_at_rem u i
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset V))
      (f := fun v => if H.Adj u.1 v ∧ c.col s(u.1, v) = i then 1 else 0) (mem_univ w)
    have htot : (∑ v : V, if H.Adj u.1 v ∧ c.col s(u.1, v) = i then 1 else 0) = 1 := by
      rw [← card_filter]; exact h1
    have hrem : (∑ v ∈ Finset.univ.erase w, if H.Adj u.1 v ∧ c.col s(u.1, v) = i then 1 else 0) =
        (c.colorGraphR i).degree u := by
      have hd : (c.colorGraphR i).degree u =
          (Finset.univ.filter (fun v : RemVert V w => H.Adj u.1 v.1 ∧ c.col s(u.1, v.1) = i)).card := by
        rw [SimpleGraph.degree]
        congr 1; ext v
        rw [SimpleGraph.mem_neighborFinset]
        simp [colorGraphR]
      rw [hd, card_filter]
      symm
      refine Finset.sum_bij (fun v _ => v.1)
        (fun v _ => mem_erase.mpr ⟨v.2, mem_univ v.1⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (mem_erase.mp hv).1⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hswap : (H.Adj u.1 w ∧ c.col s(u.1, w) = i) ↔ (H.Adj w u.1 ∧ c.col s(w, u.1) = i) := by
      rw [H.adj_comm, Sym2.eq_swap]
    rw [hrem] at hsplit
    have hport_eq : (if H.Adj u.1 w ∧ c.col s(u.1, w) = i then 1 else 0) =
        (if H.Adj w u.1 ∧ c.col s(w, u.1) = i then 1 else 0) := by
      by_cases h : H.Adj w u.1 ∧ c.col s(w, u.1) = i
      · simp [h, hswap.mpr h]
      · have h' : ¬ (H.Adj u.1 w ∧ c.col s(u.1, w) = i) := fun hx => h (hswap.mp hx)
        simp [h, h']
    omega
  have hS : S.card = ∑ u ∈ S,
      ((c.colorGraphR i).degree u + if H.Adj w u.1 ∧ c.col s(w, u.1) = i then 1 else 0) := by
    rw [sum_congr rfl hdeg_pt, sum_const, smul_eq_mul, mul_one]
  rw [sum_add_distrib, ← card_filter] at hS
  unfold colorInternal colorCut colorPort
  omega

omit [DecidableEq V] in
/-- Sum of port counts over all 4 colors equals `portCount S`. -/
lemma sum_colorPort_eq_portCount (c : ColoringOff H w) (S : Finset (RemVert V w)) :
    (∑ i : Fin 4, c.colorPort i S) = portCount (H := H) S := by
  unfold colorPort portCount
  calc
    ∑ i : Fin 4, (S.filter (fun u => H.Adj w u.1 ∧ c.col s(w, u.1) = i)).card
        = ∑ i : Fin 4, ∑ u ∈ S, if H.Adj w u.1 ∧ c.col s(w, u.1) = i then 1 else 0 :=
          sum_congr rfl fun i _ => by rw [card_filter]
    _ = ∑ u ∈ S, ∑ i : Fin 4, if H.Adj w u.1 ∧ c.col s(w, u.1) = i then 1 else 0 := sum_comm
    _ = ∑ u ∈ S, if H.Adj w u.1 then 1 else 0 := by
          refine sum_congr rfl fun u _ => ?_
          by_cases hadj : H.Adj w u.1
          · simp [hadj]
          · simp [hadj]
    _ = (S.filter (fun u => H.Adj w u.1)).card := (card_filter _ _).symm

/-- Total number of ports in `R = H - w` is 4. -/
lemma portCount_univ (c : ColoringOff H w) :
    portCount (H := H) (Finset.univ : Finset (RemVert V w)) = 4 := by
  unfold portCount
  have h1 : (Finset.univ.filter (fun u : RemVert V w => H.Adj w u.1)).card = H.degree w := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu; simpa using hu
    · intro v hv
      have hadj : H.Adj w v := by simpa using hv
      exact ⟨⟨v, hadj.ne.symm⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
  rw [h1]
  exact c.fourReg w

/-- On an odd-order 4-regular graph, every color occurs an even number of times among the 4 ports. -/
theorem port_color_even_of_odd_order (c : ColoringOff H w)
    (hodd : Odd (Fintype.card V)) (i : Fin 4) :
    Even (c.colorPort i Finset.univ) := by
  have heq := c.color_parity_equation i Finset.univ
  have hcut0 : c.colorCut i Finset.univ = 0 := by
    unfold colorCut cutCard
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e _ ⟨_, u, _, hu⟩
    exact hu (mem_univ u)
  have hcard_even : Even (Finset.univ : Finset (RemVert V w)).card := by
    have hcard : (Finset.univ : Finset (RemVert V w)).card = Fintype.card V - 1 := by
      rw [card_univ]; exact Fintype.card_subtype_compl (· = w)
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  rw [hcut0, add_zero] at heq
  rcases hcard_even with ⟨m, hm⟩
  exact ⟨m - c.colorInternal i Finset.univ, by omega⟩

/-- If `|V|` is odd and two ports `w a, w b` have different colors `c₁ ≠ c₂`, then:
    - `c₁` and `c₂` each occur exactly twice among the 4 ports,
    - the other two colors are both available (`isAvailable`), and
    - there exist two distinct available colors `k₁ ≠ k₂`. -/
theorem two_available_colors_of_diff_ports (c : ColoringOff H w)
    (hodd : Odd (Fintype.card V)) {a b : V}
    (ha : H.Adj w a) (hb : H.Adj w b) (hdiff : c.col s(w, a) ≠ c.col s(w, b)) :
    let c₁ := c.col s(w, a)
    let c₂ := c.col s(w, b)
    c.colorPort c₁ Finset.univ = 2 ∧
    c.colorPort c₂ Finset.univ = 2 ∧
    (∀ k : Fin 4, k ≠ c₁ → k ≠ c₂ → c.isAvailable k) ∧
    (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ c.isAvailable k₁ ∧ c.isAvailable k₂) := by
  dsimp only
  set c₁ := c.col s(w, a)
  set c₂ := c.col s(w, b)
  have hpos1 : 1 ≤ c.colorPort c₁ Finset.univ := by
    unfold colorPort
    exact card_pos.mpr ⟨⟨a, ha.ne.symm⟩, mem_filter.mpr ⟨mem_univ _, ha, rfl⟩⟩
  have hpos2 : 1 ≤ c.colorPort c₂ Finset.univ := by
    unfold colorPort
    exact card_pos.mpr ⟨⟨b, hb.ne.symm⟩, mem_filter.mpr ⟨mem_univ _, hb, rfl⟩⟩
  have hev1 : Even (c.colorPort c₁ Finset.univ) := c.port_color_even_of_odd_order hodd c₁
  have hev2 : Even (c.colorPort c₂ Finset.univ) := c.port_color_even_of_odd_order hodd c₂
  have hge2_1 : 2 ≤ c.colorPort c₁ Finset.univ := by rcases hev1 with ⟨k, hk⟩; omega
  have hge2_2 : 2 ≤ c.colorPort c₂ Finset.univ := by rcases hev2 with ⟨k, hk⟩; omega
  have htot : (∑ i : Fin 4, c.colorPort i Finset.univ) = 4 := by
    rw [c.sum_colorPort_eq_portCount, c.portCount_univ]
  have hpair_sub : ({c₁, c₂} : Finset (Fin 4)) ⊆ Finset.univ := subset_univ _
  have hsum_le : c.colorPort c₁ Finset.univ + c.colorPort c₂ Finset.univ ≤ 4 := by
    calc
      c.colorPort c₁ Finset.univ + c.colorPort c₂ Finset.univ
          = ∑ i ∈ ({c₁, c₂} : Finset (Fin 4)), c.colorPort i Finset.univ := by
            rw [sum_pair hdiff]
      _ ≤ ∑ i : Fin 4, c.colorPort i Finset.univ :=
            sum_le_sum_of_subset hpair_sub
      _ = 4 := htot
  have hp1 : c.colorPort c₁ Finset.univ = 2 := by omega
  have hp2 : c.colorPort c₂ Finset.univ = 2 := by omega
  have havail : ∀ k : Fin 4, k ≠ c₁ → k ≠ c₂ → c.isAvailable k := by
    intro k hk1 hk2
    have hsum3 : c.colorPort c₁ Finset.univ + c.colorPort c₂ Finset.univ + c.colorPort k Finset.univ ≤ 4 := by
      have hk_not : k ∉ ({c₁, c₂} : Finset (Fin 4)) := by simp [hk1, hk2]
      calc
        c.colorPort c₁ Finset.univ + c.colorPort c₂ Finset.univ + c.colorPort k Finset.univ
            = ∑ i ∈ insert k ({c₁, c₂} : Finset (Fin 4)), c.colorPort i Finset.univ := by
              rw [sum_insert hk_not, sum_pair hdiff]; ring
        _ ≤ ∑ i : Fin 4, c.colorPort i Finset.univ := sum_le_sum_of_subset (subset_univ _)
        _ = 4 := htot
    have hpk0 : c.colorPort k Finset.univ = 0 := by omega
    intro u hu hcol
    unfold colorPort at hpk0
    have hmem : (⟨u, hu.ne.symm⟩ : RemVert V w) ∈
        Finset.univ.filter (fun x : RemVert V w => H.Adj w x.1 ∧ c.col s(w, x.1) = k) :=
      mem_filter.mpr ⟨mem_univ _, hu, hcol⟩
    have := card_pos.mpr ⟨_, hmem⟩
    omega
  have hex2 : ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ c.isAvailable k₁ ∧ c.isAvailable k₂ := by
    have hcard_rem : ((Finset.univ : Finset (Fin 4)) \ {c₁, c₂}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hdiff]
    obtain ⟨k₁, k₂, hkne, hEq⟩ := card_eq_two.mp hcard_rem
    have hk1 : k₁ ≠ c₁ ∧ k₁ ≠ c₂ := by
      have hmem : k₁ ∈ (Finset.univ : Finset (Fin 4)) \ {c₁, c₂} := by rw [hEq]; simp
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hmem
      push Not at hmem; exact hmem
    have hk2 : k₂ ≠ c₁ ∧ k₂ ≠ c₂ := by
      have hmem : k₂ ∈ (Finset.univ : Finset (Fin 4)) \ {c₁, c₂} := by rw [hEq]; simp
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hmem
      push Not at hmem; exact hmem
    exact ⟨k₁, k₂, hkne, havail k₁ hk1.1 hk1.2, havail k₂ hk2.1 hk2.2⟩
  exact ⟨hp1, hp2, havail, hex2⟩

/-- **Monochromatic-Cut Parity Lemma:**
    Suppose `|V|` is odd, `c` is a 4-edge-coloring off `w` with `c(w a) ≠ c(w b)`, `k` is an
    available color, and `S ⊆ V(H - w)` has `δ_R(S) ⊆ M_k` (`colorCut i S = 0` for all `i ≠ k`)
    and separates the 4 neighbors of `w` (`0 < portCount S < 4`).
    Then `S` has even cardinality, contains exactly 2 ports, and MUST separate `a` from `b`! -/
theorem monochromatic_cut_separates_diff_ports (c : ColoringOff H w)
    (hodd : Odd (Fintype.card V)) {a b : V}
    (ha : H.Adj w a) (hb : H.Adj w b) (hdiff : c.col s(w, a) ≠ c.col s(w, b))
    (k : Fin 4) (hk_avail : c.isAvailable k)
    (S : Finset (RemVert V w))
    (hmono : ∀ i : Fin 4, i ≠ k → c.colorCut i S = 0)
    (hsep_lo : 0 < portCount (H := H) S) (hsep_hi : portCount (H := H) S < 4) :
    Even S.card ∧
    portCount (H := H) S = 2 ∧
    ((⟨a, ha.ne.symm⟩ ∈ S ∧ ⟨b, hb.ne.symm⟩ ∉ S) ∨
     (⟨a, ha.ne.symm⟩ ∉ S ∧ ⟨b, hb.ne.symm⟩ ∈ S)) := by
  have htwo := c.two_available_colors_of_diff_ports hodd ha hb hdiff
  rcases htwo with ⟨hp1, hp2, havail, k₁, k₂, hkne, hk1, hk2⟩
  have hj_ex : ∃ j : Fin 4, j ≠ k ∧ c.isAvailable j := by
    by_cases h : k₁ = k
    · exact ⟨k₂, fun h2 => hkne (h.trans h2.symm), hk2⟩
    · exact ⟨k₁, h, hk1⟩
  obtain ⟨j, hjk, hj_avail⟩ := hj_ex
  have hpj0 : c.colorPort j S = 0 := by
    unfold colorPort
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro u _ ⟨hadj, hcol⟩
    exact hj_avail u.1 hadj hcol
  have hS_even : Even S.card := by
    have heq := c.color_parity_equation j S
    rw [hmono j hjk, hpj0, add_zero, add_zero] at heq
    exact ⟨c.colorInternal j S, by omega⟩
  have hport_even : ∀ i : Fin 4, i ≠ k → Even (c.colorPort i S) := by
    intro i hik
    have heq := c.color_parity_equation i S
    rw [hmono i hik, add_zero] at heq
    rcases hS_even with ⟨m, hm⟩
    exact ⟨m - c.colorInternal i S, by omega⟩
  set c₁ := c.col s(w, a)
  set c₂ := c.col s(w, b)
  have hc1k : c₁ ≠ k := hk_avail a ha
  have hc2k : c₂ ≠ k := hk_avail b hb
  have hle1 : c.colorPort c₁ S ≤ 2 := by
    rw [← hp1]; unfold colorPort
    exact card_le_card (filter_subset_filter _ (subset_univ S))
  have hle2 : c.colorPort c₂ S ≤ 2 := by
    rw [← hp2]; unfold colorPort
    exact card_le_card (filter_subset_filter _ (subset_univ S))
  have hzero_other : ∀ i : Fin 4, i ≠ c₁ → i ≠ c₂ → c.colorPort i S = 0 := by
    intro i hi1 hi2
    unfold colorPort
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro u _ ⟨hadj, hcol⟩
    exact havail i hi1 hi2 u.1 hadj hcol
  have hport_sum : portCount (H := H) S = c.colorPort c₁ S + c.colorPort c₂ S := by
    rw [← c.sum_colorPort_eq_portCount S]
    have hsplit := Finset.sum_subset (s₁ := ({c₁, c₂} : Finset (Fin 4))) (s₂ := Finset.univ)
      (subset_univ _) (fun i _ hi => by
        simp only [mem_insert, mem_singleton] at hi
        push Not at hi
        exact hzero_other i hi.1 hi.2)
    rw [← hsplit, sum_pair hdiff]
  have hev1 : Even (c.colorPort c₁ S) := hport_even c₁ hc1k
  have hev2 : Even (c.colorPort c₂ S) := hport_even c₂ hc2k
  have hcases : (c.colorPort c₁ S = 2 ∧ c.colorPort c₂ S = 0) ∨
                (c.colorPort c₁ S = 0 ∧ c.colorPort c₂ S = 2) := by
    rcases hev1 with ⟨m1, hm1⟩
    rcases hev2 with ⟨m2, hm2⟩
    omega
  refine ⟨hS_even, by rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega, ?_⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hsub1 : S.filter (fun u => H.Adj w u.1 ∧ c.col s(w, u.1) = c₁) =
        Finset.univ.filter (fun u : RemVert V w => H.Adj w u.1 ∧ c.col s(w, u.1) = c₁) :=
      Finset.eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ S)) (by
        unfold colorPort at h1 hp1; omega)
    have ha_in : (⟨a, ha.ne.symm⟩ : RemVert V w) ∈ S := by
      have hm : (⟨a, ha.ne.symm⟩ : RemVert V w) ∈
          S.filter (fun u => H.Adj w u.1 ∧ c.col s(w, u.1) = c₁) := by
        rw [hsub1]; exact mem_filter.mpr ⟨mem_univ _, ha, rfl⟩
      exact (mem_filter.mp hm).1
    have hb_out : (⟨b, hb.ne.symm⟩ : RemVert V w) ∉ S := by
      intro hb_in
      have hm : (⟨b, hb.ne.symm⟩ : RemVert V w) ∈
          S.filter (fun u => H.Adj w u.1 ∧ c.col s(w, u.1) = c₂) :=
        mem_filter.mpr ⟨hb_in, hb, rfl⟩
      have hpos : 0 < c.colorPort c₂ S := card_pos.mpr ⟨_, hm⟩
      omega
    exact ⟨ha_in, hb_out⟩
  · right
    have hsub2 : S.filter (fun u => H.Adj w u.1 ∧ c.col s(w, u.1) = c₂) =
        Finset.univ.filter (fun u : RemVert V w => H.Adj w u.1 ∧ c.col s(w, u.1) = c₂) :=
      Finset.eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ S)) (by
        unfold colorPort at h2 hp2; omega)
    have hb_in : (⟨b, hb.ne.symm⟩ : RemVert V w) ∈ S := by
      have hm : (⟨b, hb.ne.symm⟩ : RemVert V w) ∈
          S.filter (fun u => H.Adj w u.1 ∧ c.col s(w, u.1) = c₂) := by
        rw [hsub2]; exact mem_filter.mpr ⟨mem_univ _, hb, rfl⟩
      exact (mem_filter.mp hm).1
    have ha_out : (⟨a, ha.ne.symm⟩ : RemVert V w) ∉ S := by
      intro ha_in
      have hm : (⟨a, ha.ne.symm⟩ : RemVert V w) ∈
          S.filter (fun u => H.Adj w u.1 ∧ c.col s(w, u.1) = c₁) :=
        mem_filter.mpr ⟨ha_in, ha, rfl⟩
      have hpos : 0 < c.colorPort c₁ S := card_pos.mpr ⟨_, hm⟩
      omega
    exact ⟨ha_out, hb_in⟩

/-- **Euler Facial-Triangle Monochromatic-Cut Parity Theorem:**
    If `|V|` is odd, `c` is a 4-edge-coloring off `w` with `c(w a) ≠ c(w b)`, `k` is an
    available color, and edge `a b` exists in `H` and survives in `R_k` (`c(a b) ≠ k`),
    then NO subset `S ⊆ V(H - w)` with `δ_R(S) ⊆ M_k` can separate the 4 neighbors of `w`! -/
theorem facial_triangle_no_separating_monochromatic_cut (c : ColoringOff H w)
    (hodd : Odd (Fintype.card V)) {a b : V}
    (ha : H.Adj w a) (hb : H.Adj w b) (hab : H.Adj a b)
    (hdiff : c.col s(w, a) ≠ c.col s(w, b))
    (k : Fin 4) (hk_avail : c.isAvailable k) (hab_surv : c.col s(a, b) ≠ k)
    (S : Finset (RemVert V w))
    (hmono : ∀ i : Fin 4, i ≠ k → c.colorCut i S = 0) :
    ¬ (0 < portCount (H := H) S ∧ portCount (H := H) S < 4) := by
  rintro ⟨hlo, hhi⟩
  have hsep := (c.monochromatic_cut_separates_diff_ports hodd ha hb hdiff k hk_avail S hmono hlo hhi).2.2
  set j := c.col s(a, b)
  have hcut0 : c.colorCut j S = 0 := hmono j hab_surv
  let a' : RemVert V w := ⟨a, ha.ne.symm⟩
  let b' : RemVert V w := ⟨b, hb.ne.symm⟩
  have hedge : s(a', b') ∈ (c.colorGraphR j).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ⟨hab, rfl⟩
  have hcross : (∃ u ∈ s(a', b'), u ∈ S) ∧ (∃ u ∈ s(a', b'), u ∉ S) := by
    rcases hsep with ⟨hin, hout⟩ | ⟨hout, hin⟩
    · exact ⟨⟨a', by simp, hin⟩, ⟨b', by simp, hout⟩⟩
    · exact ⟨⟨b', by simp, hin⟩, ⟨a', by simp, hout⟩⟩
  have hpos : 0 < c.colorCut j S := by
    unfold colorCut cutCard
    exact card_pos.mpr ⟨s(a', b'), mem_filter.mpr ⟨hedge, hcross⟩⟩
  omega

/-- **Existence of a Separating-Cut-Free Available Color on Any Facial Triangle:**
    Under the hypotheses of the facial-triangle theorem (`|V|` odd, triangle `w a b`,
    and `c(w a) ≠ c(w b)`), there exists an available color `k` such that `a b` survives
    in `R_k` and NO cut `S ⊆ V(H - w)` with `δ_R(S) ⊆ M_k` separates the 4 neighbors of `w`. -/
theorem facial_triangle_exists_good_available_color (c : ColoringOff H w)
    (hodd : Odd (Fintype.card V)) {a b : V}
    (ha : H.Adj w a) (hb : H.Adj w b) (hab : H.Adj a b)
    (hdiff : c.col s(w, a) ≠ c.col s(w, b)) :
    ∃ k : Fin 4, c.isAvailable k ∧ c.col s(a, b) ≠ k ∧
      ∀ S : Finset (RemVert V w),
        (∀ i : Fin 4, i ≠ k → c.colorCut i S = 0) →
        ¬ (0 < portCount (H := H) S ∧ portCount (H := H) S < 4) := by
  obtain ⟨_, _, _, k₁, k₂, hkne, hk1, hk2⟩ :=
    c.two_available_colors_of_diff_ports hodd ha hb hdiff
  by_cases h1 : c.col s(a, b) = k₁
  · have h2 : c.col s(a, b) ≠ k₂ := fun h2 => hkne (h1.symm.trans h2)
    exact ⟨k₂, hk2, h2, fun S hmono =>
      c.facial_triangle_no_separating_monochromatic_cut hodd ha hb hab hdiff k₂ hk2 h2 S hmono⟩
  · exact ⟨k₁, hk1, h1, fun S hmono =>
      c.facial_triangle_no_separating_monochromatic_cut hodd ha hb hab hdiff k₁ hk1 h1 S hmono⟩

end ColoringOff

end FacialTriangleParity

end HalfIntegralTSP.PlanarSplitAndOneStar
