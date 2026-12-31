module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Asymmetric Plane-Star Couplings and the 4CT-Free Planar `87/61` Bound

This module formalizes the algebraic, probabilistic, discharging, merger, and sharpness
results for the Four-Color-Theorem-free and Guenin-free planar tour bound
`87/61 = 10/7 - 1/427` (using only Edmonds' perfect-matching polytope):

1. **Plane star law `P(z, t)` and mixture `F_λ = (1 - λ) U + λ Z_E`:**
   - Explicit probability mass function on all 8 even subsets of a plane 4-star `Fin 4`,
     class masses `(1 - z - t/2, t/2, t/2, z - t/2)`, nonnegativity and unit sum,
     complement invariance, exact fair edge marginal `1/2` on every label, and exact
     odd-block probabilities `(z, z, t)` on the two noncrossing pairings and the crossing
     pairing.
   - Mixture `F_λ = (1 - λ) U + λ Z_E` with `(z, t, β) = (1/2 + λ/6, 1/2 - λ/18, 1/8 - λ/24)`,
     root-load dominance `1/2 + (1 - z - t/2)/4 ≤ 1/2 + 2β = 1 - z/2`, and exact values
     `(z, t, β) = (35/61, 29/61, 13/122)` and `2 - z = 87/61 = 10/7 - 1/427` at `λ = 27/61`.

2. **Edmonds `Z_E` triangle-cut uniqueness and exact diamond-edge mark law:**
   - Uniqueness of any probability distribution `(p_all, p_0, p_1, p_2)` on even subsets of a
     triangle with edge marginals `2/3`: forces `p_all = 0` and `p_0 = p_1 = p_2 = 1/3`.
   - Exact 36-outcome product model of two independent diagonal-graph triangles `(b, b_1, b_2)`
     and `(w, w_1, w_2)` at a diamond edge `xy`: proves exact probabilities `2/9` (`x` crosses
     with `xy` absent), `1/18` (`y` isolated), `1/18` (both cross, covering Event 1), `1/9`
     (`y` turns and receives a mark), conditional probabilities `(1/4, 1/4, 1/2)`, and exact
     balance of the two-direction mark discount `2 * (1/2) * (1/9) = 1/9 = 2 * (1/18)` against
     the Event 1 charge.

3. **Heavy charge `B(d)`, merger gains, `p = 3` order-3 checks, and `λ = 27/61` assembly:**
   - Exact mean light charge `L = 53/18`, heavy charge function `h(u)` and `B(d)`, and the
     universal paired-complement bound `(h(u) + h(d - u)) / 2 ≤ B(d)` for all even `d ≥ 6`
     and all even `u ≤ d`.
   - First merger gain `∑ B(d_i) - B(D) ≥ (70a + 17(q - 1) - 2)/36 > 6(q - 1)` for all
     `q ≥ 2`, `a ≥ 3(q - 1)` (showing the `d = 8` bumps strictly help).
   - Second merger gain (`a = 2` consecutive cost `2 < 26/9 ≤ 53/18`; `a ≥ 3` cost
     `2/3 < 29/6`).
   - All three `p = 3` cases (`l = 2, 1, 0`) for both the `D_{Z_E}` bound and the combined
     inequality `34 D_U + 27 D_{Z_E} ≤ 13(m - 4)/2`.
   - Exact `a = 7/3 - 1/λ = 2/27` algebraic decomposition and heavy coefficient domination
     over `B(d)` (including the `1/64` uniform saving at `d = 8`), yielding `D_{F_{27/61}} ≤ β(m - 4)`.

4. **Sharp arbitrary-cut-law ceilings on the plane atom family `T_p`:**
   - Exact closed-form rooted excess `E_p(λ) = p(2λ - 1)/4 - 1/2 + (1 - λ)(3/4)^p / 2`.
   - Exact rooted threshold `λ ≤ 1/2` (ratio ceiling `17/12`), proving `E_p(λ) > 0` for large
     `p` whenever `λ > 1/2` and `E_p(λ) < 0` for all `p ≥ 3` when `0 ≤ λ ≤ 1/2`.
   - Explicit failures at `T_3` (`λ = 1`), `T_4` (`λ = 3/4`), and `T_10` (`λ = 3/5`).
   - Exact full-test threshold `λ ≤ 207/431` (ratio ceiling `612/431`) at `T_3` and across
     all `p ≥ 3`.
   - Exact analytic-`U` threshold `λ ≤ 7/15` (ratio ceiling `64/45`), plus the `4/3` octahedron
     bound and the strict planar ratio chain `4/3 < 17/12 < 612/431 < 64/45 < 87/61 < 10/7`.
-/

namespace HalfIntegralTSP.PlanarEightySevenSixtyFirsts

/-! ### Section 1: Plane Star Law `P(z, t)` and Mixture `F_λ = (1 - λ) U + λ Z_E` -/

/-- The four class masses of the plane star law `P(z, t)`:
- `0`: empty/full class `1 - z - t/2`,
- `1`: first noncrossing pair class `t/2`,
- `2`: second noncrossing pair class `t/2`,
- `3`: crossing pair class `z - t/2`. -/
def planeClassMass (z t : ℚ) : Fin 4 → ℚ
  | 0 => 1 - z - t / 2
  | 1 => t / 2
  | 2 => t / 2
  | 3 => z - t / 2

/-- The 8 even subsets of a plane 4-star `Fin 4` in cyclic order `0, 1, 2, 3`:
- `0`: `∅`, `1`: `{0, 1, 2, 3}` (class 0)
- `2`: `{0, 1}`, `3`: `{2, 3}` (class 1, noncrossing turn)
- `4`: `{0, 3}`, `5`: `{1, 2}` (class 2, noncrossing turn)
- `6`: `{0, 2}`, `7`: `{1, 3}` (class 3, crossing). -/
def evenStarSet : Fin 8 → Finset (Fin 4)
  | 0 => ∅
  | 1 => {0, 1, 2, 3}
  | 2 => {0, 1}
  | 3 => {2, 3}
  | 4 => {0, 3}
  | 5 => {1, 2}
  | 6 => {0, 2}
  | 7 => {1, 3}

/-- Complement involution on the 8 even subsets of `Fin 4`. -/
def evenStarComp : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0
  | 2 => 3 | 3 => 2
  | 4 => 5 | 5 => 4
  | 6 => 7 | 7 => 6

/-- Probability mass of each of the 8 even star subsets under `P(z, t)`. -/
def planeStarPMF (z t : ℚ) (s : Fin 8) : ℚ :=
  planeClassMass z t ⟨s.val / 2, by omega⟩ / 2

/-- Parity of the intersection of an even star subset with a block `{a, b}`:
`true` iff exactly one of `a, b` is in the subset. -/
def blockOdd (a b : Fin 4) (s : Fin 8) : Bool :=
  xor (decide (a ∈ evenStarSet s)) (decide (b ∈ evenStarSet s))

/-- Every `evenStarSet s` has even cardinality and `evenStarComp` is exact set complement. -/
theorem evenStarSet_basic :
    (∀ s : Fin 8, Even (evenStarSet s).card) ∧
    (∀ s : Fin 8, evenStarSet (evenStarComp s) = Finset.univ \ evenStarSet s) := by
  constructor
  · intro s; fin_cases s <;> decide
  · intro s; fin_cases s <;> decide

/-- Exact identities for `P(z, t)`:
1. The four class masses sum to `1`.
2. Nonnegativity of all 4 class masses and all 8 subset probabilities when
   `0 ≤ t`, `t/2 ≤ z`, `z + t/2 ≤ 1`.
3. Total probability over all 8 even subsets equals `1`.
4. Exact complement invariance.
5. Exact fair edge marginal `1/2` on every label `ℓ ∈ Fin 4`.
6. Exact odd-block probabilities `z, z, t` on the two noncrossing pairings `({0,1}, {0,3})`
   and the crossing pairing `{0,2}`. -/
theorem planeStar_identities (z t : ℚ) :
    (∑ c : Fin 4, planeClassMass z t c = 1) ∧
    (∑ s : Fin 8, planeStarPMF z t s = 1) ∧
    (∀ s : Fin 8, planeStarPMF z t (evenStarComp s) = planeStarPMF z t s) ∧
    (∀ ℓ : Fin 4, ∑ s : Fin 8, (if ℓ ∈ evenStarSet s then planeStarPMF z t s else 0) = 1 / 2) ∧
    (∑ s : Fin 8, (if blockOdd 0 1 s then planeStarPMF z t s else 0) = z) ∧
    (∑ s : Fin 8, (if blockOdd 0 3 s then planeStarPMF z t s else 0) = z) ∧
    (∑ s : Fin 8, (if blockOdd 0 2 s then planeStarPMF z t s else 0) = t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, planeClassMass]
  · simp [Fin.sum_univ_eight, planeStarPMF, planeClassMass]; ring
  · intro s; fin_cases s <;> simp [evenStarComp, planeStarPMF, planeClassMass]
  · intro ℓ; fin_cases ℓ <;> simp [Fin.sum_univ_eight, evenStarSet, planeStarPMF, planeClassMass] <;> ring
  · simp [Fin.sum_univ_eight, blockOdd, evenStarSet, planeStarPMF, planeClassMass]; ring
  · simp [Fin.sum_univ_eight, blockOdd, evenStarSet, planeStarPMF, planeClassMass]; ring
  · simp [Fin.sum_univ_eight, blockOdd, evenStarSet, planeStarPMF, planeClassMass]; ring

/-- Nonnegativity of `planeClassMass` and `planeStarPMF` under the feasibility inequalities. -/
theorem planeStar_nonneg {z t : ℚ} (ht : 0 ≤ t) (htz : t / 2 ≤ z) (hzt : z + t / 2 ≤ 1) :
    (∀ c : Fin 4, 0 ≤ planeClassMass z t c) ∧
    (∀ s : Fin 8, 0 ≤ planeStarPMF z t s) := by
  have hc : ∀ c : Fin 4, 0 ≤ planeClassMass z t c := by
    intro c; fin_cases c <;> simp [planeClassMass] <;> linarith
  exact ⟨hc, fun s => div_nonneg (hc _) (by norm_num)⟩

/-- Mixture parameters for `F_λ = (1 - λ) U + λ Z_E` where `U = P(1/2, 1/2)` and
`Z_E = P(2/3, 4/9)`. -/
def mixZ (lam : ℚ) : ℚ := 1 / 2 + lam / 6
def mixT (lam : ℚ) : ℚ := 1 / 2 - lam / 18
def mixBeta (lam : ℚ) : ℚ := 1 / 8 - lam / 24

/-- Exact mixture identities for `F_λ = (1 - λ) U + λ Z_E`, feasibility on `[0, 1]`,
root-load dominance `1/2 + (1 - z - t/2)/4 ≤ 1/2 + 2β = 1 - z/2`, and the exact
`87/61 = 10/7 - 1/427` instantiation at `λ = 27/61`. -/
theorem mixture_F_identities (lam : ℚ) :
    (1 - lam) * (1 / 2 : ℚ) + lam * (2 / 3) = mixZ lam ∧
    (1 - lam) * (1 / 2 : ℚ) + lam * (4 / 9) = mixT lam ∧
    (1 - mixZ lam) / 4 = mixBeta lam ∧
    (∀ s : Fin 8,
      (1 - lam) * planeStarPMF (1 / 2) (1 / 2) s + lam * planeStarPMF (2 / 3) (4 / 9) s =
        planeStarPMF (mixZ lam) (mixT lam) s) ∧
    (1 / 2 : ℚ) + 2 * mixBeta lam = 1 - mixZ lam / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mixZ; ring
  · unfold mixT; ring
  · unfold mixZ mixBeta; ring
  · intro s
    fin_cases s <;> simp [planeStarPMF, planeClassMass, mixZ, mixT] <;> ring
  · unfold mixZ mixBeta; ring

/-- Feasibility and root-load dominance for `F_λ` on `0 ≤ λ ≤ 1`. -/
theorem mixture_F_feasible_and_root_dominance {lam : ℚ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (∀ s : Fin 8, 0 ≤ planeStarPMF (mixZ lam) (mixT lam) s) ∧
    (1 / 2 : ℚ) + planeClassMass (mixZ lam) (mixT lam) 0 / 4 ≤ 1 / 2 + 2 * mixBeta lam ∧
    max ((1 / 2 : ℚ) + 2 * mixBeta lam)
        ((1 / 2 : ℚ) + planeClassMass (mixZ lam) (mixT lam) 0 / 4) = 1 - mixZ lam / 2 := by
  have hnn : ∀ s : Fin 8, 0 ≤ planeStarPMF (mixZ lam) (mixT lam) s :=
    (planeStar_nonneg (z := mixZ lam) (t := mixT lam)
      (by unfold mixT; linarith)
      (by unfold mixZ mixT; linarith)
      (by unfold mixZ mixT; linarith)).2
  have hdom : (1 / 2 : ℚ) + planeClassMass (mixZ lam) (mixT lam) 0 / 4 ≤
      1 / 2 + 2 * mixBeta lam := by
    unfold planeClassMass mixZ mixT mixBeta
    linarith
  have heq : (1 / 2 : ℚ) + 2 * mixBeta lam = 1 - mixZ lam / 2 := by
    unfold mixZ mixBeta; ring
  refine ⟨hnn, hdom, ?_⟩
  rw [max_eq_left hdom, heq]

/-- Exact numerical values at `λ = 27/61` giving the planar ratio `87/61 = 10/7 - 1/427`. -/
theorem planar_87_61_parameters :
    let lam : ℚ := 27 / 61
    mixZ lam = 35 / 61 ∧
    mixT lam = 29 / 61 ∧
    mixBeta lam = 13 / 122 ∧
    1 - mixZ lam / 2 = 87 / 122 ∧
    2 - mixZ lam = 87 / 61 ∧
    (87 / 61 : ℚ) = 10 / 7 - 1 / 427 := by
  dsimp only [mixZ, mixT, mixBeta]
  norm_num

/-! ### Section 2: Edmonds `Z_E` Triangle-Cut Uniqueness & Diamond-Edge Mark Law -/

/-- Any probability distribution `(p_all, p_0, p_1, p_2)` on the even-sized cut subsets of a
triangle (size 0 with mass `p_all`, the three size-2 cuts with masses `p_0, p_1, p_2`) whose
three edge marginals all equal `2/3` is UNIQUELY forced to `p_all = 0` and
`p_0 = p_1 = p_2 = 1/3`. -/
theorem edmonds_triangle_cut_uniqueness {p_all p0 p1 p2 : ℚ}
    (hsum : p_all + p0 + p1 + p2 = 1)
    (he01 : p0 + p1 = 2 / 3)
    (he12 : p1 + p2 = 2 / 3)
    (he20 : p2 + p0 = 2 / 3) :
    p_all = 0 ∧ p0 = 1 / 3 ∧ p1 = 1 / 3 ∧ p2 = 1 / 3 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The six nonconstant bit triples `(b_0, b_1, b_2) ∈ Bool³` on a diagonal-graph triangle,
which are equiprobable (mass `1/6` each) under the fair-flip lift of `Z_E`. -/
def nonconstTriple : Fin 6 → Bool × Bool × Bool
  | 0 => (true,  false, false)
  | 1 => (false, true,  true)
  | 2 => (false, true,  false)
  | 3 => (true,  false, true)
  | 4 => (false, false, true)
  | 5 => (true,  true,  false)

/-- All six triples are nonconstant, pairwise distinct, and give exact edge marginals `2/3`
with zero mass on constant triples. -/
theorem nonconstTriple_triangle_stats :
    (∀ i : Fin 6, let (a, b, c) := nonconstTriple i; ¬(a = b ∧ b = c)) ∧
    Function.Injective nonconstTriple ∧
    ((Finset.univ.filter fun i : Fin 6 => (nonconstTriple i).1 ≠ (nonconstTriple i).2.1).card : ℚ) / 6 = 2 / 3 ∧
    ((Finset.univ.filter fun i : Fin 6 => (nonconstTriple i).2.1 ≠ (nonconstTriple i).2.2).card : ℚ) / 6 = 2 / 3 ∧
    ((Finset.univ.filter fun i : Fin 6 => (nonconstTriple i).2.2 ≠ (nonconstTriple i).1).card : ℚ) / 6 = 2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | cases hij
  · norm_num [show (Finset.univ.filter fun i : Fin 6 => (nonconstTriple i).1 ≠ (nonconstTriple i).2.1).card = 4 by decide]
  · norm_num [show (Finset.univ.filter fun i : Fin 6 => (nonconstTriple i).2.1 ≠ (nonconstTriple i).2.2).card = 4 by decide]
  · norm_num [show (Finset.univ.filter fun i : Fin 6 => (nonconstTriple i).2.2 ≠ (nonconstTriple i).1).card = 4 by decide]

/-- Joint 36-outcome space `Fin 6 × Fin 6` for the two independent diagonal-graph triangles
`(b, b_1, b_2)` and `(w, w_1, w_2)` incident to a diamond edge `xy`.
At `x`, the four cyclic sectors are `(b, w, b_1, w_1)`; at `y`, they are `(b, w, b_2, w_2)`.
Edge `xy` is absent iff `b = w`. -/
def xCrossesAbsent (ω : Fin 6 × Fin 6) : Bool :=
  let (b, b1, _) := nonconstTriple ω.1
  let (w, w1, _) := nonconstTriple ω.2
  (b == w) && (b1 != b) && (w1 != w)

/-- Status of the other endpoint `y` (with sectors `b, w, b_2, w_2`) when `b = w`:
- isolated iff `b_2 = b` and `w_2 = w` (all 4 labels absent),
- crossing iff `b_2 ≠ b` and `w_2 ≠ w` (the two perimeter labels selected, opposite edge absent),
- turn iff `b_2 ≠ w_2` (one perimeter label and the opposite edge selected, consecutive). -/
def yIsolated (ω : Fin 6 × Fin 6) : Bool :=
  let (b, _, b2) := nonconstTriple ω.1
  let (w, _, w2) := nonconstTriple ω.2
  (b == w) && (b2 == b) && (w2 == w)

def yCrossesAbsent (ω : Fin 6 × Fin 6) : Bool :=
  let (b, _, b2) := nonconstTriple ω.1
  let (w, _, w2) := nonconstTriple ω.2
  (b == w) && (b2 != b) && (w2 != w)

def yTurnsAbsent (ω : Fin 6 × Fin 6) : Bool :=
  let (b, _, b2) := nonconstTriple ω.1
  let (w, _, w2) := nonconstTriple ω.2
  (b == w) && (b2 != w2)

/-- Exact diamond-edge mark joint probabilities over the 36-outcome independent triangle law:
- `Pr(x crosses with xy absent) = 8/36 = 2/9`,
- `Pr(x crosses ∧ y isolated) = 2/36 = 1/18` (conditional `1/4`),
- `Pr(x crosses ∧ y crosses, xy absent) = 2/36 = 1/18` (conditional `1/4`, Event 1 bound),
- `Pr(x crosses ∧ y turns, xy absent) = 4/36 = 1/9` (conditional `1/2`, mark probability),
- Expected mark discount over both directions `2 * (1/2) * (1/9) = 1/9` equals the Event 1
  charge `2 * (1/18) = 1/9`. -/
theorem diamond_edge_mark_joint_law :
    let Ω : Finset (Fin 6 × Fin 6) := Finset.univ
    let pXCross : ℚ := ((Ω.filter fun ω => xCrossesAbsent ω).card : ℚ) / 36
    let pBothCross : ℚ := ((Ω.filter fun ω => xCrossesAbsent ω && yCrossesAbsent ω).card : ℚ) / 36
    let pXCrossYIso : ℚ := ((Ω.filter fun ω => xCrossesAbsent ω && yIsolated ω).card : ℚ) / 36
    let pMark : ℚ := ((Ω.filter fun ω => xCrossesAbsent ω && yTurnsAbsent ω).card : ℚ) / 36
    pXCross = 2 / 9 ∧
    pXCrossYIso = 1 / 18 ∧
    pBothCross = 1 / 18 ∧
    pMark = 1 / 9 ∧
    pXCrossYIso / pXCross = 1 / 4 ∧
    pBothCross / pXCross = 1 / 4 ∧
    pMark / pXCross = 1 / 2 ∧
    2 * ((1 / 2 : ℚ) * pMark) = 1 / 9 ∧
    2 * pBothCross = 1 / 9 := by
  dsimp only
  have h1 : (Finset.univ.filter fun ω : Fin 6 × Fin 6 => xCrossesAbsent ω).card = 8 := by decide
  have h2 : (Finset.univ.filter fun ω : Fin 6 × Fin 6 => xCrossesAbsent ω && yCrossesAbsent ω).card = 2 := by decide
  have h3 : (Finset.univ.filter fun ω : Fin 6 × Fin 6 => xCrossesAbsent ω && yIsolated ω).card = 2 := by decide
  have h4 : (Finset.univ.filter fun ω : Fin 6 × Fin 6 => xCrossesAbsent ω && yTurnsAbsent ω).card = 4 := by decide
  rw [h1, h2, h3, h4]
  norm_num

/-- Also verify that the two independent 2/3-cuts give exact `Z_E` star law `P(2/3, 4/9)`
and mean light charge `53/18`. -/
theorem light_charge_mean_Z_E :
    let pIso : ℚ := planeStarPMF (2 / 3) (4 / 9) 0
    let pFull : ℚ := planeStarPMF (2 / 3) (4 / 9) 1
    let pTurn : ℚ := planeClassMass (2 / 3) (4 / 9) 1 + planeClassMass (2 / 3) (4 / 9) 2
    let pCross : ℚ := planeClassMass (2 / 3) (4 / 9) 3
    pIso = 1 / 18 ∧
    pFull = 1 / 18 ∧
    pTurn = 4 / 9 ∧
    pCross = 4 / 9 ∧
    12 * pIso + 1 * pFull + 3 * pTurn + 2 * pCross = 53 / 18 := by
  dsimp only [planeStarPMF, planeClassMass]
  norm_num

/-! ### Section 3: Heavy Charge `B(d)`, Merger Gains, `p = 3` Checks, and `λ = 27/61` Assembly -/

/-- Light vertex budget coefficient `L = 53/18`. -/
def lightBudget : ℚ := 53 / 18

/-- Heavy bonus weight `γ(u)`: `1` at `u = 0`, `1/2` at `u ∈ {2, 4}`, `0` for `u ≥ 6`. -/
def gammaBonus (u : ℕ) : ℚ :=
  if u = 0 then 1
  else if u = 2 ∨ u = 4 then 1 / 2
  else 0

/-- Heavy vertex charge `h(u) = min(12, 2u + (11/18) γ(u))` in units of `1/12` of a component. -/
def heavyCharge (u : ℕ) : ℚ :=
  min 12 (2 * (u : ℚ) + (11 / 18 : ℚ) * gammaBonus u)

/-- Heavy budget function `B(d) = (35d + 17 + 2 · 1_{d=8}) / 36`. -/
def heavyBudget (d : ℕ) : ℚ :=
  (35 * (d : ℚ) + 17 + if d = 8 then 2 else 0) / 36

/-- Equivalent expression `B(d) = d + 1/2 - η_d / 36` with `η_8 = 7` and `η_d = d + 1` (`d ≠ 8`). -/
theorem heavyBudget_eta_form (d : ℕ) :
    heavyBudget d = (d : ℚ) + 1 / 2 - (if d = 8 then (7 : ℚ) else (d : ℚ) + 1) / 36 := by
  unfold heavyBudget
  split_ifs with h
  · subst h; norm_num
  · ring

/-- Universal paired-complement heavy charge bound: for EVERY even `d ≥ 6` and EVERY even
residual degree `u ≤ d`, the average charge `(h(u) + h(d - u)) / 2` is at most `B(d)`. -/
theorem paired_complement_heavy_charge_le_B {d u : ℕ}
    (hd6 : 6 ≤ d) (hdeven : Even d) (hu : u ≤ d) (hueven : Even u) :
    (heavyCharge u + heavyCharge (d - u)) / 2 ≤ heavyBudget d := by
  have hcap : ∀ x : ℕ, heavyCharge x ≤ 12 := fun x => min_le_left _ _
  by_cases hd12 : 12 ≤ d
  · have hB12 : (12 : ℚ) ≤ heavyBudget d := by
      unfold heavyBudget
      have hdq : (12 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd12
      have hne : d ≠ 8 := by omega
      simp only [hne, ↓reduceIte]
      linarith
    have h1 := hcap u
    have h2 := hcap (d - u)
    linarith
  · have hd_cases : d = 6 ∨ d = 8 ∨ d = 10 := by
      rcases hdeven with ⟨k, rfl⟩
      omega
    rcases hd_cases with rfl | rfl | rfl
    · have hu_cases : u = 0 ∨ u = 2 ∨ u = 4 ∨ u = 6 := by
        rcases hueven with ⟨k, rfl⟩; omega
      rcases hu_cases with rfl | rfl | rfl | rfl <;>
        norm_num [heavyCharge, gammaBonus, heavyBudget]
    · have hu_cases : u = 0 ∨ u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8 := by
        rcases hueven with ⟨k, rfl⟩; omega
      rcases hu_cases with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [heavyCharge, gammaBonus, heavyBudget]
    · have hu_cases : u = 0 ∨ u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8 ∨ u = 10 := by
        rcases hueven with ⟨k, rfl⟩; omega
      rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [heavyCharge, gammaBonus, heavyBudget]

/-- First merger gain (Proposition `prop:plane-cut`, Merger 1):
merging `q ≥ 2` heavies with degrees `d_1, ..., d_q` spanning `a ≥ 3(q - 1)` internal labels
into a single heavy of degree `D = (∑ d_i) - 2a` yields RHS gain
`∑ B(d_i) - B(D) ≥ (70a + 17(q - 1) - 2) / 36 ≥ (227(q - 1) - 2) / 36 > 6(q - 1)`.
In particular, all `d_i = 8` bumps strictly help the gain. -/
theorem first_merger_gain {ι : Type*} (s : Finset ι) (d : ι → ℕ) (a : ℕ)
    (hq : 2 ≤ s.card) (ha : 3 * (s.card - 1) ≤ a) (hDa : 2 * a ≤ ∑ i ∈ s, d i) :
    let D := (∑ i ∈ s, d i) - 2 * a
    (70 * (a : ℚ) + 17 * ((s.card : ℚ) - 1) - 2) / 36 ≤ (∑ i ∈ s, heavyBudget (d i)) - heavyBudget D ∧
    (227 * ((s.card : ℚ) - 1) - 2) / 36 ≤ (70 * (a : ℚ) + 17 * ((s.card : ℚ) - 1) - 2) / 36 ∧
    6 * ((s.card : ℚ) - 1) < (227 * ((s.card : ℚ) - 1) - 2) / 36 := by
  dsimp only
  set q := s.card
  set S := ∑ i ∈ s, d i
  have hS_eq : ((S - 2 * a : ℕ) : ℚ) = (S : ℚ) - 2 * (a : ℚ) := by
    rw [Nat.cast_sub hDa]; push_cast; ring
  have hsum_B : ∑ i ∈ s, heavyBudget (d i) =
      (35 * (S : ℚ) + 17 * (q : ℚ) + ∑ i ∈ s, (if d i = 8 then (2 : ℚ) else 0)) / 36 := by
    unfold heavyBudget
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    simp only [S, q, Nat.cast_sum]
    ring
  have hbumps_nonneg : (0 : ℚ) ≤ ∑ i ∈ s, (if d i = 8 then (2 : ℚ) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hD_bump_le : (if S - 2 * a = 8 then (2 : ℚ) else 0) ≤ 2 := by
    split_ifs <;> norm_num
  have h1 : (70 * (a : ℚ) + 17 * ((q : ℚ) - 1) - 2) / 36 ≤
      (∑ i ∈ s, heavyBudget (d i)) - heavyBudget (S - 2 * a) := by
    rw [hsum_B]
    unfold heavyBudget
    rw [hS_eq]
    linarith
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have haq : 3 * ((q : ℚ) - 1) ≤ (a : ℚ) := by
    have hq1 : 1 ≤ q := by omega
    have := Nat.cast_le (α := ℚ).mpr ha
    push_cast [Nat.cast_sub hq1] at this
    linarith
  refine ⟨h1, by linarith, by linarith⟩

/-- Second merger gain (Proposition `prop:plane-cut`, Merger 2):
merging a light (degree 4, budget `L = 53/18`) and a heavy of degree `d` sharing `a` labels
(with `2a ≤ d + 4`) yields RHS gain `L + B(d) - B(d + 4 - 2a) ≥ L + (35(2a - 4) - 2)/36`.
- For `a = 2` (consecutive at the light): gain `= 53/18 ≥ 26/9 > 2` (cost `12 · 1/6 = 2`).
- For `a ≥ 3`: gain `≥ 29/6 > 2/3` (cost `12 · 1/18 = 2/3`). -/
theorem second_merger_gain {d a : ℕ} (hDa : 2 * a ≤ d + 4) :
    lightBudget + (35 * (2 * (a : ℚ) - 4) - 2) / 36 ≤
      lightBudget + heavyBudget d - heavyBudget (d + 4 - 2 * a) := by
  unfold heavyBudget
  have hcast : ((d + 4 - 2 * a : ℕ) : ℚ) = (d : ℚ) + 4 - 2 * (a : ℚ) := by
    rw [Nat.cast_sub hDa]; push_cast; ring
  rw [hcast]
  have hb1 : (0 : ℚ) ≤ (if d = 8 then (2 : ℚ) else 0) := by split_ifs <;> norm_num
  have hb2 : (if d + 4 - 2 * a = 8 then (2 : ℚ) else 0) ≤ 2 := by split_ifs <;> norm_num
  linarith

theorem second_merger_cases {d a : ℕ} (hDa : 2 * a ≤ d + 4) :
    (a = 2 →
      lightBudget + heavyBudget d - heavyBudget (d + 4 - 2 * a) = 53 / 18 ∧
      (2 : ℚ) < 26 / 9 ∧
      (26 / 9 : ℚ) ≤ lightBudget + (35 * (2 * (a : ℚ) - 4) - 2) / 36) ∧
    (3 ≤ a →
      (2 / 3 : ℚ) < 29 / 6 ∧
      (29 / 6 : ℚ) ≤ lightBudget + heavyBudget d - heavyBudget (d + 4 - 2 * a)) := by
  constructor
  · intro ha2
    subst ha2
    have hsub : d + 4 - 2 * 2 = d := by omega
    rw [hsub]
    unfold lightBudget
    norm_num
  · intro ha3
    have hbase := second_merger_gain hDa
    have haq : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    unfold lightBudget at hbase ⊢
    constructor
    · norm_num
    · linarith

/-- Monotonicity of `heavyBudget d ≥ heavyBudget 6 = 227/36` for all `d ≥ 6`. -/
theorem heavyBudget_ge_six {d : ℕ} (hd : 6 ≤ d) : (227 / 36 : ℚ) ≤ heavyBudget d := by
  unfold heavyBudget
  have hdq : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hb : (0 : ℚ) ≤ (if d = 8 then (2 : ℚ) else 0) := by split_ifs <;> norm_num
  linarith

/-- Order `p = 3` verification for BOTH the `D_{Z_E}` bound (`12 D_{Z_E} ≤ L l + ∑ B(d) - 41/6`)
and the combined `λ = 27/61` inequality (`34 D_U + 27 D_{Z_E} ≤ 13(m - 4)/2`) across all
three cases `l = 2, 1, 0`. -/
theorem order_three_all_bounds :
    -- Cut-law Proposition (eq:plane-cut) at p = 3:
    (12 * (2 / 18 : ℚ) ≤ 2 * lightBudget + heavyBudget 6 - 41 / 6) ∧
    (12 * (1 / 18 + 1 / 2 : ℚ) ≤ 1 * lightBudget + 2 * heavyBudget 6 - 41 / 6) ∧
    (12 * (1 : ℚ) ≤ 3 * heavyBudget 6 - 41 / 6) ∧
    -- Combined 34 D_U + 27 D_{Z_E} ≤ 13(m - 4)/2 at p = 3:
    (34 * (2 / 8 : ℚ) + 27 * (2 / 18) = 23 / 2 ∧ (23 / 2 : ℚ) ≤ 13 * (7 - 4) / 2) ∧
    (34 * (1 / 8 + 1 / 8 : ℚ) + 27 * (1 / 18 + 1 / 2) = 47 / 2 ∧ (47 / 2 : ℚ) ≤ 13 * (8 - 4) / 2) ∧
    (34 * (3 / 32 : ℚ) + 27 * 1 = 483 / 16 ∧ (483 / 16 : ℚ) ≤ 13 * (9 - 4) / 2) := by
  unfold lightBudget heavyBudget
  norm_num

/-- Uniform heavy excess term `u_d = (d/2 - 1)/16 + 2^(⌊d/4⌋ - d)` for even `d ≥ 6`. -/
def uniformHeavyTerm (d : ℕ) : ℚ :=
  ((d : ℚ) / 2 - 1) / 16 + (1 / 2 : ℚ) ^ (d - d / 4)

/-- For every even `d ≥ 6`, `u_d ≤ (d - 1)/32 - (1/64 if d = 8 else 0)`.
At `d = 6` this is exact (`5/32`), and at `d = 8` there is an exact saving of `1/64`
(`13/64 = 7/32 - 1/64`). -/
theorem uniformHeavyTerm_le {d : ℕ} (hd : 6 ≤ d) :
    uniformHeavyTerm d ≤ ((d : ℚ) - 1) / 32 - (if d = 8 then 1 / 64 else 0) := by
  unfold uniformHeavyTerm
  by_cases hd8 : d = 8
  · subst hd8; norm_num
  · simp only [hd8, ↓reduceIte, sub_zero]
    have hexp : 5 ≤ d - d / 4 := by omega
    have hpow : (1 / 2 : ℚ) ^ (d - d / 4) ≤ (1 / 2 : ℚ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    norm_num at hpow
    linarith

/-- Exact algebraic decomposition of `(12/λ) * (β(m - 4) - (1 - λ) D_U)` in terms of
`a = 7/3 - 1/λ` and verification at `λ = 27/61` (`a = 2/27`) that every coefficient
dominates `L`, `B(d)` (including the `d = 8` bonus), and `-41/6`. -/
theorem lambda_27_61_coefficient_domination :
    let lam : ℚ := 27 / 61
    let a : ℚ := 7 / 3 - 1 / lam
    a = 2 / 27 ∧
    -- Constant term:
    (12 / lam) * (-4 * mixBeta lam + (1 - lam) * (5 / 16)) = -7 + 9 * a / 4 ∧
    -7 + 9 * a / 4 = -41 / 6 ∧
    -- Light coefficient:
    (12 / lam) * (2 * mixBeta lam - (1 - lam) * (3 / 16)) = 3 - 3 * a / 4 ∧
    3 - 3 * a / 4 = lightBudget ∧
    -- Heavy coefficient for general d (without d = 8 saving):
    (∀ d : ℕ, (12 / lam) * (((d : ℚ) / 2) * mixBeta lam - (1 - lam) * (((d : ℚ) - 1) / 32)) =
      (d : ℚ) + 1 / 2 - 3 * ((d : ℚ) + 1) * a / 8) ∧
    -- Heavy coefficient dominates B(d) for ALL d ≥ 6 (including d = 8 with its 1/64 saving!):
    (∀ d : ℕ, 6 ≤ d →
      heavyBudget d ≤
        (12 / lam) * (((d : ℚ) / 2) * mixBeta lam - (1 - lam) * uniformHeavyTerm d)) := by
  dsimp only
  refine ⟨by norm_num, by unfold mixBeta; norm_num, by norm_num,
    by unfold mixBeta; norm_num, by unfold lightBudget; norm_num, ?_, ?_⟩
  · intro d; unfold mixBeta; ring
  · intro d hd
    have hu := uniformHeavyTerm_le hd
    have hcoeff_pos : (0 : ℚ) ≤ (12 / (27 / 61 : ℚ)) * (1 - 27 / 61) := by norm_num
    have h1 : (12 / (27 / 61 : ℚ)) *
        (((d : ℚ) / 2) * mixBeta (27 / 61) -
          (1 - 27 / 61) * (((d : ℚ) - 1) / 32 - (if d = 8 then 1 / 64 else 0))) ≤
      (12 / (27 / 61 : ℚ)) *
        (((d : ℚ) / 2) * mixBeta (27 / 61) - (1 - 27 / 61) * uniformHeavyTerm d) := by
      have : (1 - (27 / 61 : ℚ)) * uniformHeavyTerm d ≤
          (1 - (27 / 61 : ℚ)) * (((d : ℚ) - 1) / 32 - (if d = 8 then 1 / 64 else 0)) :=
        mul_le_mul_of_nonneg_left hu (by norm_num)
      have h12 : (0 : ℚ) ≤ 12 / (27 / 61 : ℚ) := by norm_num
      nlinarith
    have h2 : heavyBudget d ≤
        (12 / (27 / 61 : ℚ)) *
          (((d : ℚ) / 2) * mixBeta (27 / 61) -
            (1 - 27 / 61) * (((d : ℚ) - 1) / 32 - (if d = 8 then 1 / 64 else 0))) := by
      unfold heavyBudget mixBeta
      by_cases hd8 : d = 8
      · subst hd8; norm_num
      · simp only [hd8, ↓reduceIte, add_zero, sub_zero]
        linarith
    exact le_trans h2 h1

/-- Full `p ≥ 4` assembly theorem at `λ = 27/61`:
combining the uniform quotient bound `D_U ≤ -5/16 + 3l/16 + ∑ u_{d_v}` and the cut-law
bound `12 D_{Z_E} ≤ L l + ∑ B(d_v) - 41/6` proves `D_{F_{27/61}} ≤ β (m - 4)`. -/
theorem planar_87_61_full_assembly {ι : Type*} (heavies : Finset ι) (d : ι → ℕ)
    (hd : ∀ v ∈ heavies, 6 ≤ d v) (l : ℕ) (D_U D_Z : ℚ)
    (hU : D_U ≤ -5 / 16 + 3 * (l : ℚ) / 16 + ∑ v ∈ heavies, uniformHeavyTerm (d v))
    (hZ : 12 * D_Z ≤ lightBudget * (l : ℚ) + (∑ v ∈ heavies, heavyBudget (d v)) - 41 / 6) :
    let lam : ℚ := 27 / 61
    let m : ℚ := 2 * (l : ℚ) + (∑ v ∈ heavies, (d v : ℚ)) / 2
    (1 - lam) * D_U + lam * D_Z ≤ mixBeta lam * (m - 4) := by
  dsimp only
  set lam : ℚ := 27 / 61
  set m : ℚ := 2 * (l : ℚ) + (∑ v ∈ heavies, (d v : ℚ)) / 2
  have hdom := lambda_27_61_coefficient_domination.2.2.2.2.2.2
  have hsum_dom : ∑ v ∈ heavies, heavyBudget (d v) ≤
      ∑ v ∈ heavies,
        (12 / lam) * (((d v : ℚ) / 2) * mixBeta lam - (1 - lam) * uniformHeavyTerm (d v)) :=
    Finset.sum_le_sum fun v hv => hdom (d v) (hd v hv)
  have hsum_expand :
      ∑ v ∈ heavies,
        (12 / lam) * (((d v : ℚ) / 2) * mixBeta lam - (1 - lam) * uniformHeavyTerm (d v)) =
      (12 / lam) *
        (((∑ v ∈ heavies, (d v : ℚ)) / 2) * mixBeta lam -
          (1 - lam) * ∑ v ∈ heavies, uniformHeavyTerm (d v)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.mul_sum]
  rw [hsum_expand] at hsum_dom
  have hU' : (12 / lam) * (1 - lam) * D_U ≤
      (12 / lam) * (1 - lam) * (-5 / 16 + 3 * (l : ℚ) / 16 +
        ∑ v ∈ heavies, uniformHeavyTerm (d v)) :=
    mul_le_mul_of_nonneg_left hU (by norm_num [lam])
  have hkey : 12 * D_Z + (12 / lam) * (1 - lam) * D_U ≤ (12 / lam) * (mixBeta lam * (m - 4)) := by
    have hL : lightBudget = (12 / lam) * (2 * mixBeta lam - (1 - lam) * (3 / 16)) := by
      unfold lightBudget mixBeta; norm_num [lam]
    have hC : (41 / 6 : ℚ) = -(12 / lam) * (-4 * mixBeta lam + (1 - lam) * (5 / 16)) := by
      unfold mixBeta; norm_num [lam]
    have hcomb : lightBudget * (l : ℚ) +
        (12 / lam) * (((∑ v ∈ heavies, (d v : ℚ)) / 2) * mixBeta lam -
          (1 - lam) * ∑ v ∈ heavies, uniformHeavyTerm (d v)) - 41 / 6 +
        (12 / lam) * (1 - lam) * (-5 / 16 + 3 * (l : ℚ) / 16 +
          ∑ v ∈ heavies, uniformHeavyTerm (d v)) =
        (12 / lam) * (mixBeta lam * (m - 4)) := by
      rw [hL, hC]
      simp only [m]
      ring
    linarith
  have hfac : (12 / lam) * ((1 - lam) * D_U + lam * D_Z) =
      12 * D_Z + (12 / lam) * (1 - lam) * D_U := by
    norm_num [lam]; ring
  rw [← hfac] at hkey
  exact le_of_mul_le_mul_left hkey (by norm_num [lam])

/-! ### Section 4: Sharp Arbitrary-Cut-Law Ceilings on `T_p` -/

/-- Exact cut-law excess `D_Z = (p - 1) / 2` on the `p`-part tripled-cycle quotient of `T_p`. -/
def Tp_D_Z (p : ℕ) : ℚ := ((p : ℚ) - 1) / 2

/-- Exact uniform excess `D_U = p/8 - 1/2 + (1/2) (3/4)^p` on the `p`-part quotient of `T_p`. -/
def Tp_D_U (p : ℕ) : ℚ := (p : ℚ) / 8 - 1 / 2 + (1 / 2) * (3 / 4 : ℚ) ^ p

/-- Rooted test excess `E_p(λ) = D_{F_λ}(T_p) - β(λ) · (3p)` on `T_p`. -/
def Tp_rootedExcess (p : ℕ) (lam : ℚ) : ℚ :=
  (1 - lam) * Tp_D_U p + lam * Tp_D_Z p - mixBeta lam * (3 * (p : ℚ))

/-- Full test excess `D_{F_λ}(T_p) - β(λ) · (3p - 4)` on `T_p`. -/
def Tp_fullExcess (p : ℕ) (lam : ℚ) : ℚ :=
  (1 - lam) * Tp_D_U p + lam * Tp_D_Z p - mixBeta lam * (3 * (p : ℚ) - 4)

/-- Exact closed form of the rooted excess on `T_p`:
`E_p(λ) = p(2λ - 1)/4 - 1/2 + (1 - λ)(3/4)^p / 2`. -/
theorem Tp_rootedExcess_closed_form (p : ℕ) (lam : ℚ) :
    Tp_rootedExcess p lam =
      (p : ℚ) * (2 * lam - 1) / 4 - 1 / 2 + (1 - lam) * (3 / 4 : ℚ) ^ p / 2 := by
  unfold Tp_rootedExcess Tp_D_U Tp_D_Z mixBeta
  ring

/-- Relation between full excess and rooted excess on `T_p`. -/
theorem Tp_fullExcess_eq_rooted_add (p : ℕ) (lam : ℚ) :
    Tp_fullExcess p lam = Tp_rootedExcess p lam + 4 * mixBeta lam := by
  unfold Tp_fullExcess Tp_rootedExcess
  ring

/-- Sharp rooted-test ceiling `λ ≤ 1/2` (ratio ceiling `17/12`) on `T_p`:
- Whenever `1/2 < λ ≤ 1`, there exists `p ≥ 3` with `E_p(λ) > 0` (the rooted test fails).
- Whenever `0 ≤ λ ≤ 1/2`, `E_p(λ) < 0` for all `p ≥ 3`.
- At `λ = 1/2`, `2 - mixZ (1/2) = 17/12`. -/
theorem Tp_rooted_ceiling :
    (∀ lam : ℚ, 1 / 2 < lam → lam ≤ 1 → ∃ p : ℕ, 3 ≤ p ∧ 0 < Tp_rootedExcess p lam) ∧
    (∀ lam : ℚ, 0 ≤ lam → lam ≤ 1 / 2 → ∀ p : ℕ, 3 ≤ p → Tp_rootedExcess p lam < 0) ∧
    2 - mixZ (1 / 2) = 17 / 12 := by
  refine ⟨?_, ?_, by unfold mixZ; norm_num⟩
  · intro lam hgt hle
    have hpos : (0 : ℚ) < 2 * lam - 1 := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2 * lam - 1))
    refine ⟨max N 3, le_max_right _ _, ?_⟩
    rw [Tp_rootedExcess_closed_form]
    have hNle : (N : ℚ) ≤ ((max N 3 : ℕ) : ℚ) := by exact_mod_cast le_max_left N 3
    have h1 : 2 / (2 * lam - 1) < ((max N 3 : ℕ) : ℚ) := lt_of_lt_of_le hN hNle
    have h2 : 2 < ((max N 3 : ℕ) : ℚ) * (2 * lam - 1) := (div_lt_iff₀ hpos).mp h1
    have hpow_nonneg : (0 : ℚ) ≤ (1 - lam) * (3 / 4 : ℚ) ^ (max N 3) / 2 := by
      have : (0 : ℚ) ≤ 1 - lam := by linarith
      positivity
    linarith
  · intro lam h0 hhalf p hp
    rw [Tp_rootedExcess_closed_form]
    have hpow : (3 / 4 : ℚ) ^ p ≤ (3 / 4 : ℚ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
    have h1 : (p : ℚ) * (2 * lam - 1) / 4 ≤ 0 := by
      have : 2 * lam - 1 ≤ 0 := by linarith
      have hp0 : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
      nlinarith
    have h2 : (1 - lam) * (3 / 4 : ℚ) ^ p / 2 ≤ 1 * (3 / 4 : ℚ) ^ 3 / 2 := by
      have h1l : 1 - lam ≤ 1 := by linarith
      have hpow0 : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ p := by positivity
      nlinarith
    norm_num at h2
    linarith

/-- Explicit rooted-test failures at `T_3` (`λ = 1`), `T_4` (`λ = 3/4`), and `T_10` (`λ = 3/5`). -/
theorem Tp_explicit_failures :
    Tp_rootedExcess 3 1 = 1 / 4 ∧
    0 < Tp_rootedExcess 3 1 ∧
    Tp_rootedExcess 4 (3 / 4) = 81 / 2048 ∧
    0 < Tp_rootedExcess 4 (3 / 4) ∧
    0 < Tp_rootedExcess 10 (3 / 5) := by
  unfold Tp_rootedExcess Tp_D_U Tp_D_Z mixBeta
  norm_num

/-- Exact full-test threshold on `T_p`:
- At `p = 3`: `D_U = 11/128`, `D_Z = 1`, and `Tp_fullExcess 3 lam ≤ 0 ↔ lam ≤ 207/431`.
- At `λ = 207/431`: `Tp_fullExcess p (207/431) ≤ 0` for ALL `p ≥ 3` (with equality at `p = 3`),
  and `2 - mixZ (207/431) = 612/431`. -/
theorem Tp_full_test_threshold :
    Tp_D_U 3 = 11 / 128 ∧
    Tp_D_Z 3 = 1 ∧
    (∀ lam : ℚ, Tp_fullExcess 3 lam ≤ 0 ↔ lam ≤ 207 / 431) ∧
    (∀ p : ℕ, 3 ≤ p → Tp_fullExcess p (207 / 431) ≤ 0) ∧
    2 - mixZ (207 / 431) = 612 / 431 := by
  refine ⟨by unfold Tp_D_U; norm_num, by unfold Tp_D_Z; norm_num, ?_, ?_,
    by unfold mixZ; norm_num⟩
  · intro lam
    unfold Tp_fullExcess Tp_D_U Tp_D_Z mixBeta
    constructor <;> intro h <;> linarith
  · intro p hp
    rw [Tp_fullExcess_eq_rooted_add, Tp_rootedExcess_closed_form]
    have hpow : (3 / 4 : ℚ) ^ p ≤ (3 / 4 : ℚ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
    have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    unfold mixBeta
    norm_num at hpow ⊢
    nlinarith

/-- Exact analytic-`U` ceiling `λ ≤ 7/15` (`64/45`):
using the analytic uniform bound `D_U^{an}(p) = 5p/32 - 5/16` (from `p` heavies of degree `6`
with `u_6 = 5/32`), the asymptotic slope bound holds iff `λ ≤ 7/15` (`2 - z = 64/45`), and
every `λ > 7/15` violates the analytic-`U` inequality for sufficiently large `p`. -/
def Tp_D_U_analytic (p : ℕ) : ℚ := 5 * (p : ℚ) / 32 - 5 / 16

theorem Tp_analytic_U_ceiling :
    (∀ lam : ℚ, (1 - lam) * (5 / 32 : ℚ) + lam * (1 / 2) ≤ mixBeta lam * 3 ↔ lam ≤ 7 / 15) ∧
    (∀ lam : ℚ, 7 / 15 < lam → ∃ p : ℕ, 3 ≤ p ∧
      mixBeta lam * (3 * (p : ℚ)) < (1 - lam) * Tp_D_U_analytic p + lam * Tp_D_Z p) ∧
    mixZ (7 / 15) = 26 / 45 ∧
    2 - mixZ (7 / 15) = 64 / 45 := by
  refine ⟨?_, ?_, by unfold mixZ; norm_num, by unfold mixZ; norm_num⟩
  · intro lam
    unfold mixBeta
    constructor <;> intro h <;> linarith
  · intro lam hgt
    have hslope : (0 : ℚ) < (15 * lam - 7) / 32 := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (((5 + 3 * lam) / 16) / ((15 * lam - 7) / 32))
    refine ⟨max N 3, le_max_right _ _, ?_⟩
    have hNle : (N : ℚ) ≤ ((max N 3 : ℕ) : ℚ) := by exact_mod_cast le_max_left N 3
    have h1 : ((5 + 3 * lam) / 16) / ((15 * lam - 7) / 32) < ((max N 3 : ℕ) : ℚ) :=
      lt_of_lt_of_le hN hNle
    have h2 : (5 + 3 * lam) / 16 < ((max N 3 : ℕ) : ℚ) * ((15 * lam - 7) / 32) :=
      (div_lt_iff₀ hslope).mp h1
    have hdiff : (1 - lam) * Tp_D_U_analytic (max N 3) + lam * Tp_D_Z (max N 3) -
        mixBeta lam * (3 * ((max N 3 : ℕ) : ℚ)) =
      ((max N 3 : ℕ) : ℚ) * ((15 * lam - 7) / 32) - (5 + 3 * lam) / 16 := by
      unfold Tp_D_U_analytic Tp_D_Z mixBeta; ring
    linarith

/-- Octahedra `4/3` bound (`λ = 1`, `β = 1/12`, `D_{Z_E} = l/18 ≤ (2p - 4)/12 ≤ (m - 4)/12`)
and the strict planar ratio hierarchy `4/3 < 17/12 < 612/431 < 64/45 < 87/61 < 10/7`. -/
theorem octahedron_four_thirds_and_planar_hierarchy :
    (mixZ 1 = 2 / 3 ∧ mixBeta 1 = 1 / 12 ∧ 2 - mixZ 1 = 4 / 3) ∧
    (∀ p l : ℕ, 3 ≤ p → l ≤ p → ((l : ℚ) / 18 ≤ (2 * (p : ℚ) - 4) / 12)) ∧
    ((4 / 3 : ℚ) < 17 / 12 ∧
     (17 / 12 : ℚ) < 612 / 431 ∧
     (612 / 431 : ℚ) < 64 / 45 ∧
     (64 / 45 : ℚ) < 87 / 61 ∧
     (87 / 61 : ℚ) < 10 / 7) := by
  refine ⟨by unfold mixZ mixBeta; norm_num, ?_, by norm_num⟩
  intro p l hp hlp
  have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hlpq : (l : ℚ) ≤ (p : ℚ) := by exact_mod_cast hlp
  linarith

end HalfIntegralTSP.PlanarEightySevenSixtyFirsts
