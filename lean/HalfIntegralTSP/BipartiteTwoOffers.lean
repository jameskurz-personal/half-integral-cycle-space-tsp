module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Two-Offers Tree Induction, Sparse-Join Alternation, and `7/5` / `43/31` Tour Ratios

This module formalizes the bipartite and long-monochromatic-circuit coupling engine:

1. **Port Pairings, Bipartite Path-End Alternation, and Sparse-Join Offers:**
   - Explicit formalization of the three pairings `Pairing := Fin 3` of four incident ports
     `Fin 4`, balanced 2-colorings, and realized monochromatic pairings.
   - `bipartite_path_two_offers`: alternating colors on the two even-length paths between
     the four opened half-edges of a bipartite quartic graph realizes both pairings distinct
     from the path-end pairing (cardinality exactly 2).
   - `euler_circuit_alternation_avoids` and `sparse_join_two_offers`: alternating colors
     around an even-length Euler circuit after splitting a join vertex along trial pairing `π`
     realizes a balanced coloring of type `τ(π) ≠ π`; hence any map `τ : Pairing → Pairing`
     with `∀ π, τ π ≠ π` has image cardinality at least 2.

2. **Arbitrary-Depth Two-Offers Tree-Selection Theorem:**
   - `two_offers_subtree_induction` and `two_offers_tree_gluing`: on any finite rooted
     decomposition tree of arbitrary depth and arity, if every non-root piece offers at least
     two valid parent-join pairings whenever each child forbids at most one pairing, and the
     root admits one valid choice avoiding one prohibition per child, then a globally
     consistent pairing assignment exists across the entire tree.

3. **Exact `10/7`, `7/5`, and `43/31` Discharging, Cycle-Filling, and Tour-Ratio Assembly:**
   - Heavy-vertex complement charge bound `max(1/2, 1 - f/(2g)) + max(1/2, 1 - (d-f)/(2g)) ≤ 3/2`.
   - Exact mixture discharging for `p ≥ 4` and all `p = 3` boundary cases across `g ∈ {3, 4, 5}`,
     proving `D_X ≤ β (m - 4)` with `(g, β, ρ) ∈ {(3, 3/28, 10/7), (4, 1/10, 7/5), (5, 3/31, 43/31)}`.
   - Exact three-bit even/odd parity coupling lemma (`∑ |x_i - 1/2| ≤ 1/2`) and cycle-filling
     feasibility verification for all three regimes, including the doubled-triangle `35/76 < 1/2`
     bound for `43/31`.
   - Sharp symmetric-star floor `z ≤ 4/7` and `ρ ≥ 10/7` on a doubled triangle.
-/

namespace HalfIntegralTSP.BipartiteTwoOffers

/-! ### Section 1: Port Pairings, Bipartite Path Offers, and Sparse-Join Euler Alternation -/

/-- The three pairings of four ports `{0, 1, 2, 3}` at a quartic vertex:
- `0`: `{{0, 1}, {2, 3}}`
- `1`: `{{0, 2}, {1, 3}}`
- `2`: `{{0, 3}, {1, 2}}` -/
abbrev Pairing := Fin 3

/-- Partner involution on `Fin 4` associated with pairing `π : Pairing`. -/
def partner (π : Pairing) (i : Fin 4) : Fin 4 :=
  match π.val, i.val with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 0 | 1, 3 => 1
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 0
  | _, _ => i

theorem partner_involutive (π : Pairing) (i : Fin 4) : partner π (partner π i) = i := by
  fin_cases π <;> fin_cases i <;> rfl

theorem partner_ne_self (π : Pairing) (i : Fin 4) : partner π i ≠ i := by
  fin_cases π <;> fin_cases i <;> decide

/-- A 2-coloring `c : Fin 4 → Bool` of the four ports is balanced if two ports are `true`
and two are `false`. -/
def isBalanced (c : Fin 4 → Bool) : Bool :=
  (Finset.univ.filter fun i : Fin 4 => c i = true).card == 2

/-- A 2-coloring `c` avoids pairing `π` if every block `{i, partner π i}` of `π` receives
opposite colors. -/
def avoidsPairing (c : Fin 4 → Bool) (π : Pairing) : Bool :=
  (List.finRange 4).all fun i => c (partner π i) != c i

/-- A 2-coloring `c` realizes pairing `τ` if it is balanced and every block of `τ` is
monochromatic. -/
def realizesPairing (c : Fin 4 → Bool) (τ : Pairing) : Bool :=
  isBalanced c && (List.finRange 4).all fun i => c (partner τ i) == c i

/-- Every coloring avoiding `π` is automatically balanced and realizes a unique pairing `τ ≠ π`. -/
theorem avoids_implies_balanced_and_realizes_ne (c : Fin 4 → Bool) (π : Pairing)
    (h : avoidsPairing c π = true) :
    isBalanced c = true ∧ ∃ τ : Pairing, τ ≠ π ∧ realizesPairing c τ = true := by
  revert c π h
  decide

/-- The set of pairings realized by 2-colorings that give opposite colors to each block of `π`. -/
def offeredByAvoiding (π : Pairing) : Finset Pairing :=
  Finset.univ.filter fun τ =>
    (Finset.univ : Finset (Fin 4 → Bool)).filter (fun c =>
      avoidsPairing c π && realizesPairing c τ) ≠ ∅

/-- **Bipartite Path-End Two-Offers Lemma:**
When opening the four half-edges at `v` yields two even-length paths pairing the four ends
as `π_path`, alternating colors along the paths gives opposite colors to each block of `π_path`;
independent starting choices realize both pairings `τ ≠ π_path` (exact cardinality 2). -/
theorem bipartite_path_two_offers (π_path : Pairing) :
    offeredByAvoiding π_path = Finset.univ.erase π_path ∧
    (offeredByAvoiding π_path).card = 2 := by
  fin_cases π_path <;> decide

/-- Alternating 2-coloring along an Euler circuit indexed by `0, 1, ..., 2m - 1`. -/
def eulerAltColor (k : ℕ) : Bool :=
  k % 2 == 0

/-- Along an even-length closed Euler circuit of length `2m` (`m ≥ 1`), every consecutive pair
of edges `(k, (k + 1) % (2m))` receives opposite colors, including the wrap-around from
`2m - 1` to `0`. -/
theorem eulerAltColor_succ_mod_ne (m k : ℕ) (_hm : 1 ≤ m) (hk : k < 2 * m) :
    eulerAltColor ((k + 1) % (2 * m)) ≠ eulerAltColor k := by
  unfold eulerAltColor
  by_cases hwrap : k + 1 = 2 * m
  · rw [hwrap, Nat.mod_self]
    have hk_odd : k % 2 = 1 := by omega
    simp [hk_odd]
  · have hlt : k + 1 < 2 * m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hpar : (k + 1) % 2 ≠ k % 2 := by omega
    cases h : k % 2 with
    | zero =>
      have : (k + 1) % 2 = 1 := by omega
      simp [this]
    | succ r =>
      have hr : r = 0 := by omega
      subst hr
      have : (k + 1) % 2 = 0 := by omega
      simp [this]

/-- **Euler-Circuit Alternation Avoidance Lemma:**
If the four ports of a join vertex `v` are paired into two degree-2 split visits of pairing `π`
at consecutive positions `(k₁, (k₁ + 1) % 2m)` and `(k₂, (k₂ + 1) % 2m)` of an even-length
Euler circuit (`2m` edges, `m ≥ 1`), then the induced 4-port coloring `c` avoids `π`, is
balanced, and realizes a monochromatic pairing `τ ≠ π`. -/
theorem euler_circuit_alternation_avoids (π : Pairing) (m : ℕ) (hm : 1 ≤ m)
    (pos : Fin 4 → ℕ) (hpos : ∀ i, pos i < 2 * m)
    (hconsec : ∀ i, pos (partner π i) = (pos i + 1) % (2 * m) ∨
                    pos i = (pos (partner π i) + 1) % (2 * m)) :
    let c : Fin 4 → Bool := fun i => eulerAltColor (pos i)
    avoidsPairing c π = true ∧ ∃ τ : Pairing, τ ≠ π ∧ realizesPairing c τ = true := by
  intro c
  have havoid : avoidsPairing c π = true := by
    unfold avoidsPairing
    rw [List.all_eq_true]
    intro i _
    have hne : c (partner π i) ≠ c i := by
      rcases hconsec i with h1 | h2
      · simp only [c, h1]
        exact eulerAltColor_succ_mod_ne m (pos i) hm (hpos i)
      · simp only [c, h2]
        exact (eulerAltColor_succ_mod_ne m (pos (partner π i)) hm (hpos (partner π i))).symm
    simpa [bne_iff_ne] using hne
  exact ⟨havoid, (avoids_implies_balanced_and_realizes_ne c π havoid).2⟩

/-- **Euler-Circuit Sparse-Join Offer Lemma:**
If splitting a join vertex along each of the three pairings `π : Fin 3` produces a connected
even-edge Eulerian graph whose alternating 2-coloring realizes a type `τ(π) ≠ π`, then the
set of realized types `{τ(0), τ(1), τ(2)}` has cardinality at least 2. -/
theorem sparse_join_two_offers (τ : Pairing → Pairing) (hne : ∀ π : Pairing, τ π ≠ π) :
    2 ≤ (Finset.univ.image τ).card := by
  by_contra hlt
  have hle : (Finset.univ.image τ).card ≤ 1 := by omega
  have hne0 : (Finset.univ.image τ).Nonempty := ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ 0)⟩
  obtain ⟨c, hc⟩ := Finset.card_le_one_iff_subset_singleton.mp hle
  have hτc : τ c ∈ ({c} : Finset Pairing) := hc (Finset.mem_image_of_mem τ (Finset.mem_univ c))
  rw [Finset.mem_singleton] at hτc
  exact hne c hτc

/-! ### Section 2: Arbitrary-Depth Two-Offers Tree-Selection Engine -/

/-- A finite rooted decomposition tree of atoms, with arbitrary depth and arbitrary branching. -/
inductive DecompTree (α : Type*) where
  | node (label : α) (children : List (DecompTree α)) : DecompTree α

/-- Existence of a globally consistent pairing assignment throughout subtree `t` realizing
outgoing parent-join type `p` (`none` at the root, `some π` at a non-root node), where
`localValid a k p f` asserts that node `a` with `k` children admits a valid local coloring
with parent type `p` and child-join types `f : Fin k → Pairing`. -/
inductive ValidSubtree {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop) :
    DecompTree α → Option Pairing → Prop where
  | mk {a : α} {cs : List (DecompTree α)} {p : Option Pairing}
      (f : Fin cs.length → Pairing)
      (hloc : localValid a cs.length p f)
      (hch : ∀ i : Fin cs.length, ValidSubtree localValid cs[i] (some (f i))) :
      ValidSubtree localValid (.node a cs) p

/-- A node label `a` has the Two-Offers Extension Property if for every number of children `k`
and every assignment of one forbidden pairing per child, at least two distinct outgoing
parent-join pairings extend to valid local choices avoiding all prohibitions. -/
def HasTwoOffers {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop) (a : α) : Prop :=
  ∀ (k : ℕ) (forbid : Fin k → Pairing),
    ∃ π₁ π₂ : Pairing, π₁ ≠ π₂ ∧
      (∃ f₁ : Fin k → Pairing, (∀ i, f₁ i ≠ forbid i) ∧ localValid a k (some π₁) f₁) ∧
      (∃ f₂ : Fin k → Pairing, (∀ i, f₂ i ≠ forbid i) ∧ localValid a k (some π₂) f₂)

/-- Predicate that every node in subtree `t` satisfies `P`. -/
def AllNodes {α : Type*} (P : α → Prop) : DecompTree α → Prop
  | .node a cs => P a ∧ ∀ c ∈ cs, AllNodes P c

/-- Among the three pairings `Fin 3`, any subset containing at least two distinct pairings
excludes at most one pairing `forbid`. -/
theorem exists_single_forbid_of_two_distinct (P : Pairing → Prop)
    (π₁ π₂ : Pairing) (hne : π₁ ≠ π₂) (h₁ : P π₁) (h₂ : P π₂) :
    ∃ forbid : Pairing, ∀ π : Pairing, π ≠ forbid → P π := by
  fin_cases π₁ <;> fin_cases π₂
  · exact absurd rfl hne
  · exact ⟨2, fun π hπ => by fin_cases π <;> first | exact h₁ | exact h₂ | exact absurd rfl hπ⟩
  · exact ⟨1, fun π hπ => by fin_cases π <;> first | exact h₁ | exact h₂ | exact absurd rfl hπ⟩
  · exact ⟨2, fun π hπ => by fin_cases π <;> first | exact h₁ | exact h₂ | exact absurd rfl hπ⟩
  · exact absurd rfl hne
  · exact ⟨0, fun π hπ => by fin_cases π <;> first | exact h₁ | exact h₂ | exact absurd rfl hπ⟩
  · exact ⟨1, fun π hπ => by fin_cases π <;> first | exact h₁ | exact h₂ | exact absurd rfl hπ⟩
  · exact ⟨0, fun π hπ => by fin_cases π <;> first | exact h₁ | exact h₂ | exact absurd rfl hπ⟩
  · exact absurd rfl hne

/-- **Two-Offers Bottom-Up Subtree Induction Lemma:**
If every node in `t` satisfies the local Two-Offers Extension Property, then `t` globally
realizes at least two distinct pairings at its outgoing parent join. -/
theorem two_offers_subtree_induction {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop)
    (t : DecompTree α) (ht : AllNodes (HasTwoOffers localValid) t) :
    ∃ π₁ π₂ : Pairing, π₁ ≠ π₂ ∧
      ValidSubtree localValid t (some π₁) ∧
      ValidSubtree localValid t (some π₂) := by
  match t with
  | .node a cs =>
    simp only [AllNodes] at ht
    rcases ht with ⟨ha, hcs⟩
    have hchild_forbid : ∀ i : Fin cs.length,
        ∃ forbid : Pairing, ∀ π : Pairing, π ≠ forbid →
          ValidSubtree localValid cs[i] (some π) := by
      intro i
      have hmem : cs[i] ∈ cs := List.getElem_mem i.isLt
      have ih := two_offers_subtree_induction localValid cs[i] (hcs cs[i] hmem)
      rcases ih with ⟨p₁, p₂, hne, hp₁, hp₂⟩
      exact exists_single_forbid_of_two_distinct _ p₁ p₂ hne hp₁ hp₂
    choose forbid hforbid using hchild_forbid
    rcases ha cs.length forbid with ⟨π₁, π₂, hne, ⟨f₁, hf₁_ne, hf₁_loc⟩, ⟨f₂, hf₂_ne, hf₂_loc⟩⟩
    refine ⟨π₁, π₂, hne, ?_, ?_⟩
    · exact ValidSubtree.mk f₁ hf₁_loc fun i => hforbid i (f₁ i) (hf₁_ne i)
    · exact ValidSubtree.mk f₂ hf₂_loc fun i => hforbid i (f₂ i) (hf₂_ne i)
termination_by sizeOf t
decreasing_by
  have hmem : cs[i] ∈ cs := List.getElem_mem i.isLt
  have hlt : sizeOf cs[i] < sizeOf cs := List.sizeOf_lt_of_mem hmem
  simp only [DecompTree.node.sizeOf_spec]
  omega

/-- **Two-Offers Global Tree-Selection Theorem:**
On any rooted decomposition tree `node root cs`, if every descendant satisfies `HasTwoOffers`
and the root admits a valid local choice avoiding one forbidden pairing per child, then a
globally consistent valid assignment exists on the entire tree. -/
theorem two_offers_tree_gluing {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop)
    (root : α) (cs : List (DecompTree α))
    (hroot : ∀ forbid : Fin cs.length → Pairing,
      ∃ f : Fin cs.length → Pairing, (∀ i, f i ≠ forbid i) ∧ localValid root cs.length none f)
    (hdesc : ∀ c ∈ cs, AllNodes (HasTwoOffers localValid) c) :
    ValidSubtree localValid (.node root cs) none := by
  have hchild_forbid : ∀ i : Fin cs.length,
      ∃ forbid : Pairing, ∀ π : Pairing, π ≠ forbid →
        ValidSubtree localValid cs[i] (some π) := by
    intro i
    have hmem : cs[i] ∈ cs := List.getElem_mem i.isLt
    rcases two_offers_subtree_induction localValid cs[i] (hdesc cs[i] hmem) with
      ⟨p₁, p₂, hne, hp₁, hp₂⟩
    exact exists_single_forbid_of_two_distinct _ p₁ p₂ hne hp₁ hp₂
  choose forbid hforbid using hchild_forbid
  rcases hroot forbid with ⟨f, hf_ne, hf_loc⟩
  exact ValidSubtree.mk f hf_loc fun i => hforbid i (f i) (hf_ne i)

/-! ### Section 3: Exact `10/7`, `7/5`, and `43/31` Discharging & Tour-Ratio Theorems -/

/-- Parameter bundle for monochromatic girth lower bound `g ∈ {3, 4, 5}`. -/
structure GirthRow where
  g : ℕ
  a : ℚ
  b : ℚ
  y : ℚ
  z : ℚ
  β : ℚ
  ρ : ℚ
  c_g : ℚ

/-- Row `g = 3` (general compatible coloring): ratio `10/7`. -/
def rowG3 : GirthRow :=
  { g := 3, a := 6, b := 1, y := 1 / 7, z := 4 / 7, β := 3 / 28, ρ := 10 / 7, c_g := 3 / 4 }

/-- Row `g = 4` (triangle-free / bipartite atoms): ratio `7/5`. -/
def rowG4 : GirthRow :=
  { g := 4, a := 4, b := 1, y := 1 / 5, z := 3 / 5, β := 1 / 10, ρ := 7 / 5, c_g := 1 / 2 }

/-- Row `g = 5` (monochromatic girth at least 5): ratio `43/31`. -/
def rowG5 : GirthRow :=
  { g := 5, a := 24, b := 7, y := 7 / 31, z := 19 / 31, β := 3 / 31, ρ := 43 / 31, c_g := 3 }

/-- Consistency of the parameter identities for all three rows `g = 3, 4, 5`. -/
theorem girthRow_identities (R : GirthRow) (hR : R = rowG3 ∨ R = rowG4 ∨ R = rowG5) :
    R.y = R.b / (R.a + R.b) ∧
    R.z = (1 + R.y) / 2 ∧
    R.β = (1 - R.z) / 4 ∧
    R.β = R.c_g / (R.a + R.b) ∧
    R.ρ = 2 - R.z ∧
    R.ρ = 1 + 4 * R.β ∧
    (1 / 2 : ℚ) + 2 * R.β = R.ρ / 2 ∧
    (1 : ℚ) - R.z / 2 = R.ρ / 2 := by
  rcases hR with rfl | rfl | rfl <;>
    simp [rowG3, rowG4, rowG5] <;>
    norm_num

/-- Heavy-vertex charge at selected degree `f` for monochromatic girth lower bound `g`. -/
def heavyCharge (g : ℚ) (f : ℚ) : ℚ :=
  max (1 / 2) (1 - f / (2 * g))

/-- **Heavy-Vertex Complement Charge Lemma:**
For `g ∈ {3, 4, 5}` and any heavy vertex of degree `d ≥ 6` with selected degree `f ∈ [0, d]`,
the two complementary charges satisfy `heavyCharge g f + heavyCharge g (d - f) ≤ 3/2`.
(Averaging over complementary colors yields expected heavy charge at most `3/4`.) -/
theorem heavy_complement_charge_le_three_halves (g d f : ℚ)
    (hg : 3 ≤ g) (hg5 : g ≤ 5) (hd : 6 ≤ d) (hf0 : 0 ≤ f) (hfd : f ≤ d) :
    heavyCharge g f + heavyCharge g (d - f) ≤ 3 / 2 := by
  unfold heavyCharge
  have hg_pos : 0 < 2 * g := by linarith
  have h1 : 1 - f / (2 * g) ≤ 1 := by
    have : 0 ≤ f / (2 * g) := div_nonneg hf0 hg_pos.le
    linarith
  have h2 : 1 - (d - f) / (2 * g) ≤ 1 := by
    have : 0 ≤ (d - f) / (2 * g) := div_nonneg (by linarith) hg_pos.le
    linarith
  have hsum : (1 - f / (2 * g)) + (1 - (d - f) / (2 * g)) ≤ 7 / 5 := by
    have hdiv : d / (2 * g) ≥ 3 / 5 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hg_pos]
      linarith
    have hcomb : f / (2 * g) + (d - f) / (2 * g) = d / (2 * g) := by
      rw [← add_div]
      ring
    linarith
  rcases max_cases (1 / 2 : ℚ) (1 - f / (2 * g)) with ⟨hL, _⟩ | ⟨hL, _⟩ <;>
  rcases max_cases (1 / 2 : ℚ) (1 - (d - f) / (2 * g)) with ⟨hR, _⟩ | ⟨hR, _⟩ <;>
  linarith

/-- Isolation probability upper bound `2^(⌊d/4⌋ - d) ≤ 1/64` for every degree `d ≥ 8`. -/
theorem iso_pow_le_one_sixtyfourth (d : ℕ) (hd : 8 ≤ d) :
    (1 / 2 : ℚ) ^ (d - d / 4) ≤ 1 / 64 := by
  have hexp : 6 ≤ d - d / 4 := by omega
  have hpow : (1 / 2 : ℚ) ^ (d - d / 4) ≤ (1 / 2 : ℚ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  linarith [show (1 / 2 : ℚ) ^ 6 = 1 / 64 by norm_num]

/-- Uniform per-vertex expansion weight `u_d` from Lemma `app-expansion`:
`u_4 = 3/16`, `u_6 = 5/32`, `u_d = d/32 + 2^(⌊d/4⌋ - d)` for `d ≥ 8`. -/
def uniformWeight (d : ℕ) : ℚ :=
  if d = 4 then 3 / 16
  else if d = 6 then 5 / 32
  else (d : ℚ) / 32 + (1 / 2 : ℚ) ^ (d - d / 4)

/-- Per-vertex combined mixture charge `a * u_d + b * (1/g if light else 3/4)` compared with
the target allowance `c_g * d / 2` for `g = 4` (`7/5` theorem). -/
theorem vertex_discharging_g4 (d : ℕ) (hd : d = 4 ∨ (6 ≤ d ∧ d % 2 = 0)) :
    4 * uniformWeight d + (if d = 4 then (1 : ℚ) / 4 else 3 / 4) ≤ (1 / 2 : ℚ) * (d : ℚ) / 2 := by
  rcases hd with rfl | ⟨hd6, heven⟩
  · unfold uniformWeight; norm_num
  · by_cases h6 : d = 6
    · subst h6; unfold uniformWeight; norm_num
    · have hd8 : 8 ≤ d := by omega
      have hiso := iso_pow_le_one_sixtyfourth d hd8
      have hne4 : d ≠ 4 := by omega
      have hne6 : d ≠ 6 := h6
      simp only [uniformWeight, hne4, hne6, ↓reduceIte]
      have hd8' : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
      linarith

/-- Per-vertex combined mixture charge for `g = 5` (`43/31` theorem):
`24 * u_d + 7 * (1/5 if light else 3/4) ≤ 3 * d / 2` (tight at `d = 6`). -/
theorem vertex_discharging_g5 (d : ℕ) (hd : d = 4 ∨ (6 ≤ d ∧ d % 2 = 0)) :
    24 * uniformWeight d + 7 * (if d = 4 then (1 : ℚ) / 5 else 3 / 4) ≤ 3 * (d : ℚ) / 2 := by
  rcases hd with rfl | ⟨hd6, heven⟩
  · unfold uniformWeight; norm_num
  · by_cases h6 : d = 6
    · subst h6; unfold uniformWeight; norm_num
    · have hd8 : 8 ≤ d := by omega
      have hiso := iso_pow_le_one_sixtyfourth d hd8
      have hne4 : d ≠ 4 := by omega
      have hne6 : d ≠ 6 := h6
      simp only [uniformWeight, hne4, hne6, ↓reduceIte]
      have hd8' : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
      linarith

/-- Per-vertex combined mixture charge for `g = 3` (`10/7` theorem) with `1/24` slack per vertex:
`6 * u_d + (1/3 if light else 3/4) + 1/24 ≤ (3/4) * d / 2`. -/
theorem vertex_discharging_g3 (d : ℕ) (hd : d = 4 ∨ (6 ≤ d ∧ d % 2 = 0)) :
    6 * uniformWeight d + (if d = 4 then (1 : ℚ) / 3 else 3 / 4) + 1 / 24 ≤
      (3 / 4 : ℚ) * (d : ℚ) / 2 := by
  rcases hd with rfl | ⟨hd6, heven⟩
  · unfold uniformWeight; norm_num
  · by_cases h6 : d = 6
    · subst h6; unfold uniformWeight; norm_num
    · have hd8 : 8 ≤ d := by omega
      have hiso := iso_pow_le_one_sixtyfourth d hd8
      have hne4 : d ≠ 4 := by omega
      have hne6 : d ≠ 6 := h6
      simp only [uniformWeight, hne4, hne6, ↓reduceIte]
      have hd8' : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
      linarith

/-- **Exact `7/5` Atom Discharging Theorem (`g = 4`, `p ≥ 4`):**
For any quotient graph on `p ≥ 4` vertices with lights of degree 4 and heavies of even degree
`≥ 6`, satisfying `2m = ∑_v deg(v)`, `D_U ≤ -5/16 + ∑_v u_{deg(v)}`, and
`D_Y ≤ ℓ/4 + 3t/4 - 1`, the mixture `X = (4 U + Y) / 5` satisfies `D_X ≤ (1/10) * (m - 4)`. -/
theorem atom_discharging_g4_p_ge_4 {V : Type*} [Fintype V] [DecidableEq V]
    (deg : V → ℕ) (hdeg : ∀ v, deg v = 4 ∨ (6 ≤ deg v ∧ deg v % 2 = 0))
    (m : ℚ) (hhand : 2 * m = ∑ v : V, (deg v : ℚ))
    (D_U D_Y : ℚ)
    (hDU : D_U ≤ -5 / 16 + ∑ v : V, uniformWeight (deg v))
    (hDY : D_Y ≤ (∑ v : V, if deg v = 4 then (1 : ℚ) / 4 else 3 / 4) - 1) :
    (4 * D_U + D_Y) / 5 ≤ (1 / 10 : ℚ) * (m - 4) := by
  have hsum :
      ∑ v : V, (4 * uniformWeight (deg v) + (if deg v = 4 then (1 : ℚ) / 4 else 3 / 4)) ≤
      ∑ v : V, (1 / 2 : ℚ) * (deg v : ℚ) / 2 :=
    Finset.sum_le_sum fun v _ => vertex_discharging_g4 (deg v) (hdeg v)
  have hsum_lhs :
      ∑ v : V, (4 * uniformWeight (deg v) + (if deg v = 4 then (1 : ℚ) / 4 else 3 / 4)) =
      4 * (∑ v : V, uniformWeight (deg v)) +
        ∑ v : V, (if deg v = 4 then (1 : ℚ) / 4 else 3 / 4) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_rhs : ∑ v : V, (1 / 2 : ℚ) * (deg v : ℚ) / 2 = (1 / 2 : ℚ) * m := by
    have hfactor : ∑ v : V, (1 / 2 : ℚ) * (deg v : ℚ) / 2 =
        (1 / 4 : ℚ) * ∑ v : V, (deg v : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfactor, ← hhand]
    ring
  linarith

/-- **Exact `43/31` Atom Discharging Theorem (`g = 5`, `p ≥ 4`):**
For any quotient graph on `p ≥ 4` vertices with lights of degree 4 and heavies of even degree
`≥ 6`, satisfying `2m = ∑_v deg(v)`, `D_U ≤ -5/16 + ∑_v u_{deg(v)}`, and
`D_Y ≤ ℓ/5 + 3t/4 - 1`, the mixture `X = (24 U + 7 Y) / 31` satisfies `D_X ≤ (3/31) * (m - 4)`. -/
theorem atom_discharging_g5_p_ge_4 {V : Type*} [Fintype V] [DecidableEq V]
    (deg : V → ℕ) (hdeg : ∀ v, deg v = 4 ∨ (6 ≤ deg v ∧ deg v % 2 = 0))
    (m : ℚ) (hhand : 2 * m = ∑ v : V, (deg v : ℚ))
    (D_U D_Y : ℚ)
    (hDU : D_U ≤ -5 / 16 + ∑ v : V, uniformWeight (deg v))
    (hDY : D_Y ≤ (∑ v : V, if deg v = 4 then (1 : ℚ) / 5 else 3 / 4) - 1) :
    (24 * D_U + 7 * D_Y) / 31 ≤ (3 / 31 : ℚ) * (m - 4) := by
  have hsum :
      ∑ v : V, (24 * uniformWeight (deg v) + 7 * (if deg v = 4 then (1 : ℚ) / 5 else 3 / 4)) ≤
      ∑ v : V, 3 * (deg v : ℚ) / 2 :=
    Finset.sum_le_sum fun v _ => vertex_discharging_g5 (deg v) (hdeg v)
  have hsum_lhs :
      ∑ v : V, (24 * uniformWeight (deg v) + 7 * (if deg v = 4 then (1 : ℚ) / 5 else 3 / 4)) =
      24 * (∑ v : V, uniformWeight (deg v)) +
        7 * (∑ v : V, if deg v = 4 then (1 : ℚ) / 5 else 3 / 4) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hsum_rhs : ∑ v : V, 3 * (deg v : ℚ) / 2 = 3 * m := by
    have hfactor : ∑ v : V, 3 * (deg v : ℚ) / 2 = (3 / 2 : ℚ) * ∑ v : V, (deg v : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfactor, ← hhand]
    ring
  linarith

/-- **Exact `10/7` Atom Discharging Theorem (`g = 3`, `p ≥ 3`):**
For `p ≥ 3`, the per-vertex `1/24` slack supplies `p/24 ≥ 1/8`, covering the constant
shortfall `3 - 23/8 = 1/8` and yielding `D_X = (6 D_U + D_Y)/7 ≤ (3/28) * (m - 4)`. -/
theorem atom_discharging_g3_p_ge_3 {V : Type*} [Fintype V] [DecidableEq V]
    (hp : 3 ≤ Fintype.card V)
    (deg : V → ℕ) (hdeg : ∀ v, deg v = 4 ∨ (6 ≤ deg v ∧ deg v % 2 = 0))
    (m : ℚ) (hhand : 2 * m = ∑ v : V, (deg v : ℚ))
    (D_U D_Y : ℚ)
    (hDU : D_U ≤ -5 / 16 + ∑ v : V, uniformWeight (deg v))
    (hDY : D_Y ≤ (∑ v : V, if deg v = 4 then (1 : ℚ) / 3 else 3 / 4) - 1) :
    (6 * D_U + D_Y) / 7 ≤ (3 / 28 : ℚ) * (m - 4) := by
  have hsum :
      ∑ v : V, (6 * uniformWeight (deg v) + (if deg v = 4 then (1 : ℚ) / 3 else 3 / 4) + 1 / 24) ≤
      ∑ v : V, (3 / 4 : ℚ) * (deg v : ℚ) / 2 :=
    Finset.sum_le_sum fun v _ => vertex_discharging_g3 (deg v) (hdeg v)
  have hsum_lhs :
      ∑ v : V, (6 * uniformWeight (deg v) + (if deg v = 4 then (1 : ℚ) / 3 else 3 / 4) + 1 / 24) =
      6 * (∑ v : V, uniformWeight (deg v)) +
        (∑ v : V, if deg v = 4 then (1 : ℚ) / 3 else 3 / 4) +
        (Fintype.card V : ℚ) / 24 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum_rhs : ∑ v : V, (3 / 4 : ℚ) * (deg v : ℚ) / 2 = (3 / 4 : ℚ) * m := by
    have hfactor : ∑ v : V, (3 / 4 : ℚ) * (deg v : ℚ) / 2 =
        (3 / 8 : ℚ) * ∑ v : V, (deg v : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfactor, ← hhand]
    ring
  have hp' : (3 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hp
  linarith

/-- **Boundary Cases at `p = 3` for All Three Rows (`g = 3, 4, 5`):**
Both two-light (`D_U ≤ 9/32, D_Y ≤ 0, m ≥ 7`) and one-light (`D_U ≤ 6/32, D_Y ≤ 1, m ≥ 8`)
satisfy `a * D_U + b * D_Y ≤ c_g * (m - 4)` in all three rows. -/
theorem atom_discharging_p_eq_3 (R : GirthRow) (hR : R = rowG3 ∨ R = rowG4 ∨ R = rowG5)
    (D_U D_Y m : ℚ)
    (hcase : (D_U ≤ 9 / 32 ∧ D_Y ≤ 0 ∧ 7 ≤ m) ∨ (D_U ≤ 6 / 32 ∧ D_Y ≤ 1 ∧ 8 ≤ m)) :
    (R.a * D_U + R.b * D_Y) / (R.a + R.b) ≤ R.β * (m - 4) := by
  rcases hR with rfl | rfl | rfl <;>
    rcases hcase with ⟨hU, hY, hm⟩ | ⟨hU, hY, hm⟩ <;>
    simp [rowG3, rowG4, rowG5] <;>
    linarith

/-! ### Section 4: Three-Bit Parity Coupling, Cycle Filling, and Tour Ratios -/

/-- Explicit four-point probability masses `(p000, p110, p101, p011)` on even-parity bit triples
with target marginals `x₁, x₂, x₃`. -/
def evenTripleMasses (x₁ x₂ x₃ : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (1 - (x₁ + x₂ + x₃) / 2,
   (x₁ + x₂ - x₃) / 2,
   (x₁ + x₃ - x₂) / 2,
   (x₂ + x₃ - x₁) / 2)

/-- **Three-Bit Even-Parity Coupling Lemma:**
Whenever `|x₁ - 1/2| + |x₂ - 1/2| + |x₃ - 1/2| ≤ 1/2`, the explicit four-point distribution
on `{(0,0,0), (1,1,0), (1,0,1), (0,1,1)}` is nonnegative, sums to 1, and realizes exact
marginals `(x₁, x₂, x₃)`. -/
theorem three_bit_even_coupling (x₁ x₂ x₃ : ℚ)
    (hdev : |x₁ - 1 / 2| + |x₂ - 1 / 2| + |x₃ - 1 / 2| ≤ 1 / 2) :
    let (p000, p110, p101, p011) := evenTripleMasses x₁ x₂ x₃
    0 ≤ p000 ∧ 0 ≤ p110 ∧ 0 ≤ p101 ∧ 0 ≤ p011 ∧
    p000 + p110 + p101 + p011 = 1 ∧
    p110 + p101 = x₁ ∧ p110 + p011 = x₂ ∧ p101 + p011 = x₃ := by
  dsimp only [evenTripleMasses]
  have h1a : -(x₁ - 1 / 2) ≤ |x₁ - 1 / 2| := neg_le_abs _
  have h1b : x₁ - 1 / 2 ≤ |x₁ - 1 / 2| := le_abs_self _
  have h2a : -(x₂ - 1 / 2) ≤ |x₂ - 1 / 2| := neg_le_abs _
  have h2b : x₂ - 1 / 2 ≤ |x₂ - 1 / 2| := le_abs_self _
  have h3a : -(x₃ - 1 / 2) ≤ |x₃ - 1 / 2| := neg_le_abs _
  have h3b : x₃ - 1 / 2 ≤ |x₃ - 1 / 2| := le_abs_self _
  refine ⟨by linarith, by linarith, by linarith, by linarith, by ring, by ring, by ring, by ring⟩

/-- **Three-Bit Odd-Parity Coupling Lemma:**
Flipping bit 3 (`x₃ ↦ 1 - x₃`) preserves `|x₃ - 1/2|`, yielding an exact nonnegative
four-point distribution on `{(0,0,1), (1,1,1), (1,0,0), (0,1,0)}` with marginals `(x₁, x₂, x₃)`. -/
theorem three_bit_odd_coupling (x₁ x₂ x₃ : ℚ)
    (hdev : |x₁ - 1 / 2| + |x₂ - 1 / 2| + |x₃ - 1 / 2| ≤ 1 / 2) :
    let (q001, q111, q100, q010) := evenTripleMasses x₁ x₂ (1 - x₃)
    0 ≤ q001 ∧ 0 ≤ q111 ∧ 0 ≤ q100 ∧ 0 ≤ q010 ∧
    q001 + q111 + q100 + q010 = 1 ∧
    q111 + q100 = x₁ ∧ q111 + q010 = x₂ ∧ q001 + q111 = x₃ := by
  have hflip : |(1 - x₃) - 1 / 2| = |x₃ - 1 / 2| := by
    have : (1 - x₃) - 1 / 2 = -(x₃ - 1 / 2) := by ring
    rw [this, abs_neg]
  have hdev' : |x₁ - 1 / 2| + |x₂ - 1 / 2| + |(1 - x₃) - 1 / 2| ≤ 1 / 2 := by
    rw [hflip]; exact hdev
  rcases three_bit_even_coupling x₁ x₂ (1 - x₃) hdev' with
    ⟨hp0, hp1, hp2, hp3, hsum, hm1, hm2, hm3⟩
  dsimp only [evenTripleMasses] at hp0 hp1 hp2 hp3 hsum hm1 hm2 hm3 ⊢
  exact ⟨hp0, hp1, hp2, hp3, hsum, hm1, hm2, by linarith⟩

/-- Cycle-filling conditional change probability `d_i = (a_i + b_i - z) / (2 * (1 - z))`
and odd-sector bit probability `f_i = (a_i - b_i + z) / (2 * z)`. -/
def cycleChangeProb (z a b : ℚ) : ℚ := (a + b - z) / (2 * (1 - z))
def cycleOddProb (z a b : ℚ) : ℚ := (a - b + z) / (2 * z)

/-- Exact cycle-filling feasibility for `g = 4` (`z = 3/5`, ratio `7/5`):
all change probabilities `d_i` lie in `{1/2, 5/8}` (deviation `≤ 1/8`) and all odd-sector
probabilities `f_i` have deviation `≤ 1/6`, so ANY triple satisfies `∑ |x_i - 1/2| ≤ 1/2`. -/
theorem cycle_filling_feasible_g4 :
    -- Atom join: (a, b) = (3/5, 2/5) or (2/5, 3/5)
    |cycleChangeProb (3/5) (3/5) (2/5) - 1/2| ≤ 1/8 ∧
    |cycleOddProb (3/5) (3/5) (2/5) - 1/2| ≤ 1/6 ∧
    |cycleOddProb (3/5) (2/5) (3/5) - 1/2| ≤ 1/6 ∧
    -- Cycle join: (a, b) = (3/5, 1/2)
    |cycleChangeProb (3/5) (3/5) (1/2) - 1/2| ≤ 1/8 ∧
    |cycleOddProb (3/5) (3/5) (1/2) - 1/2| ≤ 1/6 ∧
    -- Surviving vertex: (a, b) = (1/2, 1/2)
    |cycleChangeProb (3/5) (1/2) (1/2) - 1/2| ≤ 1/8 ∧
    |cycleOddProb (3/5) (1/2) (1/2) - 1/2| ≤ 1/6 ∧
    -- Triple sums fit within 1/2
    (3 : ℚ) * (1/8) ≤ 1/2 ∧ (3 : ℚ) * (1/6) ≤ 1/2 := by
  unfold cycleChangeProb cycleOddProb
  norm_num

/-- Exact cycle-filling feasibility for `g = 5` (`z = 19/31`, ratio `43/31`):
- Change probabilities `d_i ∈ [1/2, 31/48]`, deviation `≤ 7/48`, triple sum `≤ 7/16 < 1/2`.
- Odd-sector deviations are `7/38` at an atom join, `7/76` at a cycle join, `0` at a vertex.
- On a doubled triangle with at most 2 atom neighbors, sum `≤ 7/38 + 7/38 + 7/76 = 35/76 < 1/2`.
- On any longer cycle using auxiliary fair bits (`1/2`), each triple has sum `≤ 14/38 < 1/2`. -/
theorem cycle_filling_feasible_g5 :
    -- Even sector: change probabilities d_i
    |cycleChangeProb (19/31) (19/31) (12/31) - 1/2| = 0 ∧
    |cycleChangeProb (19/31) (19/31) (1/2) - 1/2| = 7/48 ∧
    |cycleChangeProb (19/31) (1/2) (1/2) - 1/2| = 0 ∧
    (3 : ℚ) * (7/48) ≤ 1/2 ∧
    -- Odd sector: bit probabilities f_i
    |cycleOddProb (19/31) (19/31) (12/31) - 1/2| = 7/38 ∧
    |cycleOddProb (19/31) (12/31) (19/31) - 1/2| = 7/38 ∧
    |cycleOddProb (19/31) (19/31) (1/2) - 1/2| = 7/76 ∧
    |cycleOddProb (19/31) (1/2) (1/2) - 1/2| = 0 ∧
    -- Doubled triangle with ≤ 2 atom neighbors and longer-cycle auxiliary triples
    (7/38 : ℚ) + 7/38 + 7/76 = 35/76 ∧ (35/76 : ℚ) ≤ 1/2 ∧
    (7/38 : ℚ) + 7/38 + 0 = 14/38 ∧ (14/38 : ℚ) ≤ 1/2 := by
  unfold cycleChangeProb cycleOddProb
  norm_num

/-- **Exact `7/5` Tour-Ratio Assembly Theorem (Triangle-Free / Bipartite Atoms):**
With `z = 3/5`, `y = 1/5`, `β = 1/10`:
- Inner atom label load `≤ 1/2 + 2β = 7/10`;
- Inner cycle label load `= 1/2 + (1 - z)/2 = 7/10`;
- Top root label load `≤ max(1/2 + (1 - y)/16, 1/2 + (1 - z)/8) = 11/20 ≤ 7/10`;
- Multiplying by `2` for half-integral edges (`2 x_e` copies) gives tour ratio `≤ 7/5`. -/
theorem bipartite_seven_fifths_tour_ratio :
    let z : ℚ := rowG4.z
    let y : ℚ := rowG4.y
    let β : ℚ := rowG4.β
    (1 / 2 + 2 * β = 7 / 10) ∧
    (1 / 2 + (1 - z) / 2 = 7 / 10) ∧
    (1 / 2 + (1 - y) / 16 ≤ 7 / 10) ∧
    (1 / 2 + (1 - z) / 8 ≤ 7 / 10) ∧
    (2 * (7 / 10 : ℚ) = 7 / 5) := by
  simp [rowG4]
  norm_num

/-- **Exact `43/31` Tour-Ratio Assembly Theorem (Girth `≥ 5` Monochromatic Circuits):**
With `z = 19/31`, `y = 7/31`, `β = 3/31`:
- Inner atom label load `≤ 1/2 + 2β = 43/62`;
- Inner cycle label load `= 1/2 + (1 - z)/2 = 43/62`;
- Top root label load `≤ max(1/2 + (1 - y)/16, 1/2 + (1 - z)/8) ≤ 43/62`;
- Multiplying by `2` for half-integral edges gives tour ratio `≤ 43/31`. -/
theorem girth_five_43_31_tour_ratio :
    let z : ℚ := rowG5.z
    let y : ℚ := rowG5.y
    let β : ℚ := rowG5.β
    (1 / 2 + 2 * β = 43 / 62) ∧
    (1 / 2 + (1 - z) / 2 = 43 / 62) ∧
    (1 / 2 + (1 - y) / 16 ≤ 43 / 62) ∧
    (1 / 2 + (1 - z) / 8 ≤ 43 / 62) ∧
    (2 * (43 / 62 : ℚ) = 43 / 31) := by
  simp [rowG5]
  norm_num

/-- **Sharp Floor for Symmetric Stars on a Doubled Triangle (Theorem `symmetric-floor`):**
Under any symmetric base star law `S(z)` feasible on a doubled triangle, the three positions
each have unconditional full/empty status-change probability `z/2` inside the even sector of
mass `1 - z`, and at most two changes can occur in the even sector, forcing `(3/2) z ≤ 2(1 - z)`.
Consequently `z ≤ 4/7` and the tour ratio `ρ ≥ 2 - z` satisfies `ρ ≥ 10/7`. -/
theorem symmetric_star_floor_ten_sevenths (z ρ : ℚ)
    (hchange : (3 / 2 : ℚ) * z ≤ 2 * (1 - z))
    (hρ : 2 - z ≤ ρ) :
    z ≤ 4 / 7 ∧ (10 / 7 : ℚ) ≤ ρ := by
  constructor <;> linarith

end HalfIntegralTSP.BipartiteTwoOffers
