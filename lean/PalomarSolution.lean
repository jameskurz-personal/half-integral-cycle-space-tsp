module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
import HalfIntegralTSP

@[expose] public section

/-!
# Palomar Solution: Complete Machine-Checked Proofs for `PalomarChallenge`

Supplies complete machine-checked proofs for all 12 headline theorems declared
in `PalomarChallenge.lean`, using strictly standard Lean 4 axioms (`propext`,
`Classical.choice`, `Quot.sound`) by forwarding to the verified
`HalfIntegralTSP` library.
-/

open Finset

namespace PalomarHalfIntegralTSP

/-! ### 1. Quartic Simple Graphs, Odd Near-Bipartite Lock, and `A_9` -/

section ParityAndA9

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple graph is 4-regular if every vertex has degree 4. -/
def IsFourRegular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 4

/-- An even subgraph of `G` is a spanning subgraph `A ≤ G` in which every vertex has even degree. -/
def IsEvenSubgraph (G A : SimpleGraph V) [DecidableRel A.Adj] : Prop :=
  A ≤ G ∧ ∀ v : V, Even (A.degree v)

/-- A 2-factor of `G` is a spanning 2-regular subgraph of `G`. -/
def IsTwoFactor (G A : SimpleGraph V) [DecidableRel A.Adj] : Prop :=
  A ≤ G ∧ ∀ v : V, A.degree v = 2

/-- Signed degree deviation `ε_v(A) = deg_A(v) - 2`. -/
def eps (A : SimpleGraph V) [DecidableRel A.Adj] (v : V) : ℤ :=
  (A.degree v : ℤ) - 2

/-- A vertex `v` is in class 0 under `A` if its `A`-degree is 0 or 4. -/
def isClassZero (A : SimpleGraph V) [DecidableRel A.Adj] (v : V) : Prop :=
  A.degree v = 0 ∨ A.degree v = 4

instance instDecidableIsClassZero (A : SimpleGraph V) [DecidableRel A.Adj] (v : V) :
    Decidable (isClassZero A v) :=
  inferInstanceAs (Decidable (A.degree v = 0 ∨ A.degree v = 4))

/-- Number of edges of `A` with both endpoints in `S`. -/
def internalEdges (A : SimpleGraph V) [DecidableRel A.Adj] (S : Finset V) : ℕ :=
  (A.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card

/-- Number of edges of `A` with exactly one endpoint in `S` (size of the cut `δ_A(S)`). -/
def cutCard (A : SimpleGraph V) [DecidableRel A.Adj] (S : Finset V) : ℕ :=
  (A.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ S) ∧ (∃ u ∈ e, u ∉ S))).card

/-- A simple quartic atom is a 4-regular simple graph on at least 5 vertices in which
every proper nontrivial cut (`2 ≤ |S| ≤ |V| - 2`) has at least 6 edges. -/
def IsQuarticAtom (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsFourRegular G ∧ 5 ≤ Fintype.card V ∧
    ∀ S : Finset V, 2 ≤ S.card → S.card ≤ Fintype.card V - 2 → 6 ≤ cutCard G S

/-- An odd near-bipartite 4-regular graph `(G, w)`:
`V = {w} ⊔ X ⊔ Y'`, `X` is independent, and the only edges inside `Y = {w} ∪ Y'`
are `w y₁` and `w y₂` (with `y₁, y₂ ∈ Y'`, `y₁ ≠ y₂`). -/
structure OddNearBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) where
  fourReg : IsFourRegular G
  X : Finset V
  Y' : Finset V
  hwX : w ∉ X
  hwY' : w ∉ Y'
  hdisj : Disjoint X Y'
  hcover : insert w (X ∪ Y') = Finset.univ
  y₁ : V
  y₂ : V
  hy₁ : y₁ ∈ Y'
  hy₂ : y₂ ∈ Y'
  hyne : y₁ ≠ y₂
  hX_indep : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v
  hY_edges : ∀ u ∈ insert w Y', ∀ v ∈ insert w Y',
    G.Adj u v ↔ (u = w ∧ (v = y₁ ∨ v = y₂)) ∨ (v = w ∧ (u = y₁ ∨ u = y₂))

/-- The non-crossing locked pairing `π* = {{w y₁, w y₂}, {w x₁, w x₂}}` at `w`:
`A` has degree 2 at `w` and either selects both `{w y₁, w y₂}` or omits both. -/
def usesLockedPairing (A : SimpleGraph V) [DecidableRel A.Adj] (w y₁ y₂ : V) : Prop :=
  A.degree w = 2 ∧ ((A.Adj w y₁ ∧ A.Adj w y₂) ∨ (¬ A.Adj w y₁ ∧ ¬ A.Adj w y₂))

instance instDecidableUsesLockedPairing (A : SimpleGraph V) [DecidableRel A.Adj] (w y₁ y₂ : V) :
    Decidable (usesLockedPairing A w y₁ y₂) :=
  inferInstanceAs
    (Decidable (A.degree w = 2 ∧ ((A.Adj w y₁ ∧ A.Adj w y₂) ∨ (¬ A.Adj w y₁ ∧ ¬ A.Adj w y₂))))

/-- Adjacency predicate of the explicit 9-vertex simple quartic atom `A_9`:
`X = {0, 1, 2, 3}`, `Y' = {4, 5, 6, 7}`, apex `w = 8`;
`A_9 - 8` is `K_{4,4}` minus the two disjoint edges `{2, 4}` and `{3, 5}`,
and `8` is adjacent to `{2, 3, 4, 5}`. -/
def a9Adj (u v : Fin 9) : Bool :=
  let a := u.val
  let b := v.val
  let lo := Nat.min a b
  let hi := Nat.max a b
  (lo < 4 && 4 ≤ hi && hi < 8 && !(lo == 2 && hi == 4) && !(lo == 3 && hi == 5)) ||
  (hi == 8 && (lo == 2 || lo == 3 || lo == 4 || lo == 5))

/-- The explicit 9-vertex simple quartic atom `A_9`. -/
def A9 : SimpleGraph (Fin 9) where
  Adj u v := a9Adj u v = true
  symm := ⟨fun u v h => by
    unfold a9Adj at h ⊢
    simpa [Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h => by
    revert u h
    decide⟩

instance instDecidableRelA9 : DecidableRel A9.Adj := fun u v =>
  inferInstanceAs (Decidable (a9Adj u v = true))

/-- **Theorem 1 (Exact Bipartition Parity Identity, Rational Form):**
For any finite simple graph `A` and vertex bipartition `V = Y ⊔ Yᶜ`,
`a(E(Y)) - a(E(Yᶜ)) = |Y| - |Yᶜ| + (1/2)(∑_{v ∈ Y} ε_v - ∑_{v ∈ Yᶜ} ε_v)`. -/
theorem exact_parity_identity_rat (A : SimpleGraph V) [DecidableRel A.Adj] (Y : Finset V) :
    (internalEdges A Y : ℚ) - (internalEdges A Yᶜ : ℚ) =
      (Y.card : ℚ) - (Yᶜ.card : ℚ) +
      (1 / 2 : ℚ) * ((∑ v ∈ Y, (eps A v : ℚ)) - (∑ v ∈ Yᶜ, (eps A v : ℚ))) :=
  HalfIntegralTSP.ApexBipartite.exact_parity_identity_rat A Y

/-- **Theorem 2 (Odd Near-Bipartite Lock for 2-Factors):**
On every odd near-bipartite 4-regular simple graph `(G, w)`, no 2-factor realizes
the locked non-crossing pairing at `w`. -/
theorem odd_near_bipartite_no_locked_two_factor
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (h : OddNearBipartite G w)
    {A : SimpleGraph V} [DecidableRel A.Adj]
    (hTF : IsTwoFactor G A) :
    ¬ usesLockedPairing A w h.y₁ h.y₂ := by
  let h' : HalfIntegralTSP.ApexBipartite.OddNearBipartite G w :=
    { fourReg := h.fourReg, X := h.X, Y' := h.Y', hwX := h.hwX, hwY' := h.hwY',
      hdisj := h.hdisj, hcover := h.hcover, y₁ := h.y₁, y₂ := h.y₂,
      hy₁ := h.hy₁, hy₂ := h.hy₂, hyne := h.hyne,
      hX_indep := h.hX_indep, hY_edges := h.hY_edges }
  exact h'.no_two_factor_uses_locked_pairing hTF

/-- **Theorem 3 (Universal `S(ζ)` Ceiling on Odd Near-Bipartite Graphs):**
Every `S(ζ)` even-subgraph distribution on an `n`-vertex odd near-bipartite
4-regular graph satisfies `ζ ≤ 2(n - 1) / (3n - 2)`. -/
theorem odd_near_bipartite_zeta_ceiling
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (h : OddNearBipartite G w)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → SimpleGraph V) [∀ i, DecidableRel (A i).Adj]
    (hEven : ∀ i, IsEvenSubgraph G (A i))
    (μ : ι → ℚ) (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (ζ : ℚ)
    (hLocked : ζ / 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => usesLockedPairing (A i) w h.y₁ h.y₂), μ i)
    (hClassZero : ∀ v ∈ Finset.univ.erase w,
      ∑ i ∈ Finset.univ.filter (fun i => isClassZero (A i) v), μ i ≤ 1 - 3 * ζ / 2) :
    ζ ≤ (2 * ((Fintype.card V : ℚ) - 1)) / (3 * (Fintype.card V : ℚ) - 2) := by
  let h' : HalfIntegralTSP.ApexBipartite.OddNearBipartite G w :=
    { fourReg := h.fourReg, X := h.X, Y' := h.Y', hwX := h.hwX, hwY' := h.hwY',
      hdisj := h.hdisj, hcover := h.hcover, y₁ := h.y₁, y₂ := h.y₂,
      hy₁ := h.hy₁, hy₂ := h.hy₂, hyne := h.hyne,
      hX_indep := h.hX_indep, hY_edges := h.hY_edges }
  refine h'.zeta_ceiling A hEven μ hμ_nonneg ζ ?_ ?_
  · convert hLocked using 2
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  · intro v hv
    convert hClassZero v hv using 2
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl

/-- **Theorem 4 (Explicit 9-Vertex Simple Quartic Atom `A_9`):**
`A_9` is a 4-regular simple graph on 9 vertices whose every proper nontrivial cut
has size at least 6. -/
theorem A9_is_quartic_atom : IsQuarticAtom A9 :=
  HalfIntegralTSP.ApexBipartite.A9_is_quartic_atom

/-- **Theorem 5 (`A_9` Refutation of Universal Pair-Uniform 2-Factors):**
Every `S(ζ)` even-subgraph law on the simple quartic atom `A_9` satisfies
`ζ ≤ 16/25 < 2/3` (and `ζ < 19/29`). -/
theorem A9_zeta_le_sixteen_over_twentyfive
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → SimpleGraph (Fin 9)) [∀ i, DecidableRel (A i).Adj]
    (hEven : ∀ i, IsEvenSubgraph A9 (A i))
    (μ : ι → ℚ) (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (ζ : ℚ)
    (hLocked : ζ / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => usesLockedPairing (A i) (8 : Fin 9) (4 : Fin 9) (5 : Fin 9)),
        μ i)
    (hClassZero : ∀ v ∈ Finset.univ.erase (8 : Fin 9),
      ∑ i ∈ Finset.univ.filter (fun i => isClassZero (A i) v), μ i ≤ 1 - 3 * ζ / 2) :
    ζ ≤ 16 / 25 ∧ ζ < 2 / 3 ∧ ζ < 19 / 29 := by
  refine HalfIntegralTSP.ApexBipartite.A9_zeta_le_sixteen_over_twentyfive A hEven μ hμ_nonneg ζ ?_ ?_
  · convert hLocked using 2
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  · intro v hv
    convert hClassZero v hv using 2
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl

end ParityAndA9

/-! ### 2. Two-Parallel-Edge Vertex-Split Connectivity and 6-Cut Preservation (Theorem 6.6 (T4)) -/

section VertexSplit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex set of the parallel-edge split at `w`:
`Sum.inl u` for `u ∈ V \ {w}`, `Sum.inr false` for `s`, and `Sum.inr true` for `t`. -/
abbrev SplitVert (V : Type*) (w : V) : Type _ := {v : V // v ≠ w} ⊕ Bool

/-- Specification of splitting the four neighbors of `w` in a simple quartic atom `H`
into two disjoint pairs `{a, b}` (attached to `s`) and `{c, d}` (attached to `t`). -/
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

/-- Edge multiplicity in the two-parallel-edge split multigraph `H_split`:
`s` and `t` are joined by 2 parallel edges; `s` attaches to `{a, b}` and `t` to `{c, d}`;
all edges of `H - w` are preserved. -/
def splitMult {H : SimpleGraph V} [DecidableRel H.Adj] {w : V}
    (spec : VertexSplitSpec H w) : SplitVert V w → SplitVert V w → ℕ
  | .inl u, .inl v => if H.Adj u.1 v.1 then 1 else 0
  | .inl u, .inr false => if u.1 = spec.a ∨ u.1 = spec.b then 1 else 0
  | .inr false, .inl u => if u.1 = spec.a ∨ u.1 = spec.b then 1 else 0
  | .inl u, .inr true => if u.1 = spec.c ∨ u.1 = spec.d then 1 else 0
  | .inr true, .inl u => if u.1 = spec.c ∨ u.1 = spec.d then 1 else 0
  | .inr false, .inr true => 2
  | .inr true, .inr false => 2
  | .inr _, .inr _ => 0

/-- Degree of a vertex in `H_split`. -/
def splitDeg {H : SimpleGraph V} [DecidableRel H.Adj] {w : V}
    (spec : VertexSplitSpec H w) (x : SplitVert V w) : ℕ :=
  ∑ y : SplitVert V w, splitMult spec x y

/-- Cut size `|δ_{H_split}(T)|` counting parallel edge multiplicities. -/
def splitCut {H : SimpleGraph V} [DecidableRel H.Adj] {w : V}
    (spec : VertexSplitSpec H w) (T : Finset (SplitVert V w)) : ℕ :=
  ∑ x ∈ T, ∑ y ∈ Tᶜ, splitMult spec x y

/-- **Theorem 6 (Two-Parallel-Edge Vertex-Split Connectivity and Nontrivial 6-Cuts):**
Splitting any vertex `w` of any simple quartic atom `H` into `{s, t}` joined by two
parallel edges increases order by 1 (flipping odd order to even order), preserves
4-regularity and 4-edge-connectivity, and keeps every nontrivial cut other than
`{s, t}` (and its complement) of size at least 6. -/
theorem vertex_split_preserves_connectivity_and_six_cuts
    {H : SimpleGraph V} [DecidableRel H.Adj] {w : V}
    (spec : VertexSplitSpec H w) :
    (Fintype.card (SplitVert V w) = Fintype.card V + 1 ∧
      (Odd (Fintype.card V) → Even (Fintype.card (SplitVert V w)))) ∧
    (∀ x : SplitVert V w, splitDeg spec x = 4) ∧
    (∀ T : Finset (SplitVert V w), T.Nonempty → Tᶜ.Nonempty → 4 ≤ splitCut spec T) ∧
    (∀ T : Finset (SplitVert V w),
      2 ≤ T.card → T.card ≤ Fintype.card (SplitVert V w) - 2 →
      T ≠ {Sum.inr false, Sum.inr true} → Tᶜ ≠ {Sum.inr false, Sum.inr true} →
      6 ≤ splitCut spec T) := by
  let spec' : HalfIntegralTSP.PlanarSplitAndOneStar.VertexSplitSpec H w :=
    { atom := spec.atom, a := spec.a, b := spec.b, c := spec.c, d := spec.d,
      hab := spec.hab, hac := spec.hac, had := spec.had,
      hbc := spec.hbc, hbd := spec.hbd, hcd := spec.hcd, hNbrs := spec.hNbrs }
  have hmult : ∀ x y, splitMult spec x y = spec'.splitMult x y := by
    intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v => rfl
      | inr b => cases b <;> rfl
    | inr b =>
      cases y with
      | inl v => cases b <;> rfl
      | inr b' => cases b <;> cases b' <;> rfl
  have hdeg : ∀ x, splitDeg spec x = spec'.splitDeg x := by
    intro x
    unfold splitDeg HalfIntegralTSP.PlanarSplitAndOneStar.VertexSplitSpec.splitDeg
    exact Finset.sum_congr rfl fun y _ => hmult x y
  have hcut : ∀ T, splitCut spec T = spec'.splitCut T := by
    intro T
    unfold splitCut HalfIntegralTSP.PlanarSplitAndOneStar.VertexSplitSpec.splitCut
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hmult x y
  refine ⟨spec'.split_card_eq_add_one, ?_, ?_, ?_⟩
  · intro x; rw [hdeg x]; exact spec'.split_four_regular x
  · intro T h1 h2; rw [hcut T]; exact spec'.split_four_edge_connected T h1 h2
  · intro T hlo hhi hne1 hne2
    rw [hcut T]
    exact spec'.split_cut_nontrivial_ge_six_of_ne_pair T hlo hhi hne1 hne2

end VertexSplit

/-! ### 3. Arbitrary-Depth Two-Offers Decomposition-Tree Gluing -/

section TwoOffers

/-- The three pairings of four ports `{0, 1, 2, 3}` at a quartic vertex. -/
abbrev Pairing := Fin 3

/-- A finite rooted decomposition tree of atoms, with arbitrary depth and arbitrary branching. -/
inductive DecompTree (α : Type*) where
  | node (label : α) (children : List (DecompTree α)) : DecompTree α

/-- Existence of a globally consistent pairing assignment throughout subtree `t` realizing
outgoing parent-join type `p` (`none` at the root, `some π` at a non-root node). -/
inductive ValidSubtree {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop) :
    DecompTree α → Option Pairing → Prop where
  | mk {a : α} {cs : List (DecompTree α)} {p : Option Pairing}
      (f : Fin cs.length → Pairing)
      (hloc : localValid a cs.length p f)
      (hch : ∀ i : Fin cs.length, ValidSubtree localValid (cs.get i) (some (f i))) :
      ValidSubtree localValid (.node a cs) p

/-- A node label `a` has the Two-Offers Extension Property if for every arity `k`
and every assignment of one forbidden pairing per child, at least two distinct
outgoing parent-join pairings extend to valid local choices avoiding all prohibitions. -/
def HasTwoOffers {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop) (a : α) : Prop :=
  ∀ (k : ℕ) (forbid : Fin k → Pairing),
    ∃ π₁ π₂ : Pairing, π₁ ≠ π₂ ∧
      (∃ f₁ : Fin k → Pairing, (∀ i, f₁ i ≠ forbid i) ∧ localValid a k (some π₁) f₁) ∧
      (∃ f₂ : Fin k → Pairing, (∀ i, f₂ i ≠ forbid i) ∧ localValid a k (some π₂) f₂)

/-- Predicate that every node in subtree `t` satisfies `P`. -/
def AllNodes {α : Type*} (P : α → Prop) : DecompTree α → Prop
  | .node a cs => P a ∧ ∀ c ∈ cs, AllNodes P c

private def toLibTree {α : Type*} :
    DecompTree α → HalfIntegralTSP.BipartiteTwoOffers.DecompTree α
  | .node a cs => .node a (cs.attach.map fun ⟨c, _⟩ => toLibTree c)

private lemma toLibTree_eq_map {α : Type*} (a : α) (cs : List (DecompTree α)) :
    toLibTree (.node a cs) = .node a (cs.map toLibTree) := by
  simp [toLibTree]

private lemma toLibAllNodes {α : Type*} {P : α → Prop} :
    ∀ t : DecompTree α, AllNodes P t →
      HalfIntegralTSP.BipartiteTwoOffers.AllNodes P (toLibTree t)
  | .node a cs, h => by
    rw [toLibTree_eq_map, HalfIntegralTSP.BipartiteTwoOffers.AllNodes.eq_1]
    rw [AllNodes.eq_1] at h
    refine ⟨h.1, ?_⟩
    intro c hc
    rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
    exact toLibAllNodes c' (h.2 c' hc')

private lemma localValid_cast {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop)
    {a : α} {k₁ k₂ : ℕ} (hk : k₁ = k₂) {p : Option Pairing}
    {f : Fin k₁ → Pairing} (hf : localValid a k₁ p f) :
    localValid a k₂ p (fun i => f (i.cast hk.symm)) := by
  subst hk
  exact hf

private lemma ofLibValidSubtree {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop)
    (t : DecompTree α) (p : Option Pairing)
    (h : HalfIntegralTSP.BipartiteTwoOffers.ValidSubtree localValid (toLibTree t) p) :
    ValidSubtree localValid t p := by
  match t with
  | .node a cs =>
    rw [toLibTree_eq_map] at h
    cases h with
    | mk f hloc hch =>
      have hlen : (cs.map toLibTree).length = cs.length := List.length_map _
      let f' : Fin cs.length → Pairing := fun i => f (i.cast hlen.symm)
      have hloc' : localValid a cs.length p f' := localValid_cast localValid hlen hloc
      refine ValidSubtree.mk f' hloc' fun i => ?_
      have hchi := hch (i.cast hlen.symm)
      have hget : (cs.map toLibTree)[i.cast hlen.symm] = toLibTree (cs.get i) := by
        simp
      rw [hget] at hchi
      exact ofLibValidSubtree localValid (cs.get i) (some (f' i)) hchi
termination_by sizeOf t
decreasing_by
  have hmem : cs.get i ∈ cs := List.get_mem cs i
  have hlt : sizeOf (cs.get i) < sizeOf cs := List.sizeOf_lt_of_mem hmem
  simp only [DecompTree.node.sizeOf_spec]
  omega

/-- **Theorem 7 (Two-Offers Global Tree-Selection Theorem):**
On any rooted decomposition tree `node root cs`, if every descendant satisfies
`HasTwoOffers` and the root admits a valid local choice avoiding one forbidden
pairing per child, then a globally consistent valid assignment exists on the entire tree. -/
theorem two_offers_tree_gluing {α : Type*}
    (localValid : α → (k : ℕ) → Option Pairing → (Fin k → Pairing) → Prop)
    (root : α) (cs : List (DecompTree α))
    (hroot : ∀ forbid : Fin cs.length → Pairing,
      ∃ f : Fin cs.length → Pairing, (∀ i, f i ≠ forbid i) ∧ localValid root cs.length none f)
    (hdesc : ∀ c ∈ cs, AllNodes (HasTwoOffers localValid) c) :
    ValidSubtree localValid (.node root cs) none := by
  have hlen : (cs.map toLibTree).length = cs.length := List.length_map _
  have hroot' : ∀ forbid : Fin (cs.map toLibTree).length → Pairing,
      ∃ f : Fin (cs.map toLibTree).length → Pairing,
        (∀ i, f i ≠ forbid i) ∧ localValid root (cs.map toLibTree).length none f := by
    intro forbid
    obtain ⟨f, hne, hloc⟩ := hroot (fun i => forbid (i.cast hlen.symm))
    refine ⟨fun i => f (i.cast hlen), ?_, localValid_cast localValid hlen.symm hloc⟩
    intro i
    simpa using hne (i.cast hlen)
  have hdesc' : ∀ c ∈ cs.map toLibTree,
      HalfIntegralTSP.BipartiteTwoOffers.AllNodes
        (HalfIntegralTSP.BipartiteTwoOffers.HasTwoOffers localValid) c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨c', hc', rfl⟩
    exact toLibAllNodes c' (hdesc c' hc')
  have hlib := HalfIntegralTSP.BipartiteTwoOffers.two_offers_tree_gluing
    localValid root (cs.map toLibTree) hroot' hdesc'
  rw [← toLibTree_eq_map] at hlib
  exact ofLibValidSubtree localValid (.node root cs) none hlib

end TwoOffers

/-! ### 4. Multigraph Continuous-Integration Independent-Deletion Bound -/

section IndependentDeletion

/-- Probability weight of surviving edge set `S` when each edge `e` is deleted
independently with probability `x e` (surviving with probability `1 - x e`). -/
def delProb {E : Type*} [Fintype E] [DecidableEq E] (x : E → ℝ) (S : Finset E) : ℝ :=
  (∏ e ∈ S, (1 - x e)) * (∏ e ∈ Sᶜ, x e)

/-- Multilinear expectation `F(x) = ∑_{S ⊆ E} P_x(S) w(S)`. -/
def deletionExpect {E : Type*} [Fintype E] [DecidableEq E]
    (w : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ S : Finset E, delProb x S * w S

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

/-- **Theorem 8 (Graph-Theoretic Independent-Deletion Theorem):**
On any finite connected multigraph `G` with minimum edge-cut `k ≥ 2`, deleting each
edge `e` independently with probability `q e ∈ [0, 1]` yields expected component excess
`E[κ(S) - 1] ≤ (2 / k) * ∑_e q_e^(k / 2)`. -/
theorem graph_independent_deletion_bound {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
    (G : FiniteMultigraph V E) (k : ℕ) (hk : 2 ≤ k) (hcut : MinCutGe G k)
    (q : E → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) :
    deletionExpect (compExcess G) q ≤ (2 / (k : ℝ)) * ∑ e : E, (q e) ^ ((k : ℝ) / 2) :=
  HalfIntegralTSP.FlatSkeletonTenSevenths.graph_independent_deletion_bound
    ⟨G.src, G.dst⟩ k hk hcut q hq0 hq1

end IndependentDeletion

/-! ### 5. Planar `87/61` Heavy-Charge Bound, Assembly, and Sharp `T_p` Ceiling -/

section Planar8761

/-- Mixture star parameter `z(λ) = 1/2 + λ/6` for `F_λ = (1 - λ) U + λ Z_E`. -/
def mixZ (lam : ℚ) : ℚ := 1 / 2 + lam / 6

/-- Mixture spanning-tree completion rate `β(λ) = 1/8 - λ/24` for `F_λ = (1 - λ) U + λ Z_E`. -/
def mixBeta (lam : ℚ) : ℚ := 1 / 8 - lam / 24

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

/-- Uniform heavy excess term `u_d = (d/2 - 1)/16 + 2^(⌊d/4⌋ - d)` for even `d ≥ 6`. -/
def uniformHeavyTerm (d : ℕ) : ℚ :=
  ((d : ℚ) / 2 - 1) / 16 + (1 / 2 : ℚ) ^ (d - d / 4)

/-- Exact cut-law excess `D_Z = (p - 1) / 2` on the `p`-part tripled-cycle quotient of `T_p`. -/
def Tp_D_Z (p : ℕ) : ℚ := ((p : ℚ) - 1) / 2

/-- Exact uniform excess `D_U = p/8 - 1/2 + (1/2)(3/4)^p` on the `p`-part quotient of `T_p`. -/
def Tp_D_U (p : ℕ) : ℚ := (p : ℚ) / 8 - 1 / 2 + (1 / 2) * (3 / 4 : ℚ) ^ p

/-- Rooted test excess `E_p(λ) = D_{F_λ}(T_p) - β(λ) · (3p)` on `T_p`. -/
def Tp_rootedExcess (p : ℕ) (lam : ℚ) : ℚ :=
  (1 - lam) * Tp_D_U p + lam * Tp_D_Z p - mixBeta lam * (3 * (p : ℚ))

/-- **Theorem 9 (Universal Paired-Complement Heavy-Charge Bound, Prop. 7.5):**
For every even heavy degree `d ≥ 6` and every even residual degree `u ≤ d`,
the paired-complement average charge `(h(u) + h(d - u)) / 2` is at most `B(d)`. -/
theorem paired_complement_heavy_charge_le_B {d u : ℕ}
    (hd6 : 6 ≤ d) (hdeven : Even d) (hu : u ≤ d) (hueven : Even u) :
    (heavyCharge u + heavyCharge (d - u)) / 2 ≤ heavyBudget d :=
  HalfIntegralTSP.PlanarEightySevenSixtyFirsts.paired_complement_heavy_charge_le_B
    hd6 hdeven hu hueven

/-- **Theorem 10 (Planar `87/61 = 10/7 - 1/427` Mixture Assembly at `λ = 27/61`):**
Combining the uniform quotient excess bound `D_U ≤ -5/16 + 3l/16 + ∑ u_{d_v}` and
the Edmonds `Z_E` cut-law bound `12 D_Z ≤ L l + ∑ B(d_v) - 41/6` proves
`D_{F_{27/61}} ≤ β(27/61) · (m - 4)` (with `β(27/61) = 13/122` and `2 - z(27/61) = 87/61`). -/
theorem planar_87_61_full_assembly {ι : Type*} (heavies : Finset ι) (d : ι → ℕ)
    (hd : ∀ v ∈ heavies, 6 ≤ d v) (l : ℕ) (D_U D_Z : ℚ)
    (hU : D_U ≤ -5 / 16 + 3 * (l : ℚ) / 16 + ∑ v ∈ heavies, uniformHeavyTerm (d v))
    (hZ : 12 * D_Z ≤ lightBudget * (l : ℚ) + (∑ v ∈ heavies, heavyBudget (d v)) - 41 / 6) :
    let lam : ℚ := 27 / 61
    let m : ℚ := 2 * (l : ℚ) + (∑ v ∈ heavies, (d v : ℚ)) / 2
    (1 - lam) * D_U + lam * D_Z ≤ mixBeta lam * (m - 4) :=
  HalfIntegralTSP.PlanarEightySevenSixtyFirsts.planar_87_61_full_assembly
    heavies d hd l D_U D_Z hU hZ

/-- **Theorem 11 (Sharp Arbitrary-Cut-Law Rooted Ceiling on `T_p`):**
On the plane atom family `T_p`, the rooted test fails for large `p` whenever
`1/2 < λ ≤ 1`, succeeds strictly for all `p ≥ 3` whenever `0 ≤ λ ≤ 1/2`, and
gives edge ratio `2 - z(1/2) = 17/12` at the threshold `λ = 1/2`. -/
theorem Tp_rooted_ceiling :
    (∀ lam : ℚ, 1 / 2 < lam → lam ≤ 1 → ∃ p : ℕ, 3 ≤ p ∧ 0 < Tp_rootedExcess p lam) ∧
    (∀ lam : ℚ, 0 ≤ lam → lam ≤ 1 / 2 → ∀ p : ℕ, 3 ≤ p → Tp_rootedExcess p lam < 0) ∧
    2 - mixZ (1 / 2) = 17 / 12 :=
  HalfIntegralTSP.PlanarEightySevenSixtyFirsts.Tp_rooted_ceiling

end Planar8761

/-! ### 6. Real-Valued Local Quadratic Corner-Transfer Inequality (Appendix B.3, Eq. (B.6)) -/

section CornerTransfer

/-- **Theorem 12 (Geometric Corner-Transfer Penalty Inequality over `ℝ`):**
For all real parameters `u, h, C, T, x_i, x_j, r_{ij}, r_{ji}` with `0 < h`, `4h ≤ u`,
`0 < C`, `r_{ij}, r_{ji} ∈ [0, 1]`, `T^2 = r_{ij} r_{ji}`, and
`r_{ij} x_j^2 = r_{ji} x_i^2 = T x_i x_j`, letting `p = x_i^2 + x_j^2` and
`P = ((1 - 2 r_{ij})^2 + (1 - 2 r_{ji})^2) / 4`, we have
`u T^2 - h P - 4 C T x_i x_j ≥ -h/2 - (C p - h)^2 / (u - 2h)`. -/
theorem corner_transfer_penalty_bound {u h C T xi xj rij rji : ℝ}
    (hh : 0 < h) (hu : 4 * h ≤ u) (hC : 0 < C)
    (hrij0 : 0 ≤ rij) (hrij1 : rij ≤ 1) (hrji0 : 0 ≤ rji) (hrji1 : rji ≤ 1)
    (hT2 : T ^ 2 = rij * rji)
    (hbal1 : rij * xj ^ 2 = T * xi * xj) (hbal2 : rji * xi ^ 2 = T * xi * xj) :
    let p : ℝ := xi ^ 2 + xj ^ 2
    let P : ℝ := ((1 - 2 * rij) ^ 2 + (1 - 2 * rji) ^ 2) / 4
    (-h / 2) - (C * p - h) ^ 2 / (u - 2 * h) ≤ u * T ^ 2 - h * P - 4 * C * T * xi * xj :=
  HalfIntegralTSP.GlobalCornerTransferAndOrder20.corner_transfer_penalty_bound
    hh hu hC hrij0 hrij1 hrji0 hrji1 hT2 hbal1 hbal2

end CornerTransfer

end PalomarHalfIntegralTSP
