module
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic

@[expose] public section

/-!
# Odd Near-Bipartite Parity Lock and the 9-Vertex Quartic Atom `A_9`

This module formalizes finite 4-regular simple graphs, even subgraphs, 2-factors,
and the odd near-bipartite obstruction to universal pair-uniform 2-factors:

1. **Exact Parity Identity (`exact_parity_identity_int`, `exact_parity_identity_rat`):**
   For any finite simple graph `A` and any vertex bipartition `V = X ⊔ Y`,
   `a(E(Y)) - a(E(X)) = |Y| - |X| + (1/2) (∑_{v ∈ Y} ε_v - ∑_{v ∈ X} ε_v)`,
   where `ε_v = deg_A(v) - 2`.
2. **Odd Near-Bipartite Lock Theorem (`OddNearBipartite.pointwise_lock`,
   `OddNearBipartite.no_two_factor_uses_locked_pairing`, `OddNearBipartite.zeta_ceiling`):**
   On every odd near-bipartite 4-regular graph (`V = {w} ⊔ X ⊔ Y'`, `X` independent,
   `E(Y) = {w y₁, w y₂}` with `Y = {w} ∪ Y'`):
   - every even subgraph using the non-crossing pairing `π* = {w y₁, w y₂ | w x₁, w x₂}`
     at `w` has at least one class-0 vertex (`deg_A(v) ∈ {0, 4}`) outside `w`;
   - consequently, NO 2-factor uses `π*` at `w`;
   - consequently, EVERY `S(ζ)` even-subgraph law satisfies `ζ ≤ 2(n - 1) / (3n - 2)`.
3. **Explicit 9-Vertex Simple Quartic Atom `A_9` (`A9_is_quartic_atom`,
   `A9_no_locked_two_factor`, `A9_zeta_le_sixteen_over_twentyfive`):**
   Constructs the 9-vertex, 18-edge simple quartic atom `A_9` (`A_9 - 8 ≅ K_{4,4} - 2 K_2`),
   proves all proper cuts have size `≥ 6`, proves no 2-factor realizes the locked pairing
   at vertex `8`, and proves every `S(ζ)` even-subgraph law on `A_9` satisfies
   `ζ ≤ 16/25 < 2/3`.
-/

open Finset

namespace HalfIntegralTSP.ApexBipartite

section GraphBasics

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
    every proper cut (`2 ≤ |S| ≤ n - 2`) has at least 6 edges. -/
def IsQuarticAtom (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsFourRegular G ∧ 5 ≤ Fintype.card V ∧
    ∀ S : Finset V, 2 ≤ S.card → S.card ≤ Fintype.card V - 2 → 6 ≤ cutCard G S

lemma cutCard_compl (A : SimpleGraph V) [DecidableRel A.Adj] (S : Finset V) :
    cutCard A Sᶜ = cutCard A S := by
  unfold cutCard
  congr 1
  ext e
  simp only [mem_filter, mem_compl]
  tauto

/-- For a non-diagonal pair `s(a, b)` (`a ≠ b`), the count of endpoints in `S` is
    `2` if both lie in `S`, `1` if one lies in `S` and one outside, and `0` otherwise. -/
lemma endpoint_count_sym2 {a b : V} (hab : a ≠ b) (S : Finset V) :
    (S.filter (fun v => v ∈ s(a, b))).card =
      (if ∀ u ∈ s(a, b), u ∈ S then 2 else 0) +
      (if (∃ u ∈ s(a, b), u ∈ S) ∧ (∃ u ∈ s(a, b), u ∉ S) then 1 else 0) := by
  have hfilt : S.filter (fun v => v ∈ s(a, b)) = ({a, b} : Finset V).filter (· ∈ S) := by
    ext v
    simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
    tauto
  rw [hfilt]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have h1 : ({a, b} : Finset V).filter (· ∈ S) = {a, b} := by
      ext v; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl) <;> simp [ha, hb]
    rw [h1, card_pair hab]
    simp [ha, hb]
  · have h1 : ({a, b} : Finset V).filter (· ∈ S) = {a} := by
      ext v; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hv⟩
        · rfl
        · exact absurd hv hb
      · rintro rfl; exact ⟨Or.inl rfl, ha⟩
    rw [h1, card_singleton]
    simp [ha, hb]
  · have h1 : ({a, b} : Finset V).filter (· ∈ S) = {b} := by
      ext v; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hv⟩
        · exact absurd hv ha
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hb⟩
    rw [h1, card_singleton]
    simp [ha, hb]
  · have h1 : ({a, b} : Finset V).filter (· ∈ S) = ∅ := by
      ext v; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hv⟩
      · exact ha hv
      · exact hb hv
    rw [h1, card_empty]
    simp [ha, hb]

/-- Handshaking identity restricted to any vertex subset `S`:
    `∑_{v ∈ S} deg_A(v) = 2 * internalEdges A S + cutCard A S`. -/
theorem sum_degree_subset (A : SimpleGraph V) [DecidableRel A.Adj] (S : Finset V) :
    ∑ v ∈ S, A.degree v = 2 * internalEdges A S + cutCard A S := by
  have hdeg : ∀ v : V, A.degree v = (A.edgeFinset.filter (fun e => v ∈ e)).card := by
    intro v
    rw [← A.card_incidenceFinset_eq_degree v]
    congr 1
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  calc
    ∑ v ∈ S, A.degree v
        = ∑ v ∈ S, ∑ e ∈ A.edgeFinset, if v ∈ e then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [hdeg v, card_filter]
    _ = ∑ e ∈ A.edgeFinset, ∑ v ∈ S, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ A.edgeFinset, (S.filter (fun v => v ∈ e)).card := by
          refine sum_congr rfl fun e _ => ?_
          rw [card_filter]
    _ = ∑ e ∈ A.edgeFinset,
          ((if ∀ u ∈ e, u ∈ S then 2 else 0) +
           (if (∃ u ∈ e, u ∈ S) ∧ (∃ u ∈ e, u ∉ S) then 1 else 0)) := by
          refine sum_congr rfl fun e he => ?_
          rcases e with ⟨a, b⟩
          have hadj : A.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          exact endpoint_count_sym2 hadj.ne S
    _ = (∑ e ∈ A.edgeFinset, if ∀ u ∈ e, u ∈ S then 2 else 0) +
        (∑ e ∈ A.edgeFinset, if (∃ u ∈ e, u ∈ S) ∧ (∃ u ∈ e, u ∉ S) then 1 else 0) :=
          sum_add_distrib
    _ = 2 * internalEdges A S + cutCard A S := by
          unfold internalEdges cutCard
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm,
              ← sum_filter, sum_const, smul_eq_mul, mul_one]

/-- **Exact Parity Identity (Integer Form):**
    For any finite simple graph `A` and any vertex bipartition `Y` and `Yᶜ`,
    `2 * (internalEdges A Y - internalEdges A Yᶜ) = 2 * (|Y| - |Yᶜ|) + ∑_Y ε_v - ∑_{Yᶜ} ε_v`. -/
theorem exact_parity_identity_int (A : SimpleGraph V) [DecidableRel A.Adj] (Y : Finset V) :
    2 * ((internalEdges A Y : ℤ) - (internalEdges A Yᶜ : ℤ)) =
      2 * ((Y.card : ℤ) - (Yᶜ.card : ℤ)) +
      (∑ v ∈ Y, eps A v) - (∑ v ∈ Yᶜ, eps A v) := by
  have hY : (∑ v ∈ Y, (A.degree v : ℤ)) = 2 * (internalEdges A Y : ℤ) + (cutCard A Y : ℤ) := by
    exact_mod_cast sum_degree_subset A Y
  have hX : (∑ v ∈ Yᶜ, (A.degree v : ℤ)) = 2 * (internalEdges A Yᶜ : ℤ) + (cutCard A Yᶜ : ℤ) := by
    exact_mod_cast sum_degree_subset A Yᶜ
  have hcutZ : (cutCard A Yᶜ : ℤ) = (cutCard A Y : ℤ) := by exact_mod_cast cutCard_compl A Y
  have hepsY : ∑ v ∈ Y, eps A v = (∑ v ∈ Y, (A.degree v : ℤ)) - 2 * (Y.card : ℤ) := by
    unfold eps
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have hepsX : ∑ v ∈ Yᶜ, eps A v = (∑ v ∈ Yᶜ, (A.degree v : ℤ)) - 2 * (Yᶜ.card : ℤ) := by
    unfold eps
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Exact Parity Identity (Rational Form):**
    `a(E(Y)) - a(E(Yᶜ)) = |Y| - |Yᶜ| + (1/2) * (∑_{v ∈ Y} ε_v - ∑_{v ∈ Yᶜ} ε_v)`. -/
theorem exact_parity_identity_rat (A : SimpleGraph V) [DecidableRel A.Adj] (Y : Finset V) :
    (internalEdges A Y : ℚ) - (internalEdges A Yᶜ : ℚ) =
      (Y.card : ℚ) - (Yᶜ.card : ℚ) +
      (1 / 2 : ℚ) * ((∑ v ∈ Y, (eps A v : ℚ)) - (∑ v ∈ Yᶜ, (eps A v : ℚ))) := by
  have hZ := exact_parity_identity_int A Y
  have hQ : (2 : ℚ) * ((internalEdges A Y : ℚ) - (internalEdges A Yᶜ : ℚ)) =
      2 * ((Y.card : ℚ) - (Yᶜ.card : ℚ)) +
      (∑ v ∈ Y, (eps A v : ℚ)) - (∑ v ∈ Yᶜ, (eps A v : ℚ)) := by
    exact_mod_cast hZ
  linarith

omit [DecidableEq V] in
lemma even_subgraph_degree_cases {G A : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel A.Adj]
    (hG : IsFourRegular G) (hA : IsEvenSubgraph G A) (v : V) :
    A.degree v = 0 ∨ A.degree v = 2 ∨ A.degree v = 4 := by
  have hle : A.degree v ≤ 4 := by
    calc
      A.degree v ≤ G.degree v := SimpleGraph.degree_le_of_le hA.1
      _ = 4 := hG v
  rcases hA.2 v with ⟨k, hk⟩
  omega

omit [DecidableEq V] in
lemma abs_eps_eq_two_of_even {G A : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel A.Adj]
    (hG : IsFourRegular G) (hA : IsEvenSubgraph G A) (v : V) :
    |eps A v| = if isClassZero A v then 2 else 0 := by
  unfold eps isClassZero
  rcases even_subgraph_degree_cases hG hA v with h0 | h2 | h4
  · simp [h0]
  · simp [h2]
  · simp [h4]

end GraphBasics

section OddNearBipartiteLock

variable {V : Type*} [Fintype V] [DecidableEq V]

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

/-- The non-crossing pairing `π* = {{w y₁, w y₂}, {w x₁, w x₂}}` at `w`:
    `A` has degree 2 at `w` and either selects both `{w y₁, w y₂}` or omits both. -/
def usesLockedPairing (A : SimpleGraph V) [DecidableRel A.Adj] (w y₁ y₂ : V) : Prop :=
  A.degree w = 2 ∧ ((A.Adj w y₁ ∧ A.Adj w y₂) ∨ (¬ A.Adj w y₁ ∧ ¬ A.Adj w y₂))

instance instDecidableUsesLockedPairing (A : SimpleGraph V) [DecidableRel A.Adj] (w y₁ y₂ : V) :
    Decidable (usesLockedPairing A w y₁ y₂) :=
  inferInstanceAs
    (Decidable (A.degree w = 2 ∧ ((A.Adj w y₁ ∧ A.Adj w y₂) ∨ (¬ A.Adj w y₁ ∧ ¬ A.Adj w y₂))))

namespace OddNearBipartite

variable {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}

/-- The augmented side `Y = {w} ∪ Y'`. -/
def Y (h : OddNearBipartite G w) : Finset V := insert w h.Y'

lemma Y_compl_eq_X (h : OddNearBipartite G w) : h.Yᶜ = h.X := by
  ext v
  simp only [Y, mem_compl, mem_insert]
  have hv : v ∈ insert w (h.X ∪ h.Y') := by rw [h.hcover]; exact mem_univ v
  simp only [mem_insert, mem_union] at hv
  constructor
  · intro hnot
    push Not at hnot
    rcases hv with rfl | hx | hy
    · exact absurd rfl hnot.1
    · exact hx
    · exact absurd hy hnot.2
  · intro hx
    push Not
    exact ⟨fun hEq => h.hwX (hEq ▸ hx), Finset.disjoint_left.mp h.hdisj hx⟩

lemma internalEdges_X_eq_zero (h : OddNearBipartite G w)
    {A : SimpleGraph V} [DecidableRel A.Adj] (hAG : A ≤ G) :
    internalEdges A h.X = 0 := by
  unfold internalEdges
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he hall
  rcases e with ⟨a, b⟩
  have hadj : G.Adj a b := hAG (SimpleGraph.mem_edgeFinset.mp he)
  exact h.hX_indep a (hall a (by simp)) b (hall b (by simp)) hadj

lemma sym2_pair_ne (h : OddNearBipartite G w) :
    s(w, h.y₁) ≠ s(w, h.y₂) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h12⟩ | ⟨hw2, _⟩
  · exact h.hyne h12
  · let S := h.Y'
    have h1 : w ∉ S := h.hwY'
    have h2 : h.y₂ ∈ S := h.hy₂
    exact h1 (hw2.symm ▸ h2)

lemma internalEdges_G_Y_eq_two (h : OddNearBipartite G w) :
    internalEdges G h.Y = 2 := by
  unfold internalEdges
  have hfilt :
      G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ h.Y) = {s(w, h.y₁), s(w, h.y₂)} := by
    ext e
    rcases e with ⟨a, b⟩
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, mem_insert, mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨hadj, hall⟩
      have ha : a ∈ h.Y := hall a (by simp)
      have hb : b ∈ h.Y := hall b (by simp)
      have hiff := (h.hY_edges a ha b hb).mp hadj
      rcases hiff with ⟨ha', hb' | hb'⟩ | ⟨hb', ha' | ha'⟩
      · exact Or.inl (Or.inl ⟨ha', hb'⟩)
      · exact Or.inr (Or.inl ⟨ha', hb'⟩)
      · exact Or.inl (Or.inr ⟨ha', hb'⟩)
      · exact Or.inr (Or.inr ⟨ha', hb'⟩)
    · rintro ((⟨ha', hb'⟩ | ⟨ha', hb'⟩) | (⟨ha', hb'⟩ | ⟨ha', hb'⟩))
      · rw [ha', hb']
        refine ⟨(h.hY_edges w (mem_insert_self w h.Y') h.y₁ (mem_insert_of_mem h.hy₁)).mpr
          (Or.inl ⟨rfl, Or.inl rfl⟩), fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with hu' | hu'
        · rw [hu']; exact mem_insert_self w h.Y'
        · rw [hu']; exact mem_insert_of_mem h.hy₁
      · rw [ha', hb']
        refine ⟨(h.hY_edges h.y₁ (mem_insert_of_mem h.hy₁) w (mem_insert_self w h.Y')).mpr
          (Or.inr ⟨rfl, Or.inl rfl⟩), fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with hu' | hu'
        · rw [hu']; exact mem_insert_of_mem h.hy₁
        · rw [hu']; exact mem_insert_self w h.Y'
      · rw [ha', hb']
        refine ⟨(h.hY_edges w (mem_insert_self w h.Y') h.y₂ (mem_insert_of_mem h.hy₂)).mpr
          (Or.inl ⟨rfl, Or.inr rfl⟩), fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with hu' | hu'
        · rw [hu']; exact mem_insert_self w h.Y'
        · rw [hu']; exact mem_insert_of_mem h.hy₂
      · rw [ha', hb']
        refine ⟨(h.hY_edges h.y₂ (mem_insert_of_mem h.hy₂) w (mem_insert_self w h.Y')).mpr
          (Or.inr ⟨rfl, Or.inr rfl⟩), fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with hu' | hu'
        · rw [hu']; exact mem_insert_of_mem h.hy₂
        · rw [hu']; exact mem_insert_self w h.Y'
  rw [hfilt, card_pair h.sym2_pair_ne]

/-- Every odd near-bipartite 4-regular graph automatically satisfies `|Y| = |X| + 1`,
    `|Y'| = |X|`, and `|V| = 2 |X| + 1` (odd order). -/
theorem card_Y_eq_card_X_add_one (h : OddNearBipartite G w) :
    h.Y.card = h.X.card + 1 ∧ h.Y'.card = h.X.card ∧ Fintype.card V = 2 * h.X.card + 1 := by
  have hpar := exact_parity_identity_int G h.Y
  rw [h.Y_compl_eq_X, h.internalEdges_X_eq_zero le_rfl, h.internalEdges_G_Y_eq_two] at hpar
  have heps : ∀ v : V, eps G v = 2 := fun v => by unfold eps; rw [h.fourReg v]; norm_num
  simp only [heps, sum_const, nsmul_eq_mul] at hpar
  have hYX : h.Y.card = h.X.card + 1 := by omega
  have hY'card : h.Y.card = h.Y'.card + 1 := card_insert_of_notMem h.hwY'
  have hVcard : Fintype.card V = h.Y.card + h.X.card := by
    have := card_add_card_compl h.Y
    rw [h.Y_compl_eq_X] at this
    exact this.symm
  exact ⟨hYX, by omega, by omega⟩

lemma internalEdges_A_Y_of_locked (h : OddNearBipartite G w)
    {A : SimpleGraph V} [DecidableRel A.Adj] (hAG : A ≤ G)
    (hlock : usesLockedPairing A w h.y₁ h.y₂) :
    internalEdges A h.Y = 0 ∨ internalEdges A h.Y = 2 := by
  unfold internalEdges
  rcases hlock.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    have hfilt :
        A.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ h.Y) = {s(w, h.y₁), s(w, h.y₂)} := by
      ext e
      rcases e with ⟨a, b⟩
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, mem_insert, mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hall⟩
        have hiff := (h.hY_edges a (hall a (by simp)) b (hall b (by simp))).mp (hAG hadj)
        rcases hiff with ⟨ha', hb' | hb'⟩ | ⟨hb', ha' | ha'⟩
        · exact Or.inl (Or.inl ⟨ha', hb'⟩)
        · exact Or.inr (Or.inl ⟨ha', hb'⟩)
        · exact Or.inl (Or.inr ⟨ha', hb'⟩)
        · exact Or.inr (Or.inr ⟨ha', hb'⟩)
      · rintro ((⟨ha', hb'⟩ | ⟨ha', hb'⟩) | (⟨ha', hb'⟩ | ⟨ha', hb'⟩))
        · rw [ha', hb']
          refine ⟨h1, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with hu' | hu'
          · rw [hu']; exact mem_insert_self w h.Y'
          · rw [hu']; exact mem_insert_of_mem h.hy₁
        · rw [ha', hb']
          refine ⟨h1.symm, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with hu' | hu'
          · rw [hu']; exact mem_insert_of_mem h.hy₁
          · rw [hu']; exact mem_insert_self w h.Y'
        · rw [ha', hb']
          refine ⟨h2, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with hu' | hu'
          · rw [hu']; exact mem_insert_self w h.Y'
          · rw [hu']; exact mem_insert_of_mem h.hy₂
        · rw [ha', hb']
          refine ⟨h2.symm, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with hu' | hu'
          · rw [hu']; exact mem_insert_of_mem h.hy₂
          · rw [hu']; exact mem_insert_self w h.Y'
    rw [hfilt, card_pair h.sym2_pair_ne]
  · left
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he hall
    rcases e with ⟨a, b⟩
    have hadj : A.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    have hiff := (h.hY_edges a (hall a (by simp)) b (hall b (by simp))).mp (hAG hadj)
    rcases hiff with ⟨ha', hb' | hb'⟩ | ⟨hb', ha' | ha'⟩
    · rw [ha', hb'] at hadj; exact h1 hadj
    · rw [ha', hb'] at hadj; exact h2 hadj
    · rw [ha', hb'] at hadj; exact h1 hadj.symm
    · rw [ha', hb'] at hadj; exact h2 hadj.symm

/-- **Odd Near-Bipartite Pointwise Lock Theorem:**
    Every even subgraph `A` of `G` that uses the non-crossing pairing `π*` at `w`
    must have at least one class-0 vertex (`deg_A(v) ∈ {0, 4}`) among `V \ {w}`. -/
theorem pointwise_lock (h : OddNearBipartite G w)
    {A : SimpleGraph V} [DecidableRel A.Adj]
    (hA : IsEvenSubgraph G A) (hlock : usesLockedPairing A w h.y₁ h.y₂) :
    1 ≤ ((Finset.univ.erase w).filter (fun v => isClassZero A v)).card := by
  have hpar := exact_parity_identity_int A h.Y
  rw [h.Y_compl_eq_X, h.internalEdges_X_eq_zero hA.1] at hpar
  have hYX : (h.Y.card : ℤ) - (h.X.card : ℤ) = 1 := by
    have := h.card_Y_eq_card_X_add_one.1
    omega
  have hepsw : eps A w = 0 := by
    unfold eps
    rw [hlock.1]
    norm_num
  have hsumY : ∑ v ∈ h.Y, eps A v = ∑ v ∈ h.Y', eps A v := by
    unfold Y
    rw [sum_insert h.hwY', hepsw, zero_add]
  rw [hYX, hsumY] at hpar
  have hint := h.internalEdges_A_Y_of_locked hA.1 hlock
  have habs_eq : |(∑ v ∈ h.Y', eps A v) - (∑ v ∈ h.X, eps A v)| = 2 := by
    rcases hint with h0 | h2
    · rw [h0] at hpar
      have : (∑ v ∈ h.Y', eps A v) - (∑ v ∈ h.X, eps A v) = -2 := by omega
      rw [this]; norm_num
    · rw [h2] at hpar
      have : (∑ v ∈ h.Y', eps A v) - (∑ v ∈ h.X, eps A v) = 2 := by omega
      rw [this]; norm_num
  have htri : |(∑ v ∈ h.Y', eps A v) - (∑ v ∈ h.X, eps A v)| ≤
      (∑ v ∈ h.Y', |eps A v|) + (∑ v ∈ h.X, |eps A v|) := by
    calc
      |(∑ v ∈ h.Y', eps A v) - (∑ v ∈ h.X, eps A v)|
          ≤ |∑ v ∈ h.Y', eps A v| + |∑ v ∈ h.X, eps A v| := abs_sub _ _
      _ ≤ (∑ v ∈ h.Y', |eps A v|) + (∑ v ∈ h.X, |eps A v|) :=
          add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
  have hunion : h.X ∪ h.Y' = Finset.univ.erase w := by
    ext v
    simp only [mem_union, mem_erase, mem_univ, and_true]
    constructor
    · rintro (hx | hy) hEq
      · exact h.hwX (hEq ▸ hx)
      · exact h.hwY' (hEq ▸ hy)
    · intro hne
      have hv : v ∈ insert w (h.X ∪ h.Y') := by rw [h.hcover]; exact mem_univ v
      rcases mem_insert.mp hv with rfl | hxy
      · exact absurd rfl hne
      · exact mem_union.mp hxy
  have hsum_abs :
      (∑ v ∈ h.Y', |eps A v|) + (∑ v ∈ h.X, |eps A v|) =
        2 * (((Finset.univ.erase w).filter (fun v => isClassZero A v)).card : ℤ) := by
    rw [add_comm, ← sum_union h.hdisj, hunion]
    have hpt : ∀ v ∈ Finset.univ.erase w,
        |eps A v| = if isClassZero A v then (2 : ℤ) else 0 := fun v _ =>
      abs_eps_eq_two_of_even h.fourReg hA v
    rw [sum_congr rfl hpt, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  omega

/-- **No 2-Factor Uses the Locked Pairing:**
    On every odd near-bipartite 4-regular graph, zero 2-factors use `π*` at `w`. -/
theorem no_two_factor_uses_locked_pairing (h : OddNearBipartite G w)
    {A : SimpleGraph V} [DecidableRel A.Adj]
    (hTF : IsTwoFactor G A) :
    ¬ usesLockedPairing A w h.y₁ h.y₂ := by
  intro hlock
  have hEven : IsEvenSubgraph G A := ⟨hTF.1, fun v => by rw [hTF.2 v]; exact ⟨1, rfl⟩⟩
  have hge := h.pointwise_lock hEven hlock
  have hempty : (Finset.univ.erase w).filter (fun v => isClassZero A v) = ∅ := by
    rw [filter_eq_empty_iff]
    intro v _ hcz
    unfold isClassZero at hcz
    have := hTF.2 v
    omega
  rw [hempty, card_empty] at hge
  omega

/-- **Universal `S(ζ)` Ceiling on Odd Near-Bipartite Graphs:**
    Every `S(ζ)` even-subgraph distribution on an `n`-vertex odd near-bipartite
    4-regular graph satisfies `ζ ≤ 2(n - 1) / (3n - 2)`. -/
theorem zeta_ceiling (h : OddNearBipartite G w)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → SimpleGraph V) [∀ i, DecidableRel (A i).Adj]
    (hEven : ∀ i, IsEvenSubgraph G (A i))
    (μ : ι → ℚ) (hμ_nonneg : ∀ i, 0 ≤ μ i)
    (ζ : ℚ)
    (hLocked : ζ / 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => usesLockedPairing (A i) w h.y₁ h.y₂), μ i)
    (hClassZero : ∀ v ∈ Finset.univ.erase w,
      ∑ i ∈ Finset.univ.filter (fun i => isClassZero (A i) v), μ i ≤ 1 - 3 * ζ / 2) :
    ζ ≤ (2 * ((Fintype.card V : ℚ) - 1)) / (3 * (Fintype.card V : ℚ) - 2) := by
  have hpt : ∀ i : ι,
      (if usesLockedPairing (A i) w h.y₁ h.y₂ then μ i else 0) ≤
      ∑ v ∈ Finset.univ.erase w, (if isClassZero (A i) v then μ i else 0) := by
    intro i
    by_cases hlock : usesLockedPairing (A i) w h.y₁ h.y₂
    · simp only [hlock, ↓reduceIte]
      have hcard := h.pointwise_lock (hEven i) hlock
      have hsum :
          ∑ v ∈ Finset.univ.erase w, (if isClassZero (A i) v then μ i else 0) =
            (((Finset.univ.erase w).filter (fun v => isClassZero (A i) v)).card : ℚ) * μ i := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hsum]
      have hcardQ : (1 : ℚ) ≤
          (((Finset.univ.erase w).filter (fun v => isClassZero (A i) v)).card : ℚ) := by
        exact_mod_cast hcard
      nlinarith [hμ_nonneg i]
    · simp only [hlock, ↓reduceIte]
      exact sum_nonneg fun v _ => by split_ifs <;> [exact hμ_nonneg i; exact le_rfl]
  have hsum_ineq :
      (∑ i : ι, (if usesLockedPairing (A i) w h.y₁ h.y₂ then μ i else 0)) ≤
      ∑ v ∈ Finset.univ.erase w, ∑ i : ι, (if isClassZero (A i) v then μ i else 0) := by
    calc
      ∑ i : ι, (if usesLockedPairing (A i) w h.y₁ h.y₂ then μ i else 0)
          ≤ ∑ i : ι, ∑ v ∈ Finset.univ.erase w, (if isClassZero (A i) v then μ i else 0) :=
            sum_le_sum fun i _ => hpt i
      _ = ∑ v ∈ Finset.univ.erase w, ∑ i : ι, (if isClassZero (A i) v then μ i else 0) :=
            sum_comm
  have hLHS :
      ζ / 2 ≤ ∑ i : ι, (if usesLockedPairing (A i) w h.y₁ h.y₂ then μ i else 0) := by
    simpa [sum_filter] using hLocked
  have hRHS :
      (∑ v ∈ Finset.univ.erase w, ∑ i : ι, (if isClassZero (A i) v then μ i else 0)) ≤
        ((Fintype.card V : ℚ) - 1) * (1 - 3 * ζ / 2) := by
    calc
      ∑ v ∈ Finset.univ.erase w, ∑ i : ι, (if isClassZero (A i) v then μ i else 0)
          ≤ ∑ v ∈ Finset.univ.erase w, (1 - 3 * ζ / 2) := by
            refine sum_le_sum fun v hv => ?_
            simpa [sum_filter] using hClassZero v hv
      _ = ((Finset.univ.erase w).card : ℚ) * (1 - 3 * ζ / 2) := by
            rw [sum_const, nsmul_eq_mul]
      _ = ((Fintype.card V : ℚ) - 1) * (1 - 3 * ζ / 2) := by
            have hcard : (Finset.univ.erase w).card = Fintype.card V - 1 := by
              rw [card_erase_of_mem (mem_univ w), card_univ]
            have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
            rw [hcard, Nat.cast_sub hpos, Nat.cast_one]
  have hcomb : ζ / 2 ≤ ((Fintype.card V : ℚ) - 1) * (1 - 3 * ζ / 2) :=
    le_trans hLHS (le_trans hsum_ineq hRHS)
  have hVpos : (1 : ℚ) ≤ (Fintype.card V : ℚ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨w⟩)
  have hdenom : 0 < 3 * (Fintype.card V : ℚ) - 2 := by linarith
  rw [le_div_iff₀ hdenom]
  linarith

end OddNearBipartite

end OddNearBipartiteLock

section AtomA9

/-! ### Explicit 9-Vertex Simple Quartic Atom `A_9` (`K_{4,4} - 2 K_2` plus apex `8`) -/

/-- Adjacency relation of the 9-vertex simple quartic atom `A_9`:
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

theorem A9_four_regular : IsFourRegular A9 := by
  intro v
  revert v
  decide

theorem A9_edge_count : A9.edgeFinset.card = 18 := by
  decide

/-- `A_9` is 3-colorable (`X = {0,1,2,3}`, `Y' = {4,5,6,7}`, `{8}`), hence `K_4`-free. -/
theorem A9_no_K4 (a b c d : Fin 9)
    (hab : A9.Adj a b) (hac : A9.Adj a c) (had : A9.Adj a d)
    (hbc : A9.Adj b c) (hbd : A9.Adj b d) (hcd : A9.Adj c d) : False := by
  let col : Fin 9 → Fin 3 := fun x =>
    if x.val < 4 then 0 else if x.val < 8 then 1 else 2
  have hcol : ∀ u v : Fin 9, A9.Adj u v → col u ≠ col v := by
    decide
  have h1 := hcol a b hab
  have h2 := hcol a c hac
  have h3 := hcol a d had
  have h4 := hcol b c hbc
  have h5 := hcol b d hbd
  have h6 := hcol c d hcd
  omega

/-- Double-counting formula for `2 * internalEdges`: summing internal neighbor counts
    over `S` counts each internal edge twice. -/
lemma two_mul_internalEdges_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * internalEdges G S = ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card := by
  have hcut : cutCard G S = ∑ u ∈ S, (Sᶜ.filter (fun v => G.Adj u v)).card := by
    unfold cutCard
    have h1 : ∀ u ∈ S, (Sᶜ.filter (fun v => G.Adj u v)).card =
        (G.edgeFinset.filter (fun e => u ∈ e ∧ ∃ v ∈ e, v ∉ S)).card := by
      intro u hu
      refine Finset.card_bij (fun v _ => s(u, v)) ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, mem_compl] at hv
        simp only [mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hv.2, by simp, ⟨v, by simp, hv.1⟩⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [mem_filter, mem_compl] at hv₁ hv₂
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨huv, _⟩
        · exact h
        · exact absurd (huv ▸ hu) hv₂.1
      · intro e he
        simp only [mem_filter, SimpleGraph.mem_edgeFinset] at he
        rcases e with ⟨a, b⟩
        rcases Sym2.mem_iff.mp he.2.1 with hua | hub
        · subst hua
          rcases he.2.2 with ⟨v, hv, hvS⟩
          rcases Sym2.mem_iff.mp hv with hvu | hvb
          · exact absurd (hvu ▸ hu) hvS
          · subst hvb
            exact ⟨v, mem_filter.mpr ⟨mem_compl.mpr hvS, he.1⟩, rfl⟩
        · subst hub
          rcases he.2.2 with ⟨v, hv, hvS⟩
          rcases Sym2.mem_iff.mp hv with hva | hvu
          · subst hva
            exact ⟨v, mem_filter.mpr ⟨mem_compl.mpr hvS, he.1.symm⟩, Sym2.eq_swap⟩
          · exact absurd (hvu ▸ hu) hvS
    calc
      (G.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ S) ∧ (∃ u ∈ e, u ∉ S))).card
          = ∑ e ∈ G.edgeFinset,
              (if (∃ u ∈ e, u ∈ S) ∧ (∃ u ∈ e, u ∉ S) then 1 else 0) := by
            rw [card_filter]
      _ = ∑ e ∈ G.edgeFinset,
              ∑ u ∈ S, (if u ∈ e ∧ ∃ v ∈ e, v ∉ S then 1 else 0) := by
            refine sum_congr rfl fun e _ => ?_
            rcases e with ⟨a, b⟩
            by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
            · simp [ha, hb]
            · have hR : S.filter (fun u => u ∈ s(a, b) ∧ ∃ v ∈ s(a, b), v ∉ S) = {a} := by
                ext u
                simp only [mem_filter, Sym2.mem_iff, mem_singleton]
                constructor
                · rintro ⟨huS, rfl | rfl, _⟩
                  · rfl
                  · exact absurd huS hb
                · rintro rfl
                  exact ⟨ha, Or.inl rfl, ⟨b, Or.inr rfl, hb⟩⟩
              rw [← card_filter, hR, card_singleton]
              simp [ha, hb]
            · have hR : S.filter (fun u => u ∈ s(a, b) ∧ ∃ v ∈ s(a, b), v ∉ S) = {b} := by
                ext u
                simp only [mem_filter, Sym2.mem_iff, mem_singleton]
                constructor
                · rintro ⟨huS, rfl | rfl, _⟩
                  · exact absurd huS ha
                  · rfl
                · rintro rfl
                  exact ⟨hb, Or.inr rfl, ⟨a, Or.inl rfl, ha⟩⟩
              rw [← card_filter, hR, card_singleton]
              simp [ha, hb]
            · simp only [ha, hb, Sym2.mem_iff, or_self, ↓reduceIte,
                exists_eq_or_imp, exists_eq_left, not_false_eq_true, and_true]
              rw [← card_filter]
              symm
              rw [card_eq_zero, filter_eq_empty_iff]
              rintro x hx (rfl | rfl) <;> contradiction
      _ = ∑ u ∈ S, ∑ e ∈ G.edgeFinset, (if u ∈ e ∧ ∃ v ∈ e, v ∉ S then 1 else 0) := sum_comm
      _ = ∑ u ∈ S, (G.edgeFinset.filter (fun e => u ∈ e ∧ ∃ v ∈ e, v ∉ S)).card := by
            refine sum_congr rfl fun u _ => by rw [card_filter]
      _ = ∑ u ∈ S, (Sᶜ.filter (fun v => G.Adj u v)).card := by
            exact sum_congr rfl fun u hu => (h1 u hu).symm
  have hdeg : ∀ u ∈ S,
      G.degree u = (S.filter (fun v => G.Adj u v)).card + (Sᶜ.filter (fun v => G.Adj u v)).card := by
    intro u _
    have hsplit : (Finset.univ.filter (fun v => G.Adj u v)) =
        (S.filter (fun v => G.Adj u v)) ∪ (Sᶜ.filter (fun v => G.Adj u v)) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl]; tauto
    have hdisj : Disjoint (S.filter (fun v => G.Adj u v)) (Sᶜ.filter (fun v => G.Adj u v)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    have hcard_univ : G.degree u = (Finset.univ.filter (fun v => G.Adj u v)).card := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1; ext v; simp
    rw [hcard_univ, hsplit, card_union_of_disjoint hdisj]
  have hsum := sum_degree_subset G S
  have hsum2 : ∑ u ∈ S, G.degree u =
      (∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card) +
      (∑ u ∈ S, (Sᶜ.filter (fun v => G.Adj u v)).card) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl hdeg
  omega

/-- Because `A_9` is 3-colorable, every subset `S` of size 2, 3, or 4 satisfies
    `2 * internalEdges A9 S ≤ 2`, `≤ 6`, or `≤ 10`, respectively. -/
lemma internalEdges_A9_le_of_small {S : Finset (Fin 9)} :
    (S.card = 2 → internalEdges A9 S ≤ 1) ∧
    (S.card = 3 → internalEdges A9 S ≤ 3) ∧
    (S.card = 4 → internalEdges A9 S ≤ 5) := by
  have hbound_u : ∀ u ∈ S, (S.filter (fun v => A9.Adj u v)).card ≤ S.card - 1 := by
    intro u hu
    calc
      (S.filter (fun v => A9.Adj u v)).card ≤ (S.erase u).card := by
        refine card_le_card fun v hv => ?_
        simp only [mem_filter] at hv
        exact mem_erase.mpr ⟨hv.2.ne.symm, hv.1⟩
      _ = S.card - 1 := card_erase_of_mem hu
  refine ⟨?_, ?_, ?_⟩
  · intro h2
    have h := two_mul_internalEdges_eq_sum A9 S
    have hsum : ∑ u ∈ S, (S.filter (fun v => A9.Adj u v)).card ≤ ∑ _u ∈ S, 1 :=
      sum_le_sum fun u hu => by have := hbound_u u hu; omega
    simp only [sum_const, smul_eq_mul, mul_one] at hsum
    omega
  · intro h3
    have h := two_mul_internalEdges_eq_sum A9 S
    have hsum : ∑ u ∈ S, (S.filter (fun v => A9.Adj u v)).card ≤ ∑ _u ∈ S, 2 :=
      sum_le_sum fun u hu => by have := hbound_u u hu; omega
    simp only [sum_const, smul_eq_mul] at hsum
    omega
  · intro h4
    let col : Fin 9 → Fin 3 := fun x =>
      if x.val < 4 then 0 else if x.val < 8 then 1 else 2
    have hcol : ∀ u v : Fin 9, A9.Adj u v → col u ≠ col v := by decide
    have hlt : (Finset.univ : Finset (Fin 3)).card < S.card := by simp [h4]
    obtain ⟨x, hxS, y, hyS, hxy, hcol_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun u _ => mem_univ (col u))
    have hnotadj_xy : ¬ A9.Adj x y := fun hadj => hcol x y hadj hcol_eq
    have hnotadj_yx : ¬ A9.Adj y x := fun hadj => hnotadj_xy hadj.symm
    have hx_le : (S.filter (fun v => A9.Adj x v)).card ≤ 2 := by
      have hsub : S.filter (fun v => A9.Adj x v) ⊆ (S.erase x).erase y := by
        intro v hv
        simp only [mem_filter] at hv
        refine mem_erase.mpr ⟨fun hvy => hnotadj_xy (hvy ▸ hv.2),
          mem_erase.mpr ⟨hv.2.ne.symm, hv.1⟩⟩
      have hcard_er : ((S.erase x).erase y).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyS⟩), card_erase_of_mem hxS, h4]
      exact le_trans (card_le_card hsub) (le_of_eq hcard_er)
    have hy_le : (S.filter (fun v => A9.Adj y v)).card ≤ 2 := by
      have hsub : S.filter (fun v => A9.Adj y v) ⊆ (S.erase y).erase x := by
        intro v hv
        simp only [mem_filter] at hv
        refine mem_erase.mpr ⟨fun hvx => hnotadj_yx (hvx ▸ hv.2),
          mem_erase.mpr ⟨hv.2.ne.symm, hv.1⟩⟩
      have hcard_er : ((S.erase y).erase x).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy, hxS⟩), card_erase_of_mem hyS, h4]
      exact le_trans (card_le_card hsub) (le_of_eq hcard_er)
    have h := two_mul_internalEdges_eq_sum A9 S
    have hsum : ∑ u ∈ S, (S.filter (fun v => A9.Adj u v)).card ≤
        ∑ u ∈ S, (if u = x ∨ u = y then 2 else 3) := by
      refine sum_le_sum fun u hu => ?_
      by_cases hux : u = x
      · subst hux; simp [hx_le]
      · by_cases huy : u = y
        · subst huy; simp [hy_le]
        · simp only [hux, huy, or_self, ↓reduceIte]
          have := hbound_u u hu; omega
    have hsum_val : (∑ u ∈ S, if u = x ∨ u = y then 2 else 3) = 10 := by
      have hpair : ({x, y} : Finset (Fin 9)) ⊆ S := by
        intro u hu; rcases mem_insert.mp hu with rfl | hu'
        · exact hxS
        · rw [mem_singleton.mp hu']; exact hyS
      have hsplit : ∑ u ∈ S, (if u = x ∨ u = y then 2 else 3) =
          (∑ u ∈ S.filter (fun u => u = x ∨ u = y), 2) +
          (∑ u ∈ S.filter (fun u => ¬ (u = x ∨ u = y)), 3) := by
        rw [← sum_filter_add_sum_filter_not S (fun u => u = x ∨ u = y)]
        congr 1
        · exact sum_congr rfl fun u hu => by simp [(mem_filter.mp hu).2]
        · exact sum_congr rfl fun u hu => by simp [(mem_filter.mp hu).2]
      have hf1 : S.filter (fun u => u = x ∨ u = y) = {x, y} := by
        ext u; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl) <;> exact ⟨by assumption, by simp⟩
      have hf2_card : (S.filter (fun u => ¬ (u = x ∨ u = y))).card = 2 := by
        have htot := card_filter_add_card_filter_not (s := S) (p := fun u => u = x ∨ u = y)
        rw [hf1, card_pair hxy, h4] at htot
        omega
      rw [hsplit, hf1, sum_const, card_pair hxy, sum_const, hf2_card]
      norm_num
    omega

/-- `A_9` is a genuine simple quartic atom: 4-regular on 9 vertices with every proper cut
    having at least 6 edges. -/
theorem A9_is_quartic_atom : IsQuarticAtom A9 := by
  refine ⟨A9_four_regular, by decide, fun S hlo hhi => ?_⟩
  have hcut_eq : ∀ T : Finset (Fin 9), 4 * T.card = 2 * internalEdges A9 T + cutCard A9 T := by
    intro T
    have hsum := sum_degree_subset A9 T
    have h4 : ∑ v ∈ T, A9.degree v = 4 * T.card := by
      rw [sum_congr rfl fun v _ => A9_four_regular v, sum_const, smul_eq_mul, mul_comm]
    omega
  have hcard9 : Fintype.card (Fin 9) = 9 := Fintype.card_fin 9
  rw [hcard9] at hhi
  have hcases : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨
      Sᶜ.card = 4 ∨ Sᶜ.card = 3 ∨ Sᶜ.card = 2 := by
    have hcomp : S.card + Sᶜ.card = 9 := by
      have := card_add_card_compl S
      omega
    omega
  rcases hcases with h2 | h3 | h4 | hc4 | hc3 | hc2
  · have := internalEdges_A9_le_of_small.1 h2; have := hcut_eq S; omega
  · have := internalEdges_A9_le_of_small.2.1 h3; have := hcut_eq S; omega
  · have := internalEdges_A9_le_of_small.2.2 h4; have := hcut_eq S; omega
  · rw [← cutCard_compl]; have := internalEdges_A9_le_of_small.2.2 hc4
    have := hcut_eq Sᶜ; omega
  · rw [← cutCard_compl]; have := internalEdges_A9_le_of_small.2.1 hc3
    have := hcut_eq Sᶜ; omega
  · rw [← cutCard_compl]; have := internalEdges_A9_le_of_small.1 hc2
    have := hcut_eq Sᶜ; omega

/-- `A_9` satisfies the odd near-bipartite structure at apex vertex `8`,
    with `X = {0, 1, 2, 3}`, `Y' = {4, 5, 6, 7}`, `y₁ = 4`, `y₂ = 5`. -/
def A9_odd_near_bipartite : OddNearBipartite A9 (8 : Fin 9) where
  fourReg := A9_four_regular
  X := {0, 1, 2, 3}
  Y' := {4, 5, 6, 7}
  hwX := by decide
  hwY' := by decide
  hdisj := by decide
  hcover := by decide
  y₁ := 4
  y₂ := 5
  hy₁ := by decide
  hy₂ := by decide
  hyne := by decide
  hX_indep := by decide
  hY_edges := by decide

/-- Zero 2-factors of `A_9` realize the locked pairing `{8-4, 8-5 | 8-2, 8-3}` at vertex `8`. -/
theorem A9_no_locked_two_factor {A : SimpleGraph (Fin 9)} [DecidableRel A.Adj]
    (hTF : IsTwoFactor A9 A) :
    ¬ usesLockedPairing A (8 : Fin 9) (4 : Fin 9) (5 : Fin 9) :=
  A9_odd_near_bipartite.no_two_factor_uses_locked_pairing hTF

/-- **Refutation of Universal Pair-Uniform 2-Factors on Simple Quartic Atoms:**
    Every `S(ζ)` even-subgraph law on the simple quartic atom `A_9` satisfies
    `ζ ≤ 16/25 < 2/3` (and `16/25 < 19/29`). -/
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
  have hceil := A9_odd_near_bipartite.zeta_ceiling A hEven μ hμ_nonneg ζ hLocked hClassZero
  have hcard : (Fintype.card (Fin 9) : ℚ) = 9 := by norm_num
  rw [hcard] at hceil
  have h16 : ζ ≤ 16 / 25 := by linarith
  exact ⟨h16, by linarith, by linarith⟩

end AtomA9

end HalfIntegralTSP.ApexBipartite
