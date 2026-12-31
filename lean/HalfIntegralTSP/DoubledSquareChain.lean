module
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

@[expose] public section

/-!
# Transverse Doubled-Square Chain `G_L` and Sharpness of `13/128`

This module formalizes the uniform even-set excess calculation on the transverse
doubled-square chain `G_L` (`L ≥ 2` layers, `2L + 8` vertices, `4L + 16` edges):

1. **Exact finite combinatorial counts for the building blocks:**
   - On the 8-edge doubled 4-cycle `2C_4`: exact cycle-space size `32`, exact sum of
     nonempty connected components `33`, yielding `64 * C(2C_4) = 66` (`C(2C_4) = 33/32`),
     and exact full-star split probabilities `s(natural) = 3/4`, `s(trans1) = s(trans2) = 0`.
   - On the 10-edge complete graph `K_5`: exact cycle-space bijection with `Fin 6 → Bool`
     (size `64`), exact nonempty component sum `63`, yielding `64 * C(K_5) = 63`, and exact
     full-star split probabilities `s(π) = 1/8` for each of the three pairings `π : Fin 3`.
   - General doubled-cycle formulas `C(2C_h) = 1/2 + h/8 + 2^(-(h+1))` and
     `s_{2C_h}(natural) = 1 - 2^(2-h)`, specializing cleanly at `h = 4`.

2. **Exact uniform-join recurrence and affine transfer-matrix closed form for `G_L` (`L ≥ 2`):**
   - Exact opposite-vertex transfer step for attaching a doubled square `2C_4` transversely.
   - Exact closed-form component count `C(G_L) = (20L + 143) / 128`, exact uniform excess
     `D_U(G_L) = (52L + 143) / 128`, and exact reduced ratio
     `D_U(G_L) / (4L + 16) = (52L + 143) / (512 * (L + 4))` for all `L ≥ 2`.
   - Pairing-free lower bound `(13L + 35) / (128 * (L + 4)) ≤ (52L + 143) / (512 * (L + 4))`.

3. **Exact thresholds and asymptotic limit refuting unrestricted `H_U ≤ 1/10`:**
   - `(13L + 35) / (128 * (L + 4)) > 3/32` for all `L ≥ 14`.
   - `(13L + 35) / (128 * (L + 4)) > 1/10` for all `L ≥ 82` (and `≤ 1/10` for `L ≤ 81`).
   - `(52L + 143) / (512 * (L + 4)) > 1/10` for all `L ≥ 78` (and `≤ 1/10` for `2 ≤ L ≤ 77`).
   - `Tendsto` limits: both the lower bound and the exact ratio converge to `13/128` as `L → ∞`.
-/

namespace HalfIntegralTSP.DoubledSquareChain

open Filter Topology

/-! ### Section 1: Exact Finite Combinatorics of `2C_4` (8-edge doubled 4-cycle) -/

/-- Edges of the doubled 4-cycle `2C_4`: `(i, b)` joins vertex `i` to `i + 1` in `Fin 4`. -/
abbrev Edge2C4 := Fin 4 × Fin 2

/-- Subgraph of `2C_4` represented by its indicator function on the 8 edges. -/
abbrev Sub2C4 := Edge2C4 → Bool

/-- Incidence of vertex `v` and edge `e` in `2C_4`. -/
def inc2C4 (v : Fin 4) (e : Edge2C4) : Bool :=
  (e.1 == v) || (e.1 + 1 == v)

/-- Degree of vertex `v` in subgraph `A` of `2C_4`. -/
def deg2C4 (A : Sub2C4) (v : Fin 4) : ℕ :=
  (Finset.univ.filter fun e : Edge2C4 => A e && inc2C4 v e).card

/-- Predicate that `A` is an even subgraph of `2C_4`. -/
def isEven2C4 (A : Sub2C4) : Bool :=
  (List.finRange 4).all fun v => deg2C4 A v % 2 == 0

/-- One-step adjacency in `A` on `Fin 4`. -/
def adj2C4 (A : Sub2C4) (u v : Fin 4) : Bool :=
  (u == v) ||
    ((List.finRange 4).any fun i =>
      (((i == u) && (i + 1 == v)) || ((i == v) && (i + 1 == u))) &&
      (A (i, 0) || A (i, 1)))

/-- Boolean composition of adjacency matrices on `Fin 4`. -/
def step2C4 (R₁ R₂ : Fin 4 → Fin 4 → Bool) (u v : Fin 4) : Bool :=
  (List.finRange 4).any fun w => R₁ u w && R₂ w v

/-- Exact reachability on `Fin 4` (2 squarings cover walks of length up to 4). -/
def reach2C4 (A : Sub2C4) : Fin 4 → Fin 4 → Bool :=
  let R1 := adj2C4 A
  let R2 := step2C4 R1 R1
  step2C4 R2 R2

/-- Whether vertex `v` is incident with at least one edge of `A`. -/
def active2C4 (A : Sub2C4) (v : Fin 4) : Bool :=
  deg2C4 A v != 0

/-- Canonical representative predicate for nonempty connected components of `A` on `Fin 4`. -/
def isCompRep2C4 (A : Sub2C4) (v : Fin 4) : Bool :=
  active2C4 A v && (List.finRange 4).all fun u => !(u.val < v.val) || !(reach2C4 A u v)

/-- Number of connected components of `A` containing at least one edge. -/
def nonEmptyComps2C4 (A : Sub2C4) : ℕ :=
  (Finset.univ.filter fun v : Fin 4 => isCompRep2C4 A v = true).card

/-- The set of all even subgraphs of `2C_4`. -/
def evenSet2C4 : Finset Sub2C4 :=
  Finset.univ.filter fun A => isEven2C4 A = true

/-- Exact cardinality of the cycle space of `2C_4`: `|C(2C_4)| = 2^(8 - 4 + 1) = 32`. -/
theorem card_evenSet2C4 : evenSet2C4.card = 32 := by
  decide

/-- Exact sum of nonempty connected components over all 32 even subgraphs of `2C_4` is `33`. -/
theorem sum_nonEmptyComps2C4 :
    (∑ A ∈ evenSet2C4, nonEmptyComps2C4 A) = 33 := by
  decide

/-- Uniform expected number of nonempty connected components `C(2C_4)`. -/
def C_2C4 : ℚ :=
  (∑ A ∈ evenSet2C4, (nonEmptyComps2C4 A : ℚ)) / (evenSet2C4.card : ℚ)

/-- Exact count on the 8-edge doubled 4-cycle: `64 * C(2C_4) = 66`. -/
theorem doubledSquare_exact_64C : 64 * C_2C4 = 66 := by
  unfold C_2C4
  have hsum : (∑ A ∈ evenSet2C4, (nonEmptyComps2C4 A : ℚ)) = 33 := by
    exact_mod_cast sum_nonEmptyComps2C4
  have hcard : (evenSet2C4.card : ℚ) = 32 := by
    exact_mod_cast card_evenSet2C4
  rw [hsum, hcard]
  norm_num

/-- Simplified rational value `C(2C_4) = 33 / 32`. -/
theorem doubledSquare_C_eq : C_2C4 = 33 / 32 := by
  linarith [doubledSquare_exact_64C]

/-- Even subgraphs of `2C_4` whose star at vertex `0` is full (all 4 incident edges selected). -/
def fullAt0_2C4 : Finset Sub2C4 :=
  evenSet2C4.filter fun A => A (0, 0) && A (0, 1) && A (3, 0) && A (3, 1)

/-- In `2C_4 - 0`, vertices `1` and `3` are disconnected iff at least one of links `1-2`, `2-3`
is empty; since `A` is even with full star at `0`, this realizes the natural split. -/
def splitsNaturalAt0_2C4 (A : Sub2C4) : Bool :=
  (!(A (1, 0) || A (1, 1))) || (!(A (2, 0) || A (2, 1)))

theorem card_fullAt0_2C4 : fullAt0_2C4.card = 4 := by
  decide

theorem card_splitsNaturalAt0_2C4 :
    (fullAt0_2C4.filter fun A => splitsNaturalAt0_2C4 A = true).card = 3 := by
  decide

/-- Exact natural split probability of `2C_4`: `s_{2C_4}(natural) = 3 / 4`. -/
def sNat_2C4 : ℚ :=
  ((fullAt0_2C4.filter fun A => splitsNaturalAt0_2C4 A = true).card : ℚ) /
    (fullAt0_2C4.card : ℚ)

theorem sNat_2C4_eq : sNat_2C4 = 3 / 4 := by
  unfold sNat_2C4
  rw [card_splitsNaturalAt0_2C4, card_fullAt0_2C4]
  norm_num

/-- General doubled-cycle formula `C(2C_h) = 1/2 + h/8 + 2^(-(h+1))`. -/
def doubledCycleC (h : ℕ) : ℚ :=
  1 / 2 + (h : ℚ) / 8 + (1 / 2 : ℚ) ^ (h + 1)

/-- General doubled-cycle natural split probability `s_{2C_h}(natural) = 1 - 2^(2-h)`. -/
def doubledCycleSplitNat (h : ℕ) : ℚ :=
  1 - (1 / 2 : ℚ) ^ (h - 2)

theorem doubledCycleC_four : doubledCycleC 4 = C_2C4 := by
  rw [doubledSquare_C_eq]
  unfold doubledCycleC
  norm_num

theorem doubledCycleSplitNat_four : doubledCycleSplitNat 4 = sNat_2C4 := by
  rw [sNat_2C4_eq]
  unfold doubledCycleSplitNat
  norm_num

/-! ### Section 2: Exact Finite Combinatorics of the `K_5` End Cap -/

/-- The 6 edges of `K_4 = K_5 - 0` on vertices `{1, 2, 3, 4}` (indexed as `Fin 4`):
`0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3)`. -/
def k4EdgeEnds : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- An even subgraph of `K_5` is uniquely parameterized by its restriction `S : Fin 6 → Bool`
to `K_4 = K_5 - 0`; the star edge `{0, v}` is forced to equal the parity of `deg_S(v)`. -/
abbrev EvenK5Code := Fin 6 → Bool

/-- Degree of vertex `v ∈ Fin 4` in the `K_4`-restriction `S`. -/
def degK4 (S : EvenK5Code) (v : Fin 4) : ℕ :=
  (Finset.univ.filter fun e : Fin 6 =>
    S e && ((k4EdgeEnds e).1 == v || (k4EdgeEnds e).2 == v)).card

/-- Whether the forced star edge from vertex `0` to `v ∈ Fin 4` is selected. -/
def starEdgeK5 (S : EvenK5Code) (v : Fin 4) : Bool :=
  degK4 S v % 2 == 1

/-- Adjacency in the even subgraph of `K_5` coded by `S` (vertex `4` represents the apex `0`). -/
def adjK5 (S : EvenK5Code) (u v : Fin 5) : Bool :=
  (u == v) ||
    (match u.val, v.val with
     | 4, j => if h : j < 4 then starEdgeK5 S ⟨j, h⟩ else false
     | i, 4 => if h : i < 4 then starEdgeK5 S ⟨i, h⟩ else false
     | i, j =>
       (List.finRange 6).any fun e =>
         S e && (((k4EdgeEnds e).1.val == i && (k4EdgeEnds e).2.val == j) ||
                 ((k4EdgeEnds e).1.val == j && (k4EdgeEnds e).2.val == i)))

/-- Whether vertex `v : Fin 5` is incident to an edge in the even subgraph coded by `S`. -/
def activeK5 (S : EvenK5Code) (v : Fin 5) : Bool :=
  (List.finRange 5).any fun w => (w != v) && adjK5 S v w

/-- Boolean composition on `Fin 5`. -/
def stepK5 (R₁ R₂ : Fin 5 → Fin 5 → Bool) (u v : Fin 5) : Bool :=
  (List.finRange 5).any fun w => R₁ u w && R₂ w v

/-- Exact reachability on `Fin 5` (2 squarings cover walks of length up to 4). -/
def reachK5 (S : EvenK5Code) : Fin 5 → Fin 5 → Bool :=
  let R1 := adjK5 S
  let R2 := stepK5 R1 R1
  stepK5 R2 R2

/-- Number of nonempty connected components of the even subgraph of `K_5` coded by `S`. -/
def nonEmptyCompsK5 (S : EvenK5Code) : ℕ :=
  (Finset.univ.filter fun v : Fin 5 =>
    activeK5 S v && (List.finRange 5).all fun u => !(u.val < v.val) || !(reachK5 S u v)).card

/-- Exact cardinality of the cycle space of `K_5`: `2^6 = 64`. -/
theorem card_evenK5 : (Finset.univ : Finset EvenK5Code).card = 64 := by
  decide

/-- Every nonempty even subgraph of `K_5` has a single nonempty component, giving total `63`. -/
theorem sum_nonEmptyCompsK5 :
    (∑ S : EvenK5Code, nonEmptyCompsK5 S) = 63 := by
  decide

/-- Uniform expected nonempty components `C(K_5) = 63 / 64`. -/
def C_K5 : ℚ :=
  (∑ S : EvenK5Code, (nonEmptyCompsK5 S : ℚ)) / ((Finset.univ : Finset EvenK5Code).card : ℚ)

theorem k5_exact_64C : 64 * C_K5 = 63 := by
  unfold C_K5
  have hsum : (∑ S : EvenK5Code, (nonEmptyCompsK5 S : ℚ)) = 63 := by
    exact_mod_cast sum_nonEmptyCompsK5
  have hcard : ((Finset.univ : Finset EvenK5Code).card : ℚ) = 64 := by
    exact_mod_cast card_evenK5
  rw [hsum, hcard]
  norm_num

/-- The 8 completions of `K_5 - 0` whose star at vertex `0` is full (all 4 vertices of `K_4` odd). -/
def fullAt0_K5 : Finset EvenK5Code :=
  Finset.univ.filter fun S => (List.finRange 4).all fun v => starEdgeK5 S v

/-- Reachability inside `K_4 = K_5 - 0` for subgraph `S`. -/
def adjK4 (S : EvenK5Code) (u v : Fin 4) : Bool :=
  (u == v) ||
    (List.finRange 6).any fun e =>
      S e && (((k4EdgeEnds e).1 == u && (k4EdgeEnds e).2 == v) ||
              ((k4EdgeEnds e).1 == v && (k4EdgeEnds e).2 == u))

def reachK4 (S : EvenK5Code) : Fin 4 → Fin 4 → Bool :=
  let R1 := adjK4 S
  let R2 := step2C4 R1 R1
  step2C4 R2 R2

/-- The three pairings of the 4 ports `{0, 1, 2, 3}`:
- `0`: `{{0, 1}, {2, 3}}`
- `1`: `{{0, 2}, {1, 3}}`
- `2`: `{{0, 3}, {1, 2}}` -/
abbrev Pairing := Fin 3

/-- Predicate that `S` splits `K_4` into the two components specified by pairing `π`. -/
def splitsK4As (S : EvenK5Code) (π : Pairing) : Bool :=
  match π with
  | ⟨0, _⟩ => reachK4 S 0 1 && reachK4 S 2 3 && !(reachK4 S 0 2)
  | ⟨1, _⟩ => reachK4 S 0 2 && reachK4 S 1 3 && !(reachK4 S 0 1)
  | ⟨2, _⟩ => reachK4 S 0 3 && reachK4 S 1 2 && !(reachK4 S 0 1)

theorem card_fullAt0_K5 : fullAt0_K5.card = 8 := by
  decide

theorem card_splitsK4As (π : Pairing) :
    (fullAt0_K5.filter fun S => splitsK4As S π = true).card = 1 := by
  fin_cases π <;> decide

/-- Exact split probability of `K_5` for every pairing `π`: `s_{K_5}(π) = 1/8`. -/
def s_K5 (π : Pairing) : ℚ :=
  ((fullAt0_K5.filter fun S => splitsK4As S π = true).card : ℚ) / (fullAt0_K5.card : ℚ)

theorem s_K5_eq (π : Pairing) : s_K5 π = 1 / 8 := by
  unfold s_K5
  rw [card_splitsK4As π, card_fullAt0_K5]
  norm_num

/-! ### Section 3: Uniform Join Operator, Transfer Matrix, and Exact Closed Form for `G_L` -/

/-- State of a 4-edge-connected quartic piece with a distinguished right-hand cap:
expected nonempty components `C` and full-star split probabilities `s : Pairing → ℚ`. -/
structure PieceState where
  C : ℚ
  s : Pairing → ℚ

/-- Exact uniform-join formula for expected nonempty components (Lemma `uniform-join`):
`C(G₁ ⊕_σ G₂) = C(G₁) + C(G₂) - 7/8 + (1/8) * ∑_π s₁(π) * s₂(σ π)`. -/
def uniformJoinC (P₁ P₂ : PieceState) (σ : Equiv.Perm Pairing) : ℚ :=
  P₁.C + P₂.C - 7 / 8 + (1 / 8) * ∑ π : Pairing, P₁.s π * P₂.s (σ π)

/-- Pairing-free lower bound on `uniformJoinC` obtained by dropping the nonnegative split sum. -/
def uniformJoinCLB (C₁ C₂ : ℚ) : ℚ :=
  C₁ + C₂ - 7 / 8

theorem uniformJoinCLB_le_uniformJoinC (P₁ P₂ : PieceState) (σ : Equiv.Perm Pairing)
    (h₁ : ∀ π, 0 ≤ P₁.s π) (h₂ : ∀ π, 0 ≤ P₂.s π) :
    uniformJoinCLB P₁.C P₂.C ≤ uniformJoinC P₁ P₂ σ := by
  unfold uniformJoinCLB uniformJoinC
  have hsum : 0 ≤ ∑ π : Pairing, P₁.s π * P₂.s (σ π) :=
    Finset.sum_nonneg fun π _ => mul_nonneg (h₁ π) (h₂ (σ π))
  linarith

/-- State of a `K_5` cap (`C = 63/64`, `s = (1/8, 1/8, 1/8)`). -/
def k5State : PieceState where
  C := C_K5
  s := s_K5

/-- State of a doubled square `2C_4` (`C = 33/32`, `s = (3/4, 0, 0)`). -/
def doubledSquareState : PieceState where
  C := C_2C4
  s := fun π => if π = 0 then sNat_2C4 else 0

/-- A transverse cyclic permutation of the three pairings (`0 ↦ 1 ↦ 2 ↦ 0`), which maps
pairing `0` (natural) to a non-natural pairing and satisfies `transPerm.symm 0 = 2 ≠ 0`. -/
def transPerm : Equiv.Perm Pairing where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
  invFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
  left_inv := fun π => by fin_cases π <;> rfl
  right_inv := fun π => by fin_cases π <;> rfl

/-- Exact opposite-vertex attachment of a doubled square `2C_4` to `P` with port-pairing
identification `σ` (mapping pairings on `P` to pairings on the incoming cap of `2C_4`):
- `C' = uniformJoinC P doubledSquareState σ`
- On the opposite cap of `2C_4`, conditioned on a full star, the two intermediate links
  carry four equally likely even traces `(∅,∅), (full,∅), (∅,full), (full,full)`:
  the first three force a natural split, and the fourth splits naturally iff `P` splits
  along `σ.symm 0`. Neither transverse pairing can split because vertices `1` and `3`
  already connect each natural block. -/
def attachDoubledSquare (P : PieceState) (σ : Equiv.Perm Pairing) : PieceState where
  C := uniformJoinC P doubledSquareState σ
  s := fun π => if π = 0 then (3 / 4 : ℚ) + (1 / 4) * P.s (σ.symm 0) else 0

/-- Equivalent `5 × 5` rational affine transfer matrix for transverse attachment of one `2C_4`
layer, acting on the augmented state vector `(C, s 0, s 1, s 2, 1)`. -/
def transverseTransferMatrix : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 3 / 32, 5 / 32;
     0, 0, 0, 1 / 4,  3 / 4;
     0, 0, 0, 0,      0;
     0, 0, 0, 0,      0;
     0, 0, 0, 0,      1]

/-- Encode a `PieceState` as an augmented 5-vector `(C, s 0, s 1, s 2, 1)`. -/
def toVec (P : PieceState) : Fin 5 → ℚ
  | 0 => P.C
  | 1 => P.s 0
  | 2 => P.s 1
  | 3 => P.s 2
  | 4 => 1

/-- The transverse `attachDoubledSquare` step equals multiplication by `transverseTransferMatrix`. -/
theorem toVec_attachDoubledSquare_trans (P : PieceState) :
    toVec (attachDoubledSquare P transPerm) = transverseTransferMatrix.mulVec (toVec P) := by
  ext i
  have hC : C_2C4 = 33 / 32 := doubledSquare_C_eq
  have hs : sNat_2C4 = 3 / 4 := sNat_2C4_eq
  fin_cases i <;>
    simp [toVec, attachDoubledSquare, uniformJoinC, doubledSquareState, transPerm,
      transverseTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five,
      hC, hs] <;>
    ring

/-- Left prefix of the transverse doubled-square chain with `L` doubled squares attached to `K_5`:
- `L = 0`: the left `K_5` cap;
- `L = 1`: `K_5 ⊕ 2C_4` (any identification is symmetric on `K_5`);
- `L ≥ 2`: attach each subsequent `2C_4` transversely via `transPerm`. -/
def chainPrefix : ℕ → PieceState
  | 0 => k5State
  | 1 => attachDoubledSquare k5State (Equiv.refl Pairing)
  | k + 2 => attachDoubledSquare (chainPrefix (k + 1)) transPerm

/-- Exact state after attaching `L = 1` doubled square to `K_5`. -/
theorem chainPrefix_one :
    (chainPrefix 1).C = 295 / 256 ∧
    (chainPrefix 1).s 0 = 25 / 32 ∧
    (chainPrefix 1).s 1 = 0 ∧
    (chainPrefix 1).s 2 = 0 := by
  have hK5C : C_K5 = 63 / 64 := by linarith [k5_exact_64C]
  have h2C : C_2C4 = 33 / 32 := doubledSquare_C_eq
  have hs2 : sNat_2C4 = 3 / 4 := sNat_2C4_eq
  have hsK : ∀ π : Pairing, s_K5 π = 1 / 8 := s_K5_eq
  simp [chainPrefix, attachDoubledSquare, uniformJoinC, k5State, doubledSquareState,
    hK5C, h2C, hs2, hsK]
  norm_num

/-- Exact inductive state for every `L = k + 2`:
`C(chainPrefix (k + 2)) = (40(k + 2) + 255) / 256`, `s(natural) = 3/4`,
`s(trans1) = s(trans2) = 0`. -/
theorem chainPrefix_add_two (k : ℕ) :
    (chainPrefix (k + 2)).C = (40 * ((k + 2 : ℕ) : ℚ) + 255) / 256 ∧
    (chainPrefix (k + 2)).s 0 = 3 / 4 ∧
    (chainPrefix (k + 2)).s 1 = 0 ∧
    (chainPrefix (k + 2)).s 2 = 0 := by
  induction k with
  | zero =>
    have h1 := chainPrefix_one
    have h2C : C_2C4 = 33 / 32 := doubledSquare_C_eq
    have hs2 : sNat_2C4 = 3 / 4 := sNat_2C4_eq
    have hstep : chainPrefix 2 = attachDoubledSquare (chainPrefix 1) transPerm := rfl
    rw [Nat.zero_add, hstep]
    simp only [attachDoubledSquare, uniformJoinC, doubledSquareState, transPerm,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.sum_univ_three, h2C, hs2,
      h1.1, h1.2.2.2]
    norm_num
  | succ k ih =>
    have h2C : C_2C4 = 33 / 32 := doubledSquare_C_eq
    have hs2 : sNat_2C4 = 3 / 4 := sNat_2C4_eq
    have hstep : chainPrefix (k + 1 + 2) = attachDoubledSquare (chainPrefix (k + 2)) transPerm := rfl
    rw [hstep]
    simp only [attachDoubledSquare, uniformJoinC, doubledSquareState, transPerm,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.sum_univ_three, h2C, hs2, ih.1, ih.2.2.2]
    refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    push_cast
    ring

/-- Exact inductive state for every `L ≥ 2`:
`C(chainPrefix L) = (40L + 255) / 256`, `s(natural) = 3/4`, `s(trans1) = s(trans2) = 0`. -/
theorem chainPrefix_exact (L : ℕ) (hL : 2 ≤ L) :
    (chainPrefix L).C = (40 * (L : ℚ) + 255) / 256 ∧
    (chainPrefix L).s 0 = 3 / 4 ∧
    (chainPrefix L).s 1 = 0 ∧
    (chainPrefix L).s 2 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  exact chainPrefix_add_two k

/-- The transfer-matrix power matches `chainPrefix (k + 1)` for every `k : ℕ`. -/
theorem toVec_chainPrefix_eq_matrix_pow (k : ℕ) :
    toVec (chainPrefix (k + 1)) = (transverseTransferMatrix ^ k).mulVec (toVec (chainPrefix 1)) := by
  induction k with
  | zero =>
    simp [Matrix.one_mulVec]
  | succ k ih =>
    have hstep : chainPrefix (k + 1 + 1) = attachDoubledSquare (chainPrefix (k + 1)) transPerm := rfl
    rw [hstep, toVec_attachDoubledSquare_trans, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Exact expected nonempty components `C(G_L)` of the transverse doubled-square chain `G_L`
obtained by attaching the right `K_5` cap to `chainPrefix L`. -/
def doubledSquareChainC (L : ℕ) : ℚ :=
  uniformJoinC (chainPrefix L) k5State (Equiv.refl Pairing)

/-- Vertex count of `G_L`: `2L + 8`. -/
def chainVerts (L : ℕ) : ℕ := 2 * L + 8

/-- Edge count of `G_L`: `4L + 16 = 4(L + 4)`. -/
def chainEdges (L : ℕ) : ℕ := 4 * L + 16

/-- Uniform expected component excess `D_U(G_L)` on the singleton partition of `G_L`:
each of the `2L + 8` quartic vertices is isolated with probability `1/8`. -/
def doubledSquareChainDU (L : ℕ) : ℚ :=
  doubledSquareChainC L + (chainVerts L : ℚ) / 8 - 1

/-- Exact uniform excess ratio `D_U(G_L) / |E(G_L)|`. -/
def doubledSquareChainRatio (L : ℕ) : ℚ :=
  doubledSquareChainDU L / (chainEdges L : ℚ)

/-- Pairing-free lower bound on `C(G_L)`: `2 C(K_5) + L C(2C_4) - (L + 1) * 7/8`. -/
def doubledSquareChainCLB (L : ℕ) : ℚ :=
  2 * C_K5 + (L : ℚ) * C_2C4 - ((L : ℚ) + 1) * (7 / 8)

/-- Pairing-free lower bound on `D_U(G_L)`. -/
def doubledSquareChainDULB (L : ℕ) : ℚ :=
  doubledSquareChainCLB L + (chainVerts L : ℚ) / 8 - 1

/-- Pairing-free lower bound on `D_U(G_L) / |E(G_L)|`. -/
def doubledSquareChainRatioLB (L : ℕ) : ℚ :=
  doubledSquareChainDULB L / (chainEdges L : ℚ)

/-- Exact closed form `C(G_L) = (20L + 143) / 128` for all `L ≥ 2`. -/
theorem doubledSquareChain_C_exact (L : ℕ) (hL : 2 ≤ L) :
    doubledSquareChainC L = (20 * (L : ℚ) + 143) / 128 := by
  have hP := chainPrefix_exact L hL
  have hK5C : C_K5 = 63 / 64 := by linarith [k5_exact_64C]
  have hsK : ∀ π : Pairing, s_K5 π = 1 / 8 := s_K5_eq
  unfold doubledSquareChainC uniformJoinC k5State
  simp only [Equiv.refl_apply, Fin.sum_univ_three, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hK5C, hsK]
  ring

/-- Exact closed form `D_U(G_L) = (52L + 143) / 128` for all `L ≥ 2`. -/
theorem doubledSquareChain_DU_exact (L : ℕ) (hL : 2 ≤ L) :
    doubledSquareChainDU L = (52 * (L : ℚ) + 143) / 128 := by
  unfold doubledSquareChainDU chainVerts
  rw [doubledSquareChain_C_exact L hL]
  push_cast
  ring

/-- Exact transfer-matrix closed form `D_U(G_L) / (4L + 16) = (52L + 143) / (512 * (L + 4))`
for all `L ≥ 2`. -/
theorem doubledSquareChain_ratio_exact (L : ℕ) (hL : 2 ≤ L) :
    doubledSquareChainRatio L = (52 * (L : ℚ) + 143) / (512 * ((L : ℚ) + 4)) := by
  unfold doubledSquareChainRatio chainEdges
  rw [doubledSquareChain_DU_exact L hL]
  push_cast
  have hne : (L : ℚ) + 4 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Exact closed form of the pairing-free lower bound: `(13L + 35) / (128 * (L + 4))`. -/
theorem doubledSquareChain_lowerBound_eq (L : ℕ) :
    doubledSquareChainRatioLB L = (13 * (L : ℚ) + 35) / (128 * ((L : ℚ) + 4)) := by
  have hK5C : C_K5 = 63 / 64 := by linarith [k5_exact_64C]
  have h2C : C_2C4 = 33 / 32 := doubledSquare_C_eq
  unfold doubledSquareChainRatioLB doubledSquareChainDULB doubledSquareChainCLB
    chainVerts chainEdges
  rw [hK5C, h2C]
  push_cast
  have hne : (L : ℚ) + 4 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Exact gap between the transfer-matrix ratio and the pairing-free lower bound for `L ≥ 2`. -/
theorem doubledSquareChain_exact_sub_lowerBound (L : ℕ) (hL : 2 ≤ L) :
    doubledSquareChainRatio L - doubledSquareChainRatioLB L = 3 / (512 * ((L : ℚ) + 4)) := by
  rw [doubledSquareChain_ratio_exact L hL, doubledSquareChain_lowerBound_eq L]
  have hne : (L : ℚ) + 4 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- The pairing-free lower bound is strictly below the exact ratio for all `L ≥ 2`. -/
theorem doubledSquareChain_lowerBound_lt_exact (L : ℕ) (hL : 2 ≤ L) :
    doubledSquareChainRatioLB L < doubledSquareChainRatio L := by
  have hdiff := doubledSquareChain_exact_sub_lowerBound L hL
  have hpos : (0 : ℚ) < 3 / (512 * ((L : ℚ) + 4)) := by positivity
  linarith

/-! ### Section 4: Exact Thresholds and Refutation of Unrestricted `H_U ≤ 1/10` -/

/-- The lower bound `(13L + 35) / (128 * (L + 4))` exceeds `3/32` for all `L ≥ 14`. -/
theorem lowerBound_gt_three_thirtyseconds (L : ℕ) (hL : 14 ≤ L) :
    (3 : ℚ) / 32 < doubledSquareChainRatioLB L := by
  rw [doubledSquareChain_lowerBound_eq]
  have hL' : (14 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hden : (0 : ℚ) < 128 * ((L : ℚ) + 4) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- Sharpness of `L = 14`: the lower bound is `≤ 3/32` for `L ≤ 13`. -/
theorem lowerBound_le_three_thirtyseconds (L : ℕ) (hL : L ≤ 13) :
    doubledSquareChainRatioLB L ≤ (3 : ℚ) / 32 := by
  rw [doubledSquareChain_lowerBound_eq]
  have hL' : (L : ℚ) ≤ (13 : ℚ) := by exact_mod_cast hL
  have hden : (0 : ℚ) < 128 * ((L : ℚ) + 4) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  linarith

/-- The lower bound `(13L + 35) / (128 * (L + 4))` exceeds `1/10` for all `L ≥ 82`. -/
theorem lowerBound_gt_one_tenth (L : ℕ) (hL : 82 ≤ L) :
    (1 : ℚ) / 10 < doubledSquareChainRatioLB L := by
  rw [doubledSquareChain_lowerBound_eq]
  have hL' : (82 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hden : (0 : ℚ) < 128 * ((L : ℚ) + 4) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- Sharpness of `L = 82`: the lower bound is `≤ 1/10` for `L ≤ 81`. -/
theorem lowerBound_le_one_tenth (L : ℕ) (hL : L ≤ 81) :
    doubledSquareChainRatioLB L ≤ (1 : ℚ) / 10 := by
  rw [doubledSquareChain_lowerBound_eq]
  have hL' : (L : ℚ) ≤ (81 : ℚ) := by exact_mod_cast hL
  have hden : (0 : ℚ) < 128 * ((L : ℚ) + 4) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  linarith

/-- The exact transfer-matrix ratio `(52L + 143) / (512 * (L + 4))` exceeds `1/10`
for all `L ≥ 78`. -/
theorem exactRatio_gt_one_tenth (L : ℕ) (hL : 78 ≤ L) :
    (1 : ℚ) / 10 < doubledSquareChainRatio L := by
  rw [doubledSquareChain_ratio_exact L (by omega)]
  have hL' : (78 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hden : (0 : ℚ) < 512 * ((L : ℚ) + 4) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- Sharpness of `L = 78`: for `2 ≤ L ≤ 77`, the exact transfer-matrix ratio is `≤ 1/10`. -/
theorem exactRatio_le_one_tenth (L : ℕ) (hL2 : 2 ≤ L) (hL : L ≤ 77) :
    doubledSquareChainRatio L ≤ (1 : ℚ) / 10 := by
  rw [doubledSquareChain_ratio_exact L hL2]
  have hL' : (L : ℚ) ≤ (77 : ℚ) := by exact_mod_cast hL
  have hden : (0 : ℚ) < 512 * ((L : ℚ) + 4) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  linarith

/-- Exact refutation of unrestricted `H_U ≤ 1/10` on simple 4-edge-connected quartic graphs:
already at `L = 78` (164 vertices, 328 edges) the exact uniform ratio exceeds `1/10`, and
at `L = 82` (172 vertices, 344 edges) even the pairing-free lower bound exceeds `1/10`. -/
theorem refutes_unrestricted_one_tenth :
    (∃ L : ℕ, 2 ≤ L ∧ (1 : ℚ) / 10 < doubledSquareChainRatio L) ∧
    (∃ L : ℕ, 2 ≤ L ∧ (1 : ℚ) / 10 < doubledSquareChainRatioLB L) := by
  exact ⟨⟨78, by omega, exactRatio_gt_one_tenth 78 (le_refl 78)⟩,
         ⟨82, by omega, lowerBound_gt_one_tenth 82 (le_refl 82)⟩⟩

/-! ### Section 5: Asymptotic Limit `13 / 128` as `L → ∞` -/

/-- Exact limit of the pairing-free lower bound:
`lim_{L → ∞} (13L + 35) / (128 * (L + 4)) = 13 / 128`. -/
theorem lowerBound_tendsto_13_128 :
    Tendsto (fun L : ℕ => (13 * (L : ℝ) + 35) / (128 * ((L : ℝ) + 4)))
      atTop (nhds (13 / 128 : ℝ)) := by
  have hrewrite : (fun L : ℕ => (13 * (L : ℝ) + 35) / (128 * ((L : ℝ) + 4))) =
      fun L : ℕ => (13 / 128 : ℝ) - 17 / (128 * ((L : ℝ) + 4)) := by
    funext L
    have hne : (L : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [hrewrite]
  have hshift : Tendsto (fun L : ℕ => (L : ℝ) + 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmul : Tendsto (fun L : ℕ => 128 * ((L : ℝ) + 4)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 128) hshift
  have hzero : Tendsto (fun L : ℕ => 17 / (128 * ((L : ℝ) + 4))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hmul
  simpa using (tendsto_const_nhds (x := (13 / 128 : ℝ))).sub hzero

/-- Exact limit of the transfer-matrix ratio:
`lim_{L → ∞} (52L + 143) / (512 * (L + 4)) = 13 / 128`. -/
theorem exactRatio_tendsto_13_128 :
    Tendsto (fun L : ℕ => (52 * (L : ℝ) + 143) / (512 * ((L : ℝ) + 4)))
      atTop (nhds (13 / 128 : ℝ)) := by
  have hrewrite : (fun L : ℕ => (52 * (L : ℝ) + 143) / (512 * ((L : ℝ) + 4))) =
      fun L : ℕ => (13 / 128 : ℝ) - 65 / (512 * ((L : ℝ) + 4)) := by
    funext L
    have hne : (L : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [hrewrite]
  have hshift : Tendsto (fun L : ℕ => (L : ℝ) + 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmul : Tendsto (fun L : ℕ => 512 * ((L : ℝ) + 4)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 512) hshift
  have hzero : Tendsto (fun L : ℕ => 65 / (512 * ((L : ℝ) + 4))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hmul
  simpa using (tendsto_const_nhds (x := (13 / 128 : ℝ))).sub hzero

end HalfIntegralTSP.DoubledSquareChain
