module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import LiebMasterReductionLean.FiveCaseBasic
public import LiebMasterReductionLean.FiveCaseSchurAndLieb
public import LiebMasterReductionLean.FiveCaseBlockBounds

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

/-! ### 1. Exact `(2, 3)` Crossing Decomposition (`n = 5`)

For ANY `5 × 5` complex Hermitian PSD matrix `A`:
`permanent A = permanent (A[{0,1}]) * permanent (A[{2,3,4}]) + c1_23_complex A + c2_23_complex A`,
where BOTH `c1_23_complex A` (72 one-crossing permutations) and `c2_23_complex A` (36 two-crossing
permutations) are real and nonnegative via explicit Gram-Frobenius identities!
-/

/-- The 0-crossing permutation set for `{0, 1} | {2, 3, 4}` (`12` elements). -/
def S0_23 : Finset (Equiv.Perm (Fin 5)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 < 2 ∧ σ 1 < 2)

/-- The 1-crossing permutation set for `{0, 1} | {2, 3, 4}` (`72` elements). -/
def S1_23 : Finset (Equiv.Perm (Fin 5)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0 < 2 ∧ 2 ≤ σ 1) ∨ (2 ≤ σ 0 ∧ σ 1 < 2))

/-- The 2-crossing permutation set for `{0, 1} | {2, 3, 4}` (`36` elements). -/
def S2_23 : Finset (Equiv.Perm (Fin 5)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => 2 ≤ σ 0 ∧ 2 ≤ σ 1)

def c1_23_complex (A : Matrix (Fin 5) (Fin 5) ℂ) : ℂ :=
  ∑ σ ∈ S1_23, ∏ i : Fin 5, A i (σ i)

def c2_23_complex (A : Matrix (Fin 5) (Fin 5) ℂ) : ℂ :=
  ∑ σ ∈ S2_23, ∏ i : Fin 5, A i (σ i)

private def idxI : Fin 2 → Fin 5
  | 0 => 0
  | 1 => 1

private def oppI : Fin 2 → Fin 5
  | 0 => 1
  | 1 => 0

private def idxJ : Fin 3 → Fin 5
  | 0 => 2
  | 1 => 3
  | 2 => 4

private def remJ1 : Fin 3 → Fin 5
  | 0 => 3
  | 1 => 2
  | 2 => 2

private def remJ2 : Fin 3 → Fin 5
  | 0 => 4
  | 1 => 4
  | 2 => 3

private def mkPerm5 (v : Fin 5 → Fin 5) : Equiv.Perm (Fin 5) :=
  let inv : Fin 5 → Fin 5 := fun y => ((List.finRange 5).find? (fun x => decide (v x = y))).getD 0
  if h : (∀ x : Fin 5, inv (v x) = x) ∧ (∀ y : Fin 5, v (inv y) = y) then
    ⟨v, inv, h.1, h.2⟩
  else 1

private def mkS0 (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  mkPerm5 ![idxI (p.1 0), idxI (p.1 1), idxJ (p.2 0), idxJ (p.2 1), idxJ (p.2 2)]

private def mkS2 (p : Fin 3 × Fin 3 × Fin 2 × Fin 2) : Equiv.Perm (Fin 5) :=
  let k := p.1; let j := p.2.1; let b1 := p.2.2.1; let b2 := p.2.2.2
  let t0 := if b1 = 0 then remJ1 j else remJ2 j
  let t1 := if b1 = 0 then remJ2 j else remJ1 j
  let r1 := remJ1 k
  let s1 : Fin 5 := if b2 = 0 then 0 else 1
  let s2 : Fin 5 := if b2 = 0 then 1 else 0
  mkPerm5 (fun x : Fin 5 =>
    if x = 0 then t0
    else if x = 1 then t1
    else if x = idxJ k then idxJ j
    else if x = r1 then s1
    else s2)

private def mkS1 (p : Fin 2 × Fin 2 × Fin 3 × Fin 3 × Fin 2) : Equiv.Perm (Fin 5) :=
  let i := p.1; let i' := p.2.1; let j := p.2.2.1; let k := p.2.2.2.1; let b := p.2.2.2.2
  let r1 := remJ1 k
  let q1 := if b = 0 then remJ1 j else remJ2 j
  let q2 := if b = 0 then remJ2 j else remJ1 j
  mkPerm5 (fun x : Fin 5 =>
    if x = idxI i then idxI i'
    else if x = oppI i then idxJ j
    else if x = idxJ k then oppI i'
    else if x = r1 then q1
    else q2)

private lemma mkS0_bij :
    (∀ p, mkS0 p ∈ S0_23) ∧ Function.Injective mkS0 ∧
    (Finset.univ : Finset (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3))).card = S0_23.card := by
  decide

private lemma mkS2_bij :
    (∀ p, mkS2 p ∈ S2_23) ∧ Function.Injective mkS2 ∧
    (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 2 × Fin 2)).card = S2_23.card := by
  decide

private lemma mkS1_bij :
    (∀ p, mkS1 p ∈ S1_23) ∧ Function.Injective mkS1 ∧
    (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 3 × Fin 3 × Fin 2)).card = S1_23.card := by
  decide

private lemma S012_partition :
    Disjoint S0_23 S1_23 ∧ Disjoint (S0_23 ∪ S1_23) S2_23 ∧ S0_23 ∪ S1_23 ∪ S2_23 = Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro σ h0 h1; simp only [S0_23, S1_23, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
  · intro σ h01 h2; simp only [S0_23, S1_23, S2_23, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2; omega
  · ext σ; simp only [S0_23, S1_23, S2_23, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

private lemma mkS2_vals (k j : Fin 3) (b1 b2 : Fin 2) :
    mkS2 (k, j, b1, b2) 0 = (if b1 = 0 then remJ1 j else remJ2 j) ∧
    mkS2 (k, j, b1, b2) 1 = (if b1 = 0 then remJ2 j else remJ1 j) ∧
    mkS2 (k, j, b1, b2) (idxJ k) = idxJ j ∧
    mkS2 (k, j, b1, b2) (remJ1 k) = (if b2 = 0 then 0 else 1) ∧
    mkS2 (k, j, b1, b2) (remJ2 k) = (if b2 = 0 then 1 else 0) := by
  revert k j b1 b2; decide

private lemma mkS1_vals (i i' : Fin 2) (j k : Fin 3) (b : Fin 2) :
    mkS1 (i, i', j, k, b) (idxI i) = idxI i' ∧
    mkS1 (i, i', j, k, b) (oppI i) = idxJ j ∧
    mkS1 (i, i', j, k, b) (idxJ k) = oppI i' ∧
    mkS1 (i, i', j, k, b) (remJ1 k) = (if b = 0 then remJ1 j else remJ2 j) ∧
    mkS1 (i, i', j, k, b) (remJ2 k) = (if b = 0 then remJ2 j else remJ1 j) := by
  revert i i' j k b; decide

private lemma prod_fin5_by_IK (i : Fin 2) (k : Fin 3) (f : Fin 5 → ℂ) :
    ∏ x : Fin 5, f x = f (idxI i) * f (oppI i) * f (idxJ k) * f (remJ1 k) * f (remJ2 k) := by
  fin_cases i <;> fin_cases k <;> simp only [Fin.prod_univ_five, idxI, oppI, idxJ, remJ1, remJ2]
  all_goals ring

/-- Exact `(2, 3)` crossing decomposition for any `5 × 5` Hermitian PSD matrix `A`:
1. `permanent A = permanent (A[{0,1}]) * permanent (A[{2,3,4}]) + c1_23_complex A + c2_23_complex A`
2. `(c1_23_complex A).im = 0 ∧ 0 ≤ (c1_23_complex A).re`
3. `(c2_23_complex A).im = 0 ∧ 0 ≤ (c2_23_complex A).re` -/
theorem lieb_crossing_2_3 {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    permanent A =
      permanent (A.submatrix ![0, 1] ![0, 1]) * permanent (A.submatrix ![2, 3, 4] ![2, 3, 4]) +
        c1_23_complex A + c2_23_complex A ∧
    (c1_23_complex A).im = 0 ∧ 0 ≤ (c1_23_complex A).re ∧
    (c2_23_complex A).im = 0 ∧ 0 ≤ (c2_23_complex A).re := by
  obtain ⟨V, hV⟩ := posSemidef_exists_gram hA
  have hHerm : ∀ i j, starRingEnd ℂ (A i j) = A j i := fun i j => by
    have := congrFun (congrFun hA.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using this
  have hV_sum : ∀ i j : Fin 5, ∑ r : Fin 5, starRingEnd ℂ (V r i) * V r j = A i j := fun i j => by
    rw [hV, Matrix.mul_apply]; apply Finset.sum_congr rfl; intro r _; simp [Matrix.conjTranspose_apply]
  -- 1. Partition `permanent A = S0 + S1 + S2`
  have hpart : permanent A = (∑ σ ∈ S0_23, ∏ i : Fin 5, A i (σ i)) + c1_23_complex A + c2_23_complex A := by
    unfold permanent c1_23_complex c2_23_complex
    rw [← S012_partition.2.2, Finset.sum_union S012_partition.2.1, Finset.sum_union S012_partition.1]
  -- 2. Evaluate `S0 = per(A[{0,1}]) * per(A[{2,3,4}])` via `mkS0`!
  have hS0 : ∑ σ ∈ S0_23, ∏ i : Fin 5, A i (σ i) =
      permanent (A.submatrix ![0, 1] ![0, 1]) * permanent (A.submatrix ![2, 3, 4] ![2, 3, 4]) := by
    have hsurj : Set.SurjOn mkS0 (↑(Finset.univ : Finset (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)))) (↑S0_23) :=
      Finset.surjOn_of_injOn_of_card_le mkS0 (fun p _ => mkS0_bij.1 p)
        (fun a _ b _ h => mkS0_bij.2.1 h) (le_of_eq mkS0_bij.2.2.symm)
    rw [← Finset.sum_nbij mkS0 (fun p _ => mkS0_bij.1 p) (fun a _ b _ h => mkS0_bij.2.1 h) hsurj
      (fun _ _ => rfl)]
    unfold permanent
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro π _
    apply Finset.sum_congr rfl; intro τ _
    have hval : ∀ x : Fin 5, mkS0 (π, τ) x = ![idxI (π 0), idxI (π 1), idxJ (τ 0), idxJ (τ 1), idxJ (τ 2)] x := by
      have hall : ∀ (p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) (x : Fin 5),
          mkS0 p x = ![idxI (p.1 0), idxI (p.1 1), idxJ (p.2 0), idxJ (p.2 1), idxJ (p.2 2)] x := by decide
      exact hall (π, τ)
    simp only [Fin.prod_univ_five, Fin.prod_univ_two, Fin.prod_univ_three, hval, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hI : ∀ a : Fin 2, idxI a = ![0, 1] a := by intro a; fin_cases a <;> rfl
    have hJ : ∀ b : Fin 3, idxJ b = ![2, 3, 4] b := by intro b; fin_cases b <;> rfl
    simp only [hI, hJ]
    ring
  -- 3. Prove `c2_23_complex A = ∑ a : Fin 5, normSq (F2 a) ≥ 0`!
  let perIJ (j : Fin 3) : ℂ := A 0 (remJ1 j) * A 1 (remJ2 j) + A 0 (remJ2 j) * A 1 (remJ1 j)
  let F2 (a : Fin 5) : ℂ := ∑ j : Fin 3, V a (idxJ j) * perIJ j
  let c2_real : ℝ := ∑ a : Fin 5, Complex.normSq (F2 a)
  have hc2_nn : 0 ≤ c2_real := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hc2_eq : ((c2_real : ℝ) : ℂ) = c2_23_complex A := by
    have h1 : ((c2_real : ℝ) : ℂ) =
        ∑ k : Fin 3, ∑ j : Fin 3, A (idxJ k) (idxJ j) * starRingEnd ℂ (perIJ k) * perIJ j := by
      have h0 : ((c2_real : ℝ) : ℂ) = ∑ a : Fin 5, starRingEnd ℂ (F2 a) * F2 a := by
        simp only [c2_real, Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [mul_comm, Complex.mul_conj]
      rw [h0]
      have hexp : ∀ a : Fin 5, starRingEnd ℂ (F2 a) * F2 a =
          ∑ k : Fin 3, ∑ j : Fin 3, (starRingEnd ℂ (V a (idxJ k)) * V a (idxJ j)) * (starRingEnd ℂ (perIJ k) * perIJ j) := by
        intro a
        simp only [F2, map_sum, map_mul]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_mul, hV_sum, mul_assoc]
    have hsurj : Set.SurjOn mkS2 (↑(Finset.univ : Finset (Fin 3 × Fin 3 × Fin 2 × Fin 2))) (↑S2_23) :=
      Finset.surjOn_of_injOn_of_card_le mkS2 (fun p _ => mkS2_bij.1 p)
        (fun a _ b _ h => mkS2_bij.2.1 h) (le_of_eq mkS2_bij.2.2.symm)
    unfold c2_23_complex
    rw [h1, ← Finset.sum_nbij mkS2 (fun p _ => mkS2_bij.1 p) (fun a _ b _ h => mkS2_bij.2.1 h) hsurj
      (fun _ _ => rfl)]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _
    simp only [Fin.sum_univ_two]
    have hprod : ∀ b1 b2 : Fin 2, ∏ x : Fin 5, A x (mkS2 (k, j, b1, b2) x) =
        A 0 (if b1 = 0 then remJ1 j else remJ2 j) *
        A 1 (if b1 = 0 then remJ2 j else remJ1 j) *
        A (idxJ k) (idxJ j) *
        A (remJ1 k) (if b2 = 0 then 0 else 1) *
        A (remJ2 k) (if b2 = 0 then 1 else 0) := by
      intro b1 b2
      rw [prod_fin5_by_IK 0 k (fun x => A x (mkS2 (k, j, b1, b2) x))]
      have hv := mkS2_vals k j b1 b2
      simp only [idxI, oppI, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    simp only [hprod, perIJ, map_add, map_mul, hHerm, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    ring
  -- 4. Prove `2 * c1_23_complex A = ∑ a b c : Fin 5, normSq (F1 a b c) ≥ 0`!
  let P (b c : Fin 5) (j : Fin 3) : ℂ := V b (remJ1 j) * V c (remJ2 j) + V b (remJ2 j) * V c (remJ1 j)
  let G (b c : Fin 5) (i : Fin 2) : ℂ := ∑ j : Fin 3, A (oppI i) (idxJ j) * P b c j
  let F1 (a b c : Fin 5) : ℂ := ∑ i : Fin 2, starRingEnd ℂ (V a (idxI i)) * G b c i
  let c1_twice : ℝ := ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, Complex.normSq (F1 a b c)
  have hc1_nn : 0 ≤ c1_twice :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hc1_eq : ((c1_twice : ℝ) : ℂ) = 2 * c1_23_complex A := by
    have hP_gram : ∀ k j : Fin 3,
        ∑ b : Fin 5, ∑ c : Fin 5, starRingEnd ℂ (P b c k) * P b c j =
          2 * (A (remJ1 k) (remJ1 j) * A (remJ2 k) (remJ2 j) +
               A (remJ1 k) (remJ2 j) * A (remJ2 k) (remJ1 j)) := by
      intro k j
      have hexp : ∀ b c : Fin 5, starRingEnd ℂ (P b c k) * P b c j =
          (starRingEnd ℂ (V b (remJ1 k)) * V b (remJ1 j)) * (starRingEnd ℂ (V c (remJ2 k)) * V c (remJ2 j)) +
          (starRingEnd ℂ (V b (remJ1 k)) * V b (remJ2 j)) * (starRingEnd ℂ (V c (remJ2 k)) * V c (remJ1 j)) +
          (starRingEnd ℂ (V b (remJ2 k)) * V b (remJ1 j)) * (starRingEnd ℂ (V c (remJ1 k)) * V c (remJ2 j)) +
          (starRingEnd ℂ (V b (remJ2 k)) * V b (remJ2 j)) * (starRingEnd ℂ (V c (remJ1 k)) * V c (remJ1 j)) := by
        intro b c; simp only [P, map_add, map_mul]; ring
      have hfac : ∀ u1 v1 u2 v2 : Fin 5,
          ∑ b : Fin 5, ∑ c : Fin 5, (starRingEnd ℂ (V b u1) * V b v1) * (starRingEnd ℂ (V c u2) * V c v2) =
            A u1 v1 * A u2 v2 := by
        intro u1 v1 u2 v2
        simp_rw [← Finset.mul_sum, hV_sum, ← Finset.sum_mul, hV_sum]
      simp_rw [hexp, Finset.sum_add_distrib, hfac]
      ring
    have hG_gram : ∀ i i' : Fin 2,
        ∑ b : Fin 5, ∑ c : Fin 5, starRingEnd ℂ (G b c i') * G b c i =
          2 * ∑ j : Fin 3, ∑ k : Fin 3,
            A (oppI i) (idxJ j) * A (idxJ k) (oppI i') *
              (A (remJ1 k) (remJ1 j) * A (remJ2 k) (remJ2 j) +
               A (remJ1 k) (remJ2 j) * A (remJ2 k) (remJ1 j)) := by
      intro i i'
      have hexp : ∀ b c : Fin 5, starRingEnd ℂ (G b c i') * G b c i =
          ∑ j : Fin 3, ∑ k : Fin 3,
            (A (oppI i) (idxJ j) * A (idxJ k) (oppI i')) * (starRingEnd ℂ (P b c k) * P b c j) := by
        intro b c
        simp only [G, map_sum, map_mul, hHerm]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [hexp]
      have hswap :
          ∑ b : Fin 5, ∑ c : Fin 5, ∑ j : Fin 3, ∑ k : Fin 3,
            (A (oppI i) (idxJ j) * A (idxJ k) (oppI i')) * (starRingEnd ℂ (P b c k) * P b c j) =
          ∑ j : Fin 3, ∑ k : Fin 3,
            (A (oppI i) (idxJ j) * A (idxJ k) (oppI i')) *
              ∑ b : Fin 5, ∑ c : Fin 5, starRingEnd ℂ (P b c k) * P b c j := by
        have h1 : ∀ b : Fin 5,
            ∑ c : Fin 5, ∑ j : Fin 3, ∑ k : Fin 3,
              (A (oppI i) (idxJ j) * A (idxJ k) (oppI i')) * (starRingEnd ℂ (P b c k) * P b c j) =
            ∑ j : Fin 3, ∑ k : Fin 3, ∑ c : Fin 5,
              (A (oppI i) (idxJ j) * A (idxJ k) (oppI i')) * (starRingEnd ℂ (P b c k) * P b c j) := by
          intro b; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
      rw [hswap]
      simp_rw [hP_gram, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    have hF1 : ((c1_twice : ℝ) : ℂ) =
        2 * ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
          A (idxI i) (idxI i') * A (oppI i) (idxJ j) * A (idxJ k) (oppI i') *
            (A (remJ1 k) (remJ1 j) * A (remJ2 k) (remJ2 j) +
             A (remJ1 k) (remJ2 j) * A (remJ2 k) (remJ1 j)) := by
      have h0 : ((c1_twice : ℝ) : ℂ) =
          ∑ b : Fin 5, ∑ c : Fin 5, ∑ a : Fin 5, starRingEnd ℂ (F1 a b c) * F1 a b c := by
        simp only [c1_twice, Complex.ofReal_sum]
        have hm : ∀ a b c : Fin 5, ((Complex.normSq (F1 a b c) : ℝ) : ℂ) = starRingEnd ℂ (F1 a b c) * F1 a b c :=
          fun a b c => by rw [mul_comm, Complex.mul_conj]
        simp_rw [hm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_comm]
      rw [h0]
      have ha_sum : ∀ b c : Fin 5,
          ∑ a : Fin 5, starRingEnd ℂ (F1 a b c) * F1 a b c =
            ∑ i : Fin 2, ∑ i' : Fin 2, A (idxI i) (idxI i') * (starRingEnd ℂ (G b c i') * G b c i) := by
        intro b c
        have hexp : ∀ a : Fin 5, starRingEnd ℂ (F1 a b c) * F1 a b c =
            ∑ i : Fin 2, ∑ i' : Fin 2,
              (starRingEnd ℂ (V a (idxI i)) * V a (idxI i')) * (starRingEnd ℂ (G b c i') * G b c i) := by
          intro a
          simp only [F1, map_sum, map_mul, starRingEnd_self_apply]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i' _; ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i' _
        rw [← Finset.sum_mul, hV_sum]
      simp_rw [ha_sum]
      have hswap2 :
          ∑ b : Fin 5, ∑ c : Fin 5, ∑ i : Fin 2, ∑ i' : Fin 2,
            A (idxI i) (idxI i') * (starRingEnd ℂ (G b c i') * G b c i) =
          ∑ i : Fin 2, ∑ i' : Fin 2,
            A (idxI i) (idxI i') * ∑ b : Fin 5, ∑ c : Fin 5, starRingEnd ℂ (G b c i') * G b c i := by
        have h1 : ∀ b : Fin 5,
            ∑ c : Fin 5, ∑ i : Fin 2, ∑ i' : Fin 2,
              A (idxI i) (idxI i') * (starRingEnd ℂ (G b c i') * G b c i) =
            ∑ i : Fin 2, ∑ i' : Fin 2, ∑ c : Fin 5,
              A (idxI i) (idxI i') * (starRingEnd ℂ (G b c i') * G b c i) := by
          intro b; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
      rw [hswap2]
      simp_rw [hG_gram, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro i' _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    have hsurj : Set.SurjOn mkS1 (↑(Finset.univ : Finset (Fin 2 × Fin 2 × Fin 3 × Fin 3 × Fin 2))) (↑S1_23) :=
      Finset.surjOn_of_injOn_of_card_le mkS1 (fun p _ => mkS1_bij.1 p)
        (fun a _ b _ h => mkS1_bij.2.1 h) (le_of_eq mkS1_bij.2.2.symm)
    unfold c1_23_complex
    rw [hF1, ← Finset.sum_nbij mkS1 (fun p _ => mkS1_bij.1 p) (fun a _ b _ h => mkS1_bij.2.1 h) hsurj
      (fun _ _ => rfl)]
    refine congrArg (2 * ·) ?_
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro i' _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    simp only [Fin.sum_univ_two]
    have hprod : ∀ b : Fin 2, ∏ x : Fin 5, A x (mkS1 (i, i', j, k, b) x) =
        A (idxI i) (idxI i') * A (oppI i) (idxJ j) * A (idxJ k) (oppI i') *
        A (remJ1 k) (if b = 0 then remJ1 j else remJ2 j) *
        A (remJ2 k) (if b = 0 then remJ2 j else remJ1 j) := by
      intro b
      rw [prod_fin5_by_IK i k (fun x => A x (mkS1 (i, i', j, k, b) x))]
      have hv := mkS1_vals i i' j k b
      simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    simp only [hprod, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    ring
  refine ⟨by rw [hpart, hS0], ?_, ?_, ?_, ?_⟩
  · have him := congrArg Complex.im hc1_eq
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at him
    linarith
  · have hre := congrArg Complex.re hc1_eq
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
    linarith
  · rw [← hc2_eq]; exact Complex.ofReal_im _
  · rw [← hc2_eq, Complex.ofReal_re]; exact hc2_nn

/-- `(2, 3)` Lieb block inequality for ANY permutation `g : Equiv.Perm (Fin 5)`. -/
theorem lieb_block_2_3 {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) (g : Equiv.Perm (Fin 5)) :
    (permanent ((A.submatrix g g).submatrix ![0, 1] ![0, 1]) *
      permanent ((A.submatrix g g).submatrix ![2, 3, 4] ![2, 3, 4])).re ≤ (permanent A).re := by
  have hAg : (A.submatrix g g).PosSemidef := hA.submatrix g
  obtain ⟨hdec, _, hc1_nn, _, hc2_nn⟩ := lieb_crossing_2_3 hAg
  rw [permanent_submatrix_perm g A] at hdec
  have hre := congrArg Complex.re hdec
  simp only [Complex.add_re] at hre
  linarith

/-! ### 2. Exact Hook Theorem (`e_4(λ) - e_5(λ) ≤ 4`) for `(S_5, [2, 1³])` -/

/-- Exact 4-variable Maclaurin SOS identity: `16 * e_3(a,b,c,d) ≤ (a+b+c+d)^3` for `a,b,c,d ≥ 0`. -/
lemma maclaurin4_e3 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    16 * (a * b * c + a * b * d + a * c * d + b * c * d) ≤ (a + b + c + d) ^ 3 := by
  have h : (a + b + c + d) ^ 3 - 16 * (a * b * c + a * b * d + a * c * d + b * c * d) =
      (a + b - c - d) ^ 2 * (a + b + c + d) + 4 * (a - b) ^ 2 * (c + d) + 4 * (c - d) ^ 2 * (a + b) := by
    ring
  have h1 : 0 ≤ (a + b - c - d) ^ 2 * (a + b + c + d) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ 4 * (a - b) ^ 2 * (c + d) := mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ 4 * (c - d) ^ 2 * (a + b) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- Exact 4-variable AM-GM: `256 * a * b * c * d ≤ (a + b + c + d)^4` for `a,b,c,d ≥ 0`. -/
lemma amgm4_pow4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h3 : 16 * (a * b * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
    linarith
  have h4 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by nlinarith [sq_nonneg (a + b - c - d)]
  have h5 : 16 * ((a + b) ^ 2 * (c + d) ^ 2) ≤ (a + b + c + d) ^ 4 := by
    have := mul_le_mul h4 h4 (by positivity) (sq_nonneg _)
    linarith
  linarith

/-- Elementary spectral inequality for `n = 5`:
if `λ : Fin 5 → ℝ` has `∀ i, 0 ≤ λ i` and `∑ i, λ i = 5`, then
`(∑ i, ∏ j ∈ Finset.univ.erase i, λ j) - (∏ i, λ i) ≤ 4`! -/
theorem e4_sub_e5_le_four (lam : Fin 5 → ℝ) (hnn : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 5) :
    (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, lam j) - (∏ i : Fin 5, lam i) ≤ 4 := by
  -- Pick index `k` minimizing `lam k`; then `0 ≤ lam k ≤ 1`!
  obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image Finset.univ lam (Finset.univ_nonempty)
  let t := lam k
  have ht0 : 0 ≤ t := hnn k
  have ht1 : t ≤ 1 := by
    have hle : ∑ _i : Fin 5, t ≤ ∑ i : Fin 5, lam i := Finset.sum_le_sum fun i _ => hk_min i (Finset.mem_univ i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hle
    linarith
  -- Reindex the remaining 4 elements via `k.succAbove : Fin 4 → Fin 5`!
  let a := lam (k.succAbove 0)
  let b := lam (k.succAbove 1)
  let c := lam (k.succAbove 2)
  let d := lam (k.succAbove 3)
  have ha : 0 ≤ a := hnn _
  have hb : 0 ≤ b := hnn _
  have hc : 0 ≤ c := hnn _
  have hd : 0 ≤ d := hnn _
  have habcd_sum : a + b + c + d = 5 - t := by
    have hs := Fin.sum_univ_succAbove lam k
    rw [hsum, Fin.sum_univ_four] at hs
    dsimp [a, b, c, d, t]; linarith
  have hprod5 : ∏ i : Fin 5, lam i = t * (a * b * c * d) := by
    rw [Fin.prod_univ_succAbove lam k, Fin.prod_univ_four]
  have he4_eq : ∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, lam j =
      a * b * c * d + t * (a * b * c + a * b * d + a * c * d + b * c * d) := by
    rw [Fin.sum_univ_succAbove (fun i => ∏ j ∈ Finset.univ.erase i, lam j) k]
    have hk_term : ∏ j ∈ Finset.univ.erase k, lam j = a * b * c * d := by
      have hbi : (Finset.univ.erase k) = Finset.univ.image k.succAbove := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun hx => let ⟨i, hi⟩ := Fin.exists_succAbove_eq hx; ⟨i, hi⟩, fun ⟨i, hi⟩ => hi ▸ Fin.succAbove_ne k i⟩
      rw [hbi, Finset.prod_image (fun _ _ _ _ h => Fin.succAbove_right_injective h), Fin.prod_univ_four]
    have hother : ∀ m : Fin 4,
        ∏ j ∈ Finset.univ.erase (k.succAbove m), lam j =
          t * ∏ r ∈ Finset.univ.erase m, lam (k.succAbove r) := by
      intro m
      have hmem : k ∈ Finset.univ.erase (k.succAbove m) :=
        Finset.mem_erase.mpr ⟨(Fin.succAbove_ne k m).symm, Finset.mem_univ k⟩
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      have hset : (Finset.univ.erase (k.succAbove m)).erase k = (Finset.univ.erase m).image k.succAbove := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        constructor
        · rintro ⟨hxk, hxm⟩
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hxk
          exact ⟨r, fun hrm => hxm (congrArg k.succAbove hrm), rfl⟩
        · rintro ⟨r, hrm, rfl⟩
          exact ⟨Fin.succAbove_ne k r, fun h => hrm (Fin.succAbove_right_injective h)⟩
      rw [hset, Finset.prod_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
    rw [hk_term]
    simp_rw [hother, ← Finset.mul_sum]
    have h4 : ∑ m : Fin 4, ∏ r ∈ Finset.univ.erase m, lam (k.succAbove r) =
        a * b * c + a * b * d + a * c * d + b * c * d := by
      rw [Fin.sum_univ_four]
      have e0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
      have e1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
      have e2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
      have e3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
      rw [e0, e1, e2, e3]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.prod_singleton]
      dsimp [a, b, c, d]; ring
    rw [h4]
  rw [he4_eq, hprod5]
  have ham4 := amgm4_pow4 ha hb hc hd
  have hmac := maclaurin4_e3 ha hb hc hd
  rw [habcd_sum] at ham4 hmac
  have hbound : 256 * ((1 - t) * (a * b * c * d) + t * (a * b * c + a * b * d + a * c * d + b * c * d)) ≤
      (5 - t) ^ 3 * (t ^ 2 + 10 * t + 5) := by
    have h1 : 256 * ((1 - t) * (a * b * c * d)) ≤ (1 - t) * (5 - t) ^ 4 := by
      have := mul_le_mul_of_nonneg_left ham4 (by linarith : 0 ≤ 1 - t)
      linarith
    have h2 : 256 * (t * (a * b * c + a * b * d + a * c * d + b * c * d)) ≤ 16 * t * (5 - t) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hmac ht0
      linarith
    have hpoly : (1 - t) * (5 - t) ^ 4 + 16 * t * (5 - t) ^ 3 = (5 - t) ^ 3 * (t ^ 2 + 10 * t + 5) := by ring
    linarith
  have hfac : 1024 - (5 - t) ^ 3 * (t ^ 2 + 10 * t + 5) = (t - 1) ^ 2 * (t ^ 3 - 3 * t ^ 2 - 77 * t + 399) := by
    ring
  have hcubic : 0 ≤ t ^ 3 - 3 * t ^ 2 - 77 * t + 399 := by nlinarith [sq_nonneg t]
  have hnonneg : 0 ≤ 1024 - (5 - t) ^ 3 * (t ^ 2 + 10 * t + 5) := by
    rw [hfac]; exact mul_nonneg (sq_nonneg _) hcubic
  linarith

/-- For any `5 × 5` matrix `B`, the diagonal entry `(B.adjugate) k k` equals the `4 × 4` principal minor `det (B[k^c])`. -/
lemma adjugate_diag_eq_minor {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) :
    B.adjugate k k = (B.submatrix k.succAbove k.succAbove).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ k]
  rw [Finset.sum_eq_single k]
  · simp [Matrix.updateRow_self, Pi.single_eq_same, ← two_mul, pow_mul]
  · intro j _ hjk
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- For any `5 × 5` correlation matrix `B`, `∑ k : Fin 5, det(B[k^c]) - det(B) ≤ 4`! -/
theorem sum_det4_sub_det5_le_four {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (∑ k : Fin 5, (B.submatrix k.succAbove k.succAbove).det).re - (B.det).re ≤ 4 := by
  let lam : Fin 5 → ℝ := hB.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hB.eigenvalues_nonneg i
  let U : Matrix (Fin 5) (Fin 5) ℂ := hB.isHermitian.eigenvectorUnitary
  let D : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal (RCLike.ofReal ∘ lam)
  have hsp : B = U * D * Uᴴ := hB.isHermitian.spectral_theorem
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hUdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
  -- 1. `∑ i, lam i = 5`
  have htr : ∑ i : Fin 5, lam i = 5 := by
    have htrC : B.trace = ((∑ i : Fin 5, lam i : ℝ) : ℂ) := by
      calc B.trace = (U * D * Uᴴ).trace := by rw [← hsp]
      _ = (Uᴴ * (U * D)).trace := Matrix.trace_mul_comm _ _
      _ = D.trace := by rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      _ = ((∑ i : Fin 5, lam i : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]; simp [D, Matrix.trace]
    have htr5 : B.trace = (5 : ℂ) := by simp [Matrix.trace, hdiag]
    have hre := congrArg Complex.re (htrC.symm.trans htr5)
    simpa using hre
  -- 2. `B.det = ∏ i, lam i`
  have hdet : B.det = ((∏ i : Fin 5, lam i : ℝ) : ℂ) := by
    calc B.det = (U * D * Uᴴ).det := by rw [← hsp]
    _ = U.det * D.det * Uᴴ.det := by simp [Matrix.det_mul]
    _ = (U.det * Uᴴ.det) * D.det := by ring
    _ = D.det := by rw [hUdet, one_mul]
    _ = ((∏ i : Fin 5, lam i : ℝ) : ℂ) := by
          rw [Matrix.det_diagonal, Complex.ofReal_prod]; rfl
  -- 3. `B.adjugate.trace = ∑ i, ∏ j ≠ i, lam j`
  have hadj_U : U.adjugate = U.det • Uᴴ := by
    calc U.adjugate = (Uᴴ * U) * U.adjugate := by rw [hU2, Matrix.one_mul]
    _ = Uᴴ * (U * U.adjugate) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (U.det • 1) := by rw [Matrix.mul_adjugate]
    _ = U.det • Uᴴ := by simp
  have hadj_Uh : Uᴴ.adjugate = Uᴴ.det • U := by
    calc Uᴴ.adjugate = (U * Uᴴ) * Uᴴ.adjugate := by rw [hU1, Matrix.one_mul]
    _ = U * (Uᴴ * Uᴴ.adjugate) := by rw [Matrix.mul_assoc]
    _ = U * (Uᴴ.det • 1) := by rw [Matrix.mul_adjugate]
    _ = Uᴴ.det • U := by simp
  have hadj_B : B.adjugate = U * D.adjugate * Uᴴ := by
    calc B.adjugate = (U * D * Uᴴ).adjugate := by rw [← hsp]
    _ = Uᴴ.adjugate * (U * D).adjugate := Matrix.adjugate_mul_distrib (U * D) Uᴴ
    _ = Uᴴ.adjugate * (D.adjugate * U.adjugate) := by rw [Matrix.adjugate_mul_distrib U D]
    _ = (Uᴴ.det • U) * (D.adjugate * (U.det • Uᴴ)) := by rw [hadj_Uh, hadj_U]
    _ = (U.det * Uᴴ.det) • (U * D.adjugate * Uᴴ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = U * D.adjugate * Uᴴ := by rw [hUdet, one_smul]
  have hadj_tr : B.adjugate.trace = ((∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, lam j : ℝ) : ℂ) := by
    have htrD : B.adjugate.trace = D.adjugate.trace := by
      calc B.adjugate.trace = (U * D.adjugate * Uᴴ).trace := by rw [hadj_B]
      _ = (Uᴴ * (U * D.adjugate)).trace := Matrix.trace_mul_comm _ _
      _ = D.adjugate.trace := by rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [htrD, Complex.ofReal_sum, Matrix.trace]
    apply Finset.sum_congr rfl; intro i _
    simp only [Matrix.diag_apply, adjugate_diag_eq_minor]
    have hsub : D.submatrix i.succAbove i.succAbove = Matrix.diagonal (fun r : Fin 4 => (lam (i.succAbove r) : ℂ)) := by
      ext a b
      simp only [D, Matrix.submatrix_apply, Matrix.diagonal_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      by_cases hab : a = b
      · subst hab; simp
      · have : i.succAbove a ≠ i.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
        simp [hab, this]
    rw [hsub, Matrix.det_diagonal, Complex.ofReal_prod]
    have hset : Finset.univ.erase i = Finset.univ.image i.succAbove := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      exact ⟨fun hx => let ⟨r, hr⟩ := Fin.exists_succAbove_eq hx; ⟨r, hr⟩, fun ⟨r, hr⟩ => hr ▸ Fin.succAbove_ne i r⟩
    rw [hset, Finset.prod_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
  have hsum_minors : ∑ k : Fin 5, (B.submatrix k.succAbove k.succAbove).det = B.adjugate.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, adjugate_diag_eq_minor]
  rw [hsum_minors, hadj_tr, hdet, Complex.ofReal_re, Complex.ofReal_re]
  exact e4_sub_e5_le_four lam hlam_nn htr

end LiebSubgroup
