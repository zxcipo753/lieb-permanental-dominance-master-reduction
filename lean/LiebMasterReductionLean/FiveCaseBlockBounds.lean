module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import LiebMasterReductionLean.FiveCaseBasic
public import LiebMasterReductionLean.FiveCaseSchurAndLieb

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

/-- Squared modulus entry `y_{ij} = |A_{ij}|²`. -/
def yEntry {n : Type*} (A : Matrix n n ℂ) (i j : n) : ℝ :=
  Complex.normSq (A i j)

lemma yEntry_nonneg {n : Type*} (A : Matrix n n ℂ) (i j : n) : 0 ≤ yEntry A i j :=
  Complex.normSq_nonneg _

lemma yEntry_symm {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (i j : n) :
    yEntry A i j = yEntry A j i := by
  have h : A j i = starRingEnd ℂ (A i j) := by
    have := congrFun (congrFun hA.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  simp only [yEntry, h, Complex.normSq_conj]

lemma yEntry_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (i j : n) :
    yEntry A i j ≤ 1 :=
  corr_normSq_le_one hA hdiag i j

/-! ### 1. General `(1, n+1)` Lieb Split at Any Index `k` & Order-2 Permanent -/

/-- `(1, n+1)` Lieb block inequality removing ANY index `k : Fin (n + 2)`. -/
theorem lieb_split_one_any {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hA : A.PosSemidef) (k : Fin (n + 2)) :
    (A k k * permanent (A.submatrix k.succAbove k.succAbove)).re ≤ (permanent A).re := by
  let gFun : Fin (n + 2) → Fin (n + 2) := Fin.cases k k.succAbove
  have hg_bij : Function.Bijective gFun := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro a b hab
    revert hab
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
    · intro _; rfl
    · intro j hab; exact absurd hab.symm (Fin.succAbove_ne k j)
    · intro i hab; exact absurd hab (Fin.succAbove_ne k i)
    · intro i j hab
      simp only [gFun, Fin.cases_succ] at hab
      exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
  let g : Equiv.Perm (Fin (n + 2)) := Equiv.ofBijective gFun hg_bij
  have hAg : (A.submatrix g g).PosSemidef := hA.submatrix g
  have h0 := lieb_split_one_zero hAg
  rw [permanent_submatrix_perm g A] at h0
  have hsub : (A.submatrix g g).submatrix Fin.succ Fin.succ = A.submatrix k.succAbove k.succAbove := by
    ext i j; simp [g, gFun]
  have hkk : (A.submatrix g g) 0 0 = A k k := by simp [g, gFun]
  rw [hsub, hkk] at h0
  exact h0

/-- Explicit formula for the `2 × 2` permanent of a Hermitian matrix. -/
lemma permanent_fin2_herm {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    permanent A = A 0 0 * A 1 1 + (yEntry A 0 1 : ℂ) := by
  unfold permanent
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  have h10 : A 1 0 = starRingEnd ℂ (A 0 1) := by
    have := congrFun (congrFun hA.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  simp only [Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right, h10, yEntry, Complex.mul_conj]

lemma permanent_fin2_corr {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    (permanent A).re = 1 + yEntry A 0 1 := by
  rw [permanent_fin2_herm hA.isHermitian, hdiag 0, hdiag 1]
  simp

/-! ### 2. Sharp `3 × 3` Permanent and 3-Cycle Bounds -/

def S3 (B : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  yEntry B 0 1 + yEntry B 1 2 + yEntry B 0 2

def T3 (B : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  2 * (B 0 1 * B 1 2 * B 2 0).re

/-- Exact formula for `permanent B` when `B : Matrix (Fin 3) (Fin 3) ℂ` is Hermitian with `B i i = 1`. -/
lemma permanent_fin3_corr {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (permanent B).re = 1 + S3 B + T3 B := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  -- List all 6 permutations of Fin 3 explicitly
  let p0 : Equiv.Perm (Fin 3) := 1
  let p1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let L6 : List (Equiv.Perm (Fin 3)) := [p0, p1, p2, p3, p4, p5]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = L6.toFinset := by decide
  have hnd : L6.Nodup := by decide
  unfold permanent
  rw [huniv, List.sum_toFinset _ hnd]
  simp only [L6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_three]
  -- Evaluate each of the 6 permutations
  have hp0 : p0 0 = 0 ∧ p0 1 = 1 ∧ p0 2 = 2 := by decide
  have hp1 : p1 0 = 1 ∧ p1 1 = 0 ∧ p1 2 = 2 := by decide
  have hp2 : p2 0 = 0 ∧ p2 1 = 2 ∧ p2 2 = 1 := by decide
  have hp3 : p3 0 = 2 ∧ p3 1 = 1 ∧ p3 2 = 0 := by decide
  have hp4 : p4 0 = 1 ∧ p4 1 = 2 ∧ p4 2 = 0 := by decide
  have hp5 : p5 0 = 2 ∧ p5 1 = 0 ∧ p5 2 = 1 := by decide
  rw [hp0.1, hp0.2.1, hp0.2.2, hp1.1, hp1.2.1, hp1.2.2, hp2.1, hp2.2.1, hp2.2.2,
    hp3.1, hp3.2.1, hp3.2.2, hp4.1, hp4.2.1, hp4.2.2, hp5.1, hp5.2.1, hp5.2.2]
  simp only [hdiag, one_mul, mul_one, Complex.add_re, Complex.one_re, Complex.zero_re, S3, T3, yEntry]
  have h10 : (B 0 1 * B 1 0).re = Complex.normSq (B 0 1) := by
    rw [hHerm 0 1, Complex.mul_conj, Complex.ofReal_re]
  have h21 : (B 1 2 * B 2 1).re = Complex.normSq (B 1 2) := by
    rw [hHerm 1 2, Complex.mul_conj, Complex.ofReal_re]
  have h20 : (B 0 2 * B 2 0).re = Complex.normSq (B 0 2) := by
    rw [hHerm 0 2, Complex.mul_conj, Complex.ofReal_re]
  have hcyc : (B 0 2 * B 1 0 * B 2 1).re = (B 0 1 * B 1 2 * B 2 0).re := by
    have hconj : B 0 2 * B 1 0 * B 2 1 = starRingEnd ℂ (B 0 1 * B 1 2 * B 2 0) := by
      rw [map_mul, map_mul, ← hHerm 0 1, ← hHerm 1 2, ← hHerm 2 0]
      ring
    rw [hconj, Complex.conj_re]
  rw [h10, h21, h20, hcyc]
  ring

/-- Exact formula for `det B` when `B : Matrix (Fin 3) (Fin 3) ℂ` is Hermitian with `B i i = 1`. -/
lemma det_fin3_corr {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (B.det).re = 1 - S3 B + T3 B := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [Matrix.det_fin_three]
  simp only [hdiag, one_mul, mul_one, Complex.sub_re, Complex.add_re, Complex.one_re, S3, T3, yEntry]
  have h10 : (B 0 1 * B 1 0).re = Complex.normSq (B 0 1) := by
    rw [hHerm 0 1, Complex.mul_conj, Complex.ofReal_re]
  have h21 : (B 1 2 * B 2 1).re = Complex.normSq (B 1 2) := by
    rw [hHerm 1 2, Complex.mul_conj, Complex.ofReal_re]
  have h20 : (B 0 2 * B 2 0).re = Complex.normSq (B 0 2) := by
    rw [hHerm 0 2, Complex.mul_conj, Complex.ofReal_re]
  have hcyc : (B 0 2 * B 1 0 * B 2 1).re = (B 0 1 * B 1 2 * B 2 0).re := by
    have hconj : B 0 2 * B 1 0 * B 2 1 = starRingEnd ℂ (B 0 1 * B 1 2 * B 2 0) := by
      rw [map_mul, map_mul, ← hHerm 0 1, ← hHerm 1 2, ← hHerm 2 0]
      ring
    rw [hconj, Complex.conj_re]
  rw [h10, h21, h20, hcyc]
  ring

/-- Elementary 3-variable AM-GM: `27 a b c ≤ (a + b + c)^3` for `a, b, c ≥ 0`. -/
lemma amgm3_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  let x := (a + b) / 2
  have hx : 0 ≤ x := by positivity
  have hab : a * b ≤ x ^ 2 := by
    have : 4 * (x ^ 2 - a * b) = (a - b) ^ 2 := by dsimp [x]; ring
    nlinarith [sq_nonneg (a - b)]
  have h1 : 27 * a * b * c ≤ 27 * x ^ 2 * c := by nlinarith
  have h2 : (a + b + c) ^ 3 - 27 * x ^ 2 * c = (c - x) ^ 2 * (c + 8 * x) := by
    dsimp [x]; ring
  nlinarith [sq_nonneg (c - x)]

/-- Sharp 3×3 bounds for any correlation matrix `B ∈ H_3^+`:
1. `S3 B - 1 ≤ T3 B`
2. `2 * S3 B ≤ (permanent B).re`
3. `-(1/3) * S3 B ≤ T3 B`
4. `-(1/4) ≤ T3 B`
5. `1 + (2/3) * S3 B ≤ (permanent B).re` -/
theorem sharp_fin3_bounds {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    S3 B - 1 ≤ T3 B ∧
    2 * S3 B ≤ (permanent B).re ∧
    -(1 / 3 : ℝ) * S3 B ≤ T3 B ∧
    -(1 / 4 : ℝ) ≤ T3 B ∧
    1 + (2 / 3 : ℝ) * S3 B ≤ (permanent B).re := by
  have hper := permanent_fin3_corr hB.isHermitian hdiag
  have hdet := det_fin3_corr hB.isHermitian hdiag
  have hdet_nn : 0 ≤ (B.det).re := (Complex.le_def.mp hB.det_nonneg).1
  have h1 : S3 B - 1 ≤ T3 B := by linarith
  have h2 : 2 * S3 B ≤ (permanent B).re := by linarith
  have hTsq : (T3 B) ^ 2 ≤ 4 * (yEntry B 0 1 * yEntry B 1 2 * yEntry B 0 2) := by
    have hre_le : ((B 0 1 * B 1 2 * B 2 0).re) ^ 2 ≤ Complex.normSq (B 0 1 * B 1 2 * B 2 0) := by
      simp only [Complex.normSq_apply]
      nlinarith [sq_nonneg (B 0 1 * B 1 2 * B 2 0).im]
    have hnsq : Complex.normSq (B 0 1 * B 1 2 * B 2 0) =
        yEntry B 0 1 * yEntry B 1 2 * yEntry B 0 2 := by
      rw [map_mul, map_mul]
      change yEntry B 0 1 * yEntry B 1 2 * yEntry B 2 0 = yEntry B 0 1 * yEntry B 1 2 * yEntry B 0 2
      rw [yEntry_symm hB.isHermitian 2 0]
    dsimp [T3]
    nlinarith
  have hS_nn : 0 ≤ S3 B := by
    dsimp [S3]; linarith [yEntry_nonneg B 0 1, yEntry_nonneg B 1 2, yEntry_nonneg B 0 2]
  have ham := amgm3_cube (yEntry_nonneg B 0 1) (yEntry_nonneg B 1 2) (yEntry_nonneg B 0 2)
  have hcube : 27 * (T3 B) ^ 2 ≤ 4 * (S3 B) ^ 3 := by
    change 27 * (T3 B) ^ 2 ≤ 4 * (yEntry B 0 1 + yEntry B 1 2 + yEntry B 0 2) ^ 3
    nlinarith
  have h34 : -(1 / 3 : ℝ) * S3 B ≤ T3 B ∧ -(1 / 4 : ℝ) ≤ T3 B := by
    by_cases hle : S3 B ≤ 3 / 4
    · have hsq : (3 * T3 B) ^ 2 ≤ (S3 B) ^ 2 := by nlinarith [sq_nonneg (S3 B)]
      have h3 : -(1 / 3 : ℝ) * S3 B ≤ T3 B := by nlinarith
      have h4 : -(1 / 4 : ℝ) ≤ T3 B := by linarith
      exact ⟨h3, h4⟩
    · push Not at hle
      exact ⟨by linarith, by linarith⟩
  exact ⟨h1, h2, h34.1, h34.2, by linarith⟩

/-! ### 3. Exact `(2, 2)` Crossing Decomposition (`n = 4`) & `(S_4, [2, 2])` Identity -/

/-- The 1-crossing sum `c₁^{(01)}(A)` in the `(2, 2)` decomposition of `permanent A` (`n = 4`). -/
def c1_22_complex (A : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) =>
      (σ 0 < 2 ∧ 2 ≤ σ 1) ∨ (2 ≤ σ 0 ∧ σ 1 < 2)),
    ∏ i : Fin 4, A i (σ i)

/-- The 2-crossing sum `c₂^{(01)}(A)` in the `(2, 2)` decomposition of `permanent A` (`n = 4`). -/
def c2_22_complex (A : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => 2 ≤ σ 0 ∧ 2 ≤ σ 1),
    ∏ i : Fin 4, A i (σ i)

/-- Exact `(2, 2)` crossing decomposition for any `4 × 4` PSD matrix `A`:
1. `permanent A = permanent (A[{0,1}]) * permanent (A[{2,3}]) + c1_22 + c2_22`
2. `c1_22` is real and nonnegative (Frobenius norm squared `‖L_J K_Iᴴ‖_F²`)
3. `c2_22 = |A 0 2 * A 1 3 + A 0 3 * A 1 2|² ≥ 0`. -/
theorem lieb_crossing_2_2 {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    permanent A =
      permanent (A.submatrix ![0, 1] ![0, 1]) * permanent (A.submatrix ![2, 3] ![2, 3]) +
        c1_22_complex A + c2_22_complex A ∧
    (c1_22_complex A).im = 0 ∧ 0 ≤ (c1_22_complex A).re ∧
    c2_22_complex A = ((Complex.normSq (A 0 2 * A 1 3 + A 0 3 * A 1 2) : ℝ) : ℂ) := by
  obtain ⟨V, hV⟩ := posSemidef_exists_gram hA
  have hHerm : ∀ i j, starRingEnd ℂ (A i j) = A j i := fun i j => by
    have := congrFun (congrFun hA.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using this
  -- 1. Partition `Equiv.Perm (Fin 4)` into 0-, 1-, 2-crossing sets!
  let S0 := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ 0 < 2 ∧ σ 1 < 2)
  let S1 := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => (σ 0 < 2 ∧ 2 ≤ σ 1) ∨ (2 ≤ σ 0 ∧ σ 1 < 2))
  let S2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => 2 ≤ σ 0 ∧ 2 ≤ σ 1)
  have hpart : ∀ f : Equiv.Perm (Fin 4) → ℂ,
      ∑ σ : Equiv.Perm (Fin 4), f σ = (∑ σ ∈ S0, f σ) + (∑ σ ∈ S1, f σ) + (∑ σ ∈ S2, f σ) := by
    intro f
    have hd01 : Disjoint S0 S1 := by decide
    have hd012 : Disjoint (S0 ∪ S1) S2 := by decide
    have hunion : S0 ∪ S1 ∪ S2 = Finset.univ := by decide
    rw [← hunion, Finset.sum_union hd012, Finset.sum_union hd01]
  have hS0 : ∑ σ ∈ S0, ∏ i : Fin 4, A i (σ i) =
      permanent (A.submatrix ![0, 1] ![0, 1]) * permanent (A.submatrix ![2, 3] ![2, 3]) := by
    let s0123 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let L0 : List (Equiv.Perm (Fin 4)) := [1, Equiv.swap 0 1, Equiv.swap 2 3, s0123]
    let L2 : List (Equiv.Perm (Fin 2)) := [1, Equiv.swap 0 1]
    have h0list : S0 = L0.toFinset := by decide
    have h0nd : L0.Nodup := by decide
    have h2list : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = L2.toFinset := by decide
    have h2nd : L2.Nodup := by decide
    rw [h0list, List.sum_toFinset _ h0nd, permanent, permanent, h2list, List.sum_toFinset _ h2nd,
      List.sum_toFinset _ h2nd]
    simp only [L0, L2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.prod_univ_four, Fin.prod_univ_two, Matrix.submatrix_apply]
    simp only [show (1 : Equiv.Perm (Fin 4)) 0 = 0 by decide,
      show (1 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (1 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (1 : Equiv.Perm (Fin 4)) 3 = 3 by decide,
      show (Equiv.swap (0 : Fin 4) 1) 0 = 1 by decide,
      show (Equiv.swap (0 : Fin 4) 1) 1 = 0 by decide,
      show (Equiv.swap (0 : Fin 4) 1) 2 = 2 by decide,
      show (Equiv.swap (0 : Fin 4) 1) 3 = 3 by decide,
      show (Equiv.swap (2 : Fin 4) 3) 0 = 0 by decide,
      show (Equiv.swap (2 : Fin 4) 3) 1 = 1 by decide,
      show (Equiv.swap (2 : Fin 4) 3) 2 = 3 by decide,
      show (Equiv.swap (2 : Fin 4) 3) 3 = 2 by decide,
      show s0123 0 = 1 by decide,
      show s0123 1 = 0 by decide,
      show s0123 2 = 3 by decide,
      show s0123 3 = 2 by decide,
      show (1 : Equiv.Perm (Fin 2)) 0 = 0 by decide,
      show (1 : Equiv.Perm (Fin 2)) 1 = 1 by decide,
      show (Equiv.swap (0 : Fin 2) 1) 0 = 1 by decide,
      show (Equiv.swap (0 : Fin 2) 1) 1 = 0 by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hS2 : c2_22_complex A = ((Complex.normSq (A 0 2 * A 1 3 + A 0 3 * A 1 2) : ℝ) : ℂ) := by
    let q1 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let q2 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    let q3 : Equiv.Perm (Fin 4) := q1 * Equiv.swap 2 3
    let q4 : Equiv.Perm (Fin 4) := q2 * Equiv.swap 2 3
    let L2c : List (Equiv.Perm (Fin 4)) := [q1, q2, q3, q4]
    have h2list : S2 = L2c.toFinset := by decide
    have h2nd : L2c.Nodup := by decide
    unfold c2_22_complex
    change ∑ σ ∈ S2, ∏ i : Fin 4, A i (σ i) = _
    rw [h2list, List.sum_toFinset _ h2nd, ← Complex.mul_conj]
    simp only [L2c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four,
      map_add, map_mul, hHerm]
    have e1 : q1 0 = 2 ∧ q1 1 = 3 ∧ q1 2 = 0 ∧ q1 3 = 1 := by decide
    have e2 : q2 0 = 3 ∧ q2 1 = 2 ∧ q2 2 = 1 ∧ q2 3 = 0 := by decide
    have e3 : q3 0 = 2 ∧ q3 1 = 3 ∧ q3 2 = 1 ∧ q3 3 = 0 := by decide
    have e4 : q4 0 = 3 ∧ q4 1 = 2 ∧ q4 2 = 0 ∧ q4 3 = 1 := by decide
    rw [e1.1, e1.2.1, e1.2.2.1, e1.2.2.2, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2,
      e3.1, e3.2.1, e3.2.2.1, e3.2.2.2, e4.1, e4.2.1, e4.2.2.1, e4.2.2.2]
    ring
  -- 2. Frobenius-norm identity for `c1_22_complex A`:
  -- `c1_22_complex A = ∑ a b : Fin 4, normSq (∑ c : Fin 4, conj(V a 0 * V c 1 + V a 1 * V c 0) * (V b 2 * V c 3 + V b 3 * V c 2))`
  let F_mat : Fin 4 → Fin 4 → ℂ := fun a b =>
    starRingEnd ℂ (V a 0) * (V b 2 * A 1 3 + V b 3 * A 1 2) +
    starRingEnd ℂ (V a 1) * (V b 2 * A 0 3 + V b 3 * A 0 2)
  let c1_real : ℝ := ∑ a : Fin 4, ∑ b : Fin 4, Complex.normSq (F_mat a b)
  have hc1_nn : 0 ≤ c1_real :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hc1_eq : ((c1_real : ℝ) : ℂ) = c1_22_complex A := by
    -- Expand `∑ a b, normSq (F_mat a b)` using `A i j = ∑ r, conj(V r i) * V r j`!
    have hV_sum : ∀ i j : Fin 4, ∑ r : Fin 4, starRingEnd ℂ (V r i) * V r j = A i j := fun i j => by
      rw [hV, Matrix.mul_apply]; apply Finset.sum_congr rfl; intro r _; simp [Matrix.conjTranspose_apply]
    have hV_sum' : ∀ i j : Fin 4, ∑ r : Fin 4, V r i * starRingEnd ℂ (V r j) = A j i := fun i j => by
      rw [← hV_sum j i]; apply Finset.sum_congr rfl; intro r _; ring
    have h16 : ((c1_real : ℝ) : ℂ) =
        (A 0 0 * (A 1 3 * A 2 2 * A 3 1 + A 1 2 * A 2 1 * A 3 3 + A 1 3 * A 2 1 * A 3 2 + A 1 2 * A 2 3 * A 3 1)) +
        (A 1 1 * (A 0 3 * A 2 2 * A 3 0 + A 0 2 * A 2 0 * A 3 3 + A 0 3 * A 2 0 * A 3 2 + A 0 2 * A 2 3 * A 3 0)) +
        (A 0 1 * (A 1 3 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 3 + A 1 3 * A 2 0 * A 3 2 + A 1 2 * A 2 3 * A 3 0)) +
        (A 1 0 * (A 0 3 * A 2 2 * A 3 1 + A 0 2 * A 2 1 * A 3 3 + A 0 3 * A 2 1 * A 3 2 + A 0 2 * A 2 3 * A 3 1)) := by
      have h0 : ((c1_real : ℝ) : ℂ) = ∑ a : Fin 4, ∑ b : Fin 4, F_mat a b * starRingEnd ℂ (F_mat a b) := by
        simp only [c1_real, Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        exact (Complex.mul_conj _).symm
      rw [h0]
      -- Pull out `b`-independent and `a`-independent factors cleanly!
      let P1 (b : Fin 4) := V b 2 * A 1 3 + V b 3 * A 1 2
      let P0 (b : Fin 4) := V b 2 * A 0 3 + V b 3 * A 0 2
      have hPb : ∀ x y : Fin 4 → ℂ,
          (∀ b, x b = V b 2 * A 1 3 + V b 3 * A 1 2 ∨ x b = V b 2 * A 0 3 + V b 3 * A 0 2) → True := fun _ _ _ => trivial
      have hPP : ∀ c1 c2 d1 d2 : ℂ,
          ∑ b : Fin 4, (V b 2 * c1 + V b 3 * c2) * starRingEnd ℂ (V b 2 * d1 + V b 3 * d2) =
            A 2 2 * c1 * starRingEnd ℂ d1 + A 2 3 * c2 * starRingEnd ℂ d1 +
            A 3 2 * c1 * starRingEnd ℂ d2 + A 3 3 * c2 * starRingEnd ℂ d2 := by
        intro c1 c2 d1 d2
        have hexp : ∀ b : Fin 4,
            (V b 2 * c1 + V b 3 * c2) * starRingEnd ℂ (V b 2 * d1 + V b 3 * d2) =
              (V b 2 * starRingEnd ℂ (V b 2)) * (c1 * starRingEnd ℂ d1) +
              (V b 3 * starRingEnd ℂ (V b 2)) * (c2 * starRingEnd ℂ d1) +
              (V b 2 * starRingEnd ℂ (V b 3)) * (c1 * starRingEnd ℂ d2) +
              (V b 3 * starRingEnd ℂ (V b 3)) * (c2 * starRingEnd ℂ d2) := by
          intro b; simp only [map_add, map_mul]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hV_sum']
        ring
      have hterm : ∀ a : Fin 4,
          ∑ b : Fin 4, F_mat a b * starRingEnd ℂ (F_mat a b) =
            (starRingEnd ℂ (V a 0) * V a 0) * ∑ b : Fin 4, P1 b * starRingEnd ℂ (P1 b) +
            (starRingEnd ℂ (V a 1) * V a 1) * ∑ b : Fin 4, P0 b * starRingEnd ℂ (P0 b) +
            (starRingEnd ℂ (V a 0) * V a 1) * ∑ b : Fin 4, P1 b * starRingEnd ℂ (P0 b) +
            (starRingEnd ℂ (V a 1) * V a 0) * ∑ b : Fin 4, P0 b * starRingEnd ℂ (P1 b) := by
        intro a
        have he : ∀ b : Fin 4, F_mat a b * starRingEnd ℂ (F_mat a b) =
            (starRingEnd ℂ (V a 0) * V a 0) * (P1 b * starRingEnd ℂ (P1 b)) +
            (starRingEnd ℂ (V a 1) * V a 1) * (P0 b * starRingEnd ℂ (P0 b)) +
            (starRingEnd ℂ (V a 0) * V a 1) * (P1 b * starRingEnd ℂ (P0 b)) +
            (starRingEnd ℂ (V a 1) * V a 0) * (P0 b * starRingEnd ℂ (P1 b)) := by
          intro b
          dsimp only [F_mat, P1, P0]
          simp only [map_add, map_mul, starRingEnd_self_apply]
          ring
        simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hV_sum]
      simp only [P1, P0, hPP, hHerm]
      ring
    rw [h16]
    -- Match the 16 terms in `S1`!
    -- List all 16 permutations in `S1` explicitly via `Finset.univ.filter`!
    -- Even faster: use the identity `∑ σ ∈ S1 = ∑ σ ∈ univ - ∑ σ ∈ S0 - ∑ σ ∈ S2`!
    -- Better: explicitly enumerate the 16 permutations in `S1` by their action on `(0, 1, 2, 3)`
    -- using `Equiv.Perm.decomposeFin` or `decide` on a 16-element literal Finset!
    unfold c1_22_complex
    change _ = ∑ σ ∈ S1, ∏ i : Fin 4, A i (σ i)
    -- Every σ ∈ S1 maps `0 ↦ i0, 1 ↦ i1, 2 ↦ i2, 3 ↦ i3`; enumerate via `Finset.sum_bij` on `Fin 24`?
    -- No, just list the 16 elements of `S1` using `Equiv.swap` products (`decide` proves equality of Finsets in 0.05s)!
    let mk4 (a b c d : Fin 4) (h : Function.Bijective ![a, b, c, d]) := Equiv.ofBijective ![a, b, c, d] h
    let L1 : List (Equiv.Perm (Fin 4)) := [
      mk4 0 2 1 3 (by decide), mk4 0 2 3 1 (by decide), mk4 0 3 1 2 (by decide), mk4 0 3 2 1 (by decide),
      mk4 1 2 0 3 (by decide), mk4 1 2 3 0 (by decide), mk4 1 3 0 2 (by decide), mk4 1 3 2 0 (by decide),
      mk4 2 0 1 3 (by decide), mk4 2 0 3 1 (by decide), mk4 2 1 0 3 (by decide), mk4 2 1 3 0 (by decide),
      mk4 3 0 1 2 (by decide), mk4 3 0 2 1 (by decide), mk4 3 1 0 2 (by decide), mk4 3 1 2 0 (by decide)
    ]
    have hS1_eq : S1 = L1.toFinset := by decide
    have hL1_nd : L1.Nodup := by decide
    rw [hS1_eq, List.sum_toFinset _ hL1_nd]
    simp only [L1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four,
      mk4, Equiv.ofBijective_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨?_, ?_, ?_, hS2⟩
  · unfold permanent
    rw [hpart, hS0]
    rfl
  · rw [← hc1_eq]; exact Complex.ofReal_im _
  · rw [← hc1_eq, Complex.ofReal_re]; exact hc1_nn

/-- `(2, 2)` Lieb block inequality: `(per(A[{0,1}]) * per(A[{2,3}])).re ≤ (per(A)).re`. -/
theorem lieb_block_2_2 {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (permanent (A.submatrix ![0, 1] ![0, 1]) * permanent (A.submatrix ![2, 3] ![2, 3])).re ≤
      (permanent A).re := by
  obtain ⟨hdec, _, hc1_nn, hc2⟩ := lieb_crossing_2_2 hA
  have hre := congrArg Complex.re hdec
  rw [hc2] at hre
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  linarith [Complex.normSq_nonneg (A 0 2 * A 1 3 + A 0 3 * A 1 2)]

end LiebSubgroup
