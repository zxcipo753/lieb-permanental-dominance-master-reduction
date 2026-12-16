module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import LiebMasterReductionLean.FiveCaseBasic

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

/-! ### Universal Cholesky + Diagonally-Dominant PSD Certificate Verifier -/

/-- If `E : Matrix (Fin n) (Fin n) ℝ` is symmetric and diagonally dominant
(`∀ i, ∑ j ≠ i, |E i j| ≤ E i i`), then `∑ i, ∑ j, E i j * v i * v j ≥ 0` for all `v : Fin n → ℝ`. -/
lemma quadForm_nonneg_of_diagDom {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hSym : ∀ i j, E i j = E j i)
    (hDD : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ E i i)
    (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, E i j * v i * v j := by
  have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * (v j) ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * (v i) ^ 2 := by
    have hite : ∀ f : Fin n → Fin n → ℝ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
      intro f
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [hite, hite, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji, hSym j i]
  have hdecomp :
      2 * (∑ i : Fin n, ∑ j : Fin n, E i j * v i * v j) =
        2 * (∑ i : Fin n, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (v i) ^ 2) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (|E i j| * (v i) ^ 2 + 2 * E i j * v i * v j + |E i j| * (v j) ^ 2) := by
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, E i j * v i * v j =
        (∑ i : Fin n, E i i * (v i) ^ 2) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, E i j * v i * v j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have h1 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (|E i j| * (v i) ^ 2 + 2 * E i j * v i * v j + |E i j| * (v j) ^ 2) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * (v i) ^ 2) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, 2 * E i j * v i * v j) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * (v j) ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
    have hdiag_pull : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * (v i) ^ 2 =
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |E i j|) * (v i) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
    have htwo_pull : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, 2 * E i j * v i * v j =
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, E i j * v i * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have hsub : ∑ i : Fin n, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (v i) ^ 2 =
        (∑ i : Fin n, E i i * (v i) ^ 2) -
          (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |E i j|) * (v i) ^ 2) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, h1, hswap, hdiag_pull, htwo_pull, hsub]
    ring
  have hterm1 : 0 ≤ ∑ i : Fin n, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hDD i)) (sq_nonneg _)
  have hterm2 : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (|E i j| * (v i) ^ 2 + 2 * E i j * v i * v j + |E i j| * (v j) ^ 2) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rcases le_or_gt 0 (E i j) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have : E i j * (v i) ^ 2 + 2 * E i j * v i * v j + E i j * (v j) ^ 2 =
          E i j * (v i + v j) ^ 2 := by ring
      rw [this]
      exact mul_nonneg hpos (sq_nonneg _)
    · rw [abs_of_neg hneg]
      have : -E i j * (v i) ^ 2 + 2 * E i j * v i * v j + -E i j * (v j) ^ 2 =
          (-E i j) * (v i - v j) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Helper: `∑ k, (∑ i, L i k * v i)^2 = ∑ i, ∑ j, (∑ k, L i k * L j k) * v i * v j`. -/
lemma sum_sq_linear_eq_quadForm {n : ℕ} (L : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    ∑ k : Fin n, (∑ i : Fin n, L i k * v i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, L i k * L j k) * v i * v j := by
  have hsq : ∀ k : Fin n, (∑ i : Fin n, L i k * v i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, L i k * L j k * v i * v j := by
    intro k
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_mul, Finset.sum_mul]

/-- Pure-`ℤ` scaled Cholesky + Diagonally-Dominant PSD verifier:
If `scale > 0`, `H_int` is symmetric, and `E_int i j = scale * H_int i j - ∑ k, L_int i k * L_int j k`
is diagonally dominant in `ℤ`, then `∑ i, ∑ j, (H_int i j : ℝ) * v i * v j ≥ 0`! -/
theorem quadForm_nonneg_of_int_cholesky_dd {n : ℕ}
    (scale : ℤ) (hscale : 0 < scale)
    (H_int L_int : Fin n → Fin n → ℤ)
    (hSym : ∀ i j, H_int i j = H_int j i)
    (hDD : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, |scale * H_int i j - ∑ k : Fin n, L_int i k * L_int j k| ≤
        scale * H_int i i - ∑ k : Fin n, L_int i k * L_int i k)
    (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (H_int i j : ℝ) * v i * v j := by
  let E : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    ((scale * H_int i j - ∑ k : Fin n, L_int i k * L_int j k : ℤ) : ℝ)
  have hE_sym : ∀ i j, E i j = E j i := by
    intro i j
    simp only [E]
    congr 1
    rw [hSym i j]
    congr 1
    apply Finset.sum_congr rfl; intro k _; ring
  have hE_dd : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ E i i := by
    intro i
    have hr : ((∑ j ∈ Finset.univ.erase i,
        |scale * H_int i j - ∑ k : Fin n, L_int i k * L_int j k| : ℤ) : ℝ) ≤
        ((scale * H_int i i - ∑ k : Fin n, L_int i k * L_int i k : ℤ) : ℝ) := by
      exact_mod_cast hDD i
    simpa only [E, Int.cast_sum, Int.cast_abs] using hr
  have hsplit : (scale : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (H_int i j : ℝ) * v i * v j) =
      (∑ k : Fin n, (∑ i : Fin n, (L_int i k : ℝ) * v i) ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, E i j * v i * v j) := by
    rw [sum_sq_linear_eq_quadForm (fun i k => (L_int i k : ℝ)) v]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [E, Int.cast_sub, Int.cast_mul, Int.cast_sum]
    ring
  have hpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hrhs : 0 ≤ (scale : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (H_int i j : ℝ) * v i * v j) := by
    rw [hsplit]
    exact add_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)
      (quadForm_nonneg_of_diagDom E hE_sym hE_dd v)
  exact nonneg_of_mul_nonneg_right hrhs hpos

/-! ### Real 6×6 Embedding of 3×3 Hermitian PSD Matrices & Adjugate PSD -/

/-- The pure-real `6 × 6` symmetric matrix `M6` associated to a `3 × 3` Hermitian matrix `S`:
`M6 = [[S_re, -√3 S_im], [√3 S_im, 3 S_re]]`. -/
noncomputable def real6Mat (S : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b =>
    if ha : a.val < 3 then
      if hb : b.val < 3 then
        (S ⟨a.val, ha⟩ ⟨b.val, hb⟩).re
      else
        -(Real.sqrt 3) * (S ⟨a.val, ha⟩ ⟨b.val - 3, by omega⟩).im
    else
      if hb : b.val < 3 then
        (Real.sqrt 3) * (S ⟨a.val - 3, by omega⟩ ⟨b.val, hb⟩).im
      else
        3 * (S ⟨a.val - 3, by omega⟩ ⟨b.val - 3, by omega⟩).re

/-- If `S : Matrix (Fin 3) (Fin 3) ℂ` is Hermitian PSD, then `real6Mat S` decomposes as a sum
of 6 real rank-1 outer products `∑ m : Fin 6, U m a * U m b`. -/
lemma real6Mat_sum_six_outer {S : Matrix (Fin 3) (Fin 3) ℂ} (hS : S.PosSemidef) :
    ∃ U : Fin 6 → Fin 6 → ℝ, ∀ a b : Fin 6, real6Mat S a b = ∑ m : Fin 6, U m a * U m b := by
  obtain ⟨V, hV⟩ := posSemidef_exists_gram hS
  let U : Fin 6 → Fin 6 → ℝ := fun m a =>
    if hm : m.val < 3 then
      if ha : a.val < 3 then (V (⟨m.val, hm⟩ : Fin 3) (⟨a.val, ha⟩ : Fin 3)).re
      else -(Real.sqrt 3) * (V (⟨m.val, hm⟩ : Fin 3) (⟨a.val - 3, by omega⟩ : Fin 3)).im
    else
      if ha : a.val < 3 then (V (⟨m.val - 3, by omega⟩ : Fin 3) (⟨a.val, ha⟩ : Fin 3)).im
      else (Real.sqrt 3) * (V (⟨m.val - 3, by omega⟩ : Fin 3) (⟨a.val - 3, by omega⟩ : Fin 3)).re
  refine ⟨U, fun a b => ?_⟩
  have hsum6 : ∀ f : Fin 6 → ℝ, ∑ m : Fin 6, f m =
      (∑ k : Fin 3, f ⟨k.val, by omega⟩) + (∑ k : Fin 3, f ⟨k.val + 3, by omega⟩) := by
    intro f
    simp [Fin.sum_univ_six, Fin.sum_univ_three]
    ring
  rw [hsum6]
  have hSq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hentry : ∀ i j : Fin 3, S i j = ∑ k : Fin 3, starRingEnd ℂ (V k i) * V k j := by
    intro i j; rw [hV, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
  have hU_lo : ∀ (k : Fin 3) (x : Fin 6), U ⟨k.val, by omega⟩ x =
      if hx : x.val < 3 then (V k ⟨x.val, hx⟩).re
      else -(Real.sqrt 3) * (V k ⟨x.val - 3, by omega⟩).im := by
    intro k x
    simp only [U, Fin.is_lt, ↓reduceDIte, Fin.eta]
  have hU_hi : ∀ (k : Fin 3) (x : Fin 6), U ⟨k.val + 3, by omega⟩ x =
      if hx : x.val < 3 then (V k ⟨x.val, hx⟩).im
      else (Real.sqrt 3) * (V k ⟨x.val - 3, by omega⟩).re := by
    intro k x
    have hnot : ¬ (k.val + 3 < 3) := by omega
    have hsub : (⟨k.val + 3 - 3, by omega⟩ : Fin 3) = k := by ext; simp
    simp only [U, hnot, ↓reduceDIte, hsub]
  simp_rw [hU_lo, hU_hi]
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
  · simp only [real6Mat, ha, hb, ↓reduceDIte]
    rw [hentry ⟨a.val, ha⟩ ⟨b.val, hb⟩, Complex.re_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  · simp only [real6Mat, ha, hb, ↓reduceDIte]
    rw [hentry ⟨a.val, ha⟩ ⟨b.val - 3, by omega⟩, Complex.im_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  · simp only [real6Mat, ha, hb, ↓reduceDIte]
    rw [hentry ⟨a.val - 3, by omega⟩ ⟨b.val, hb⟩, Complex.im_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  · simp only [real6Mat, ha, hb, ↓reduceDIte]
    rw [hentry ⟨a.val - 3, by omega⟩ ⟨b.val - 3, by omega⟩, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    calc 3 * ((V k ⟨a.val - 3, by omega⟩).re * (V k ⟨b.val - 3, by omega⟩).re -
              -(V k ⟨a.val - 3, by omega⟩).im * (V k ⟨b.val - 3, by omega⟩).im)
        = (Real.sqrt 3 * Real.sqrt 3) *
            ((V k ⟨a.val - 3, by omega⟩).re * (V k ⟨b.val - 3, by omega⟩).re +
              (V k ⟨a.val - 3, by omega⟩).im * (V k ⟨b.val - 3, by omega⟩).im) := by
          rw [hSq3]; ring
      _ = -(Real.sqrt 3) * (V k ⟨a.val - 3, by omega⟩).im * (-(Real.sqrt 3) * (V k ⟨b.val - 3, by omega⟩).im) +
            Real.sqrt 3 * (V k ⟨a.val - 3, by omega⟩).re * (Real.sqrt 3 * (V k ⟨b.val - 3, by omega⟩).re) := by
          ring

/-- The adjugate of a `3 × 3` complex Hermitian PSD matrix is Hermitian PSD. -/
lemma adjugate_posSemidef_fin3 {S : Matrix (Fin 3) (Fin 3) ℂ} (hS : S.PosSemidef) :
    S.adjugate.PosSemidef := by
  obtain ⟨V, hV⟩ := posSemidef_exists_gram hS
  let cross : Fin 3 → Fin 3 → Fin 3 → ℂ := fun r c1 c2 =>
    match r with
    | 0 => starRingEnd ℂ (V 1 c1 * V 2 c2 - V 2 c1 * V 1 c2)
    | 1 => starRingEnd ℂ (V 2 c1 * V 0 c2 - V 0 c1 * V 2 c2)
    | 2 => starRingEnd ℂ (V 0 c1 * V 1 c2 - V 1 c1 * V 0 c2)
  let W : Matrix (Fin 3) (Fin 3) ℂ := fun r c =>
    match c with
    | 0 => cross r 1 2
    | 1 => cross r 2 0
    | 2 => cross r 0 1
  have hAdj : S.adjugate = Wᴴ * W := by
    ext i j
    rw [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.mul_apply, hV]
    simp only [Matrix.conjTranspose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.updateRow_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, W, cross]
      ring
  rw [hAdj]
  exact Matrix.posSemidef_conjTranspose_mul_self W

/-- Contracted Kronecker quadratic form nonnegativity for `real6Mat S`. -/
theorem kron_real6_nonneg_of_int_cholesky_dd {n p : ℕ}
    (scale : ℤ) (hscale : 0 < scale)
    (H_int L_int : Fin n → Fin n → ℤ)
    (hSym : ∀ a b, H_int a b = H_int b a)
    (hDD : ∀ a : Fin n,
      ∑ b ∈ Finset.univ.erase a, |scale * H_int a b - ∑ k : Fin n, L_int a k * L_int b k| ≤
        scale * H_int a a - ∑ k : Fin n, L_int a k * L_int a k)
    (pi : Fin n → Fin p) (qi : Fin n → Fin 6)
    (v : Fin p → ℝ) {S : Matrix (Fin 3) (Fin 3) ℂ} (hS : S.PosSemidef) :
    0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      (H_int a b : ℝ) * (v (pi a) * v (pi b) * real6Mat S (qi a) (qi b)) := by
  obtain ⟨U, hU⟩ := real6Mat_sum_six_outer hS
  have hrew : ∑ a : Fin n, ∑ b : Fin n,
        (H_int a b : ℝ) * (v (pi a) * v (pi b) * real6Mat S (qi a) (qi b)) =
      ∑ m : Fin 6, ∑ a : Fin n, ∑ b : Fin n,
        (H_int a b : ℝ) * (v (pi a) * U m (qi a)) * (v (pi b) * U m (qi b)) := by
    have hstep : ∀ a b : Fin n,
        (H_int a b : ℝ) * (v (pi a) * v (pi b) * real6Mat S (qi a) (qi b)) =
          ∑ m : Fin 6, (H_int a b : ℝ) * (v (pi a) * U m (qi a)) * (v (pi b) * U m (qi b)) := by
      intro a b
      rw [hU (qi a) (qi b), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    trans ∑ a : Fin n, ∑ m : Fin 6, ∑ b : Fin n,
        (H_int a b : ℝ) * (v (pi a) * U m (qi a)) * (v (pi b) * U m (qi b))
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hrew]
  exact Finset.sum_nonneg fun m _ =>
    quadForm_nonneg_of_int_cholesky_dd scale hscale H_int L_int hSym hDD
      (fun a => v (pi a) * U m (qi a))

/-! ### Fast Sequential-List Kernel Checker for Scaled Integer Cholesky + DD -/

def intDot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + intDot as bs
  | _, _ => 0

lemma intDot_eq_sum_fin {n : ℕ} (a b : List ℤ) (ha : a.length = n) (hb : b.length = n) :
    intDot a b = ∑ k : Fin n, a.getD k.val 0 * b.getD k.val 0 := by
  induction n generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp_all [intDot]
  | succ m ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        rw [Fin.sum_univ_succ]
        simp only [intDot, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
          ih xs ys ha hb]

def rowDDAcc (scale : ℤ) (i : ℕ) (lRow : List ℤ) :
    ℕ → List ℤ → List (List ℤ) → ℤ × ℤ
  | j, h_ij :: hs, l_j :: ls =>
      let e := scale * h_ij - intDot lRow l_j
      let rest := rowDDAcc scale i lRow (j + 1) hs ls
      if j = i then (e, rest.2)
      else (rest.1, |e| + rest.2)
  | _, _, _ => (0, 0)

lemma rowDDAcc_spec {n : ℕ} (scale : ℤ) (i : Fin n)
    (lRow : List ℤ) (hlRow : lRow.length = n)
    (hRow : List ℤ) (L : List (List ℤ))
    (j0 : ℕ) (hj : j0 + hRow.length = n) (hLlen : L.length = hRow.length)
    (hLrows : ∀ r ∈ L, r.length = n) :
    (∀ k : Fin hRow.length, j0 + k.val = i.val →
      (rowDDAcc scale i.val lRow j0 hRow L).1 =
        scale * hRow.getD k.val 0 - ∑ t : Fin n, lRow.getD t.val 0 * (L.getD k.val []).getD t.val 0) ∧
    (rowDDAcc scale i.val lRow j0 hRow L).2 =
      ∑ k : Fin hRow.length,
        if j0 + k.val = i.val then 0
        else |scale * hRow.getD k.val 0 - ∑ t : Fin n, lRow.getD t.val 0 * (L.getD k.val []).getD t.val 0| := by
  induction hRow generalizing L j0 with
  | nil =>
    cases L with
    | nil =>
      constructor
      · intro k; exact Fin.elim0 k
      · simp [rowDDAcc]
    | cons _ _ => simp at hLlen
  | cons x xs ih =>
    cases L with
    | nil => simp at hLlen
    | cons l0 ls =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLlen
      have hj' : j0 + 1 + xs.length = n := by simp only [List.length_cons] at hj; omega
      have hl0_len : l0.length = n := hLrows l0 (by simp)
      have hls_rows : ∀ r ∈ ls, r.length = n := fun r hr => hLrows r (by simp [hr])
      have hih := ih ls (j0 + 1) hj' hLlen hls_rows
      have hdot0 : intDot lRow l0 = ∑ t : Fin n, lRow.getD t.val 0 * l0.getD t.val 0 :=
        intDot_eq_sum_fin lRow l0 hlRow hl0_len
      constructor
      · intro k hk
        cases hkv : k.val with
        | zero =>
          rw [hkv, add_zero] at hk
          simp only [rowDDAcc, ite_eq_left hk, List.getD_cons_zero, hdot0]
        | succ m =>
          have hm : m < xs.length := by have := k.isLt; simp only [List.length_cons] at this; omega
          rw [hkv] at hk
          have hne : j0 ≠ i.val := by omega
          have hk2 : j0 + 1 + m = i.val := by omega
          simp only [rowDDAcc, ite_eq_right hne, List.getD_cons_succ]
          exact hih.1 ⟨m, hm⟩ hk2
      · have hcast :
            ∑ k : Fin (x :: xs).length,
              (if j0 + k.val = i.val then (0 : ℤ)
               else |scale * (x :: xs).getD k.val 0 - ∑ t : Fin n, lRow.getD t.val 0 * ((l0 :: ls).getD k.val []).getD t.val 0|) =
            ∑ k : Fin (xs.length + 1),
              (if j0 + k.val = i.val then (0 : ℤ)
               else |scale * (x :: xs).getD k.val 0 - ∑ t : Fin n, lRow.getD t.val 0 * ((l0 :: ls).getD k.val []).getD t.val 0|) :=
          Fintype.sum_equiv (Fin.castOrderIso List.length_cons).toEquiv _ _ (fun _ => rfl)
        rw [hcast, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
        by_cases hji : j0 = i.val
        · simp only [rowDDAcc, ite_eq_left hji, zero_add]
          rw [hih.2]
          apply Finset.sum_congr rfl; intro k'' _
          have : j0 + 1 + k''.val = j0 + (k''.val + 1) := by omega
          rw [this]
        · simp only [rowDDAcc, ite_eq_right hji, hdot0]
          congr 1
          rw [hih.2]
          apply Finset.sum_congr rfl; intro k'' _
          have : j0 + 1 + k''.val = j0 + (k''.val + 1) := by omega
          rw [this]

def checkAllRowsDD (scale : ℤ) (L : List (List ℤ)) :
    ℕ → List (List ℤ) → List (List ℤ) → Bool
  | i, hRow :: hs, lRow :: ls =>
      let p := rowDDAcc scale i lRow 0 hRow L
      decide (p.2 ≤ p.1) && checkAllRowsDD scale L (i + 1) hs ls
  | _, [], [] => true
  | _, _, _ => false

lemma checkAllRowsDD_sound {n : ℕ} (scale : ℤ) (Lfull : List (List ℤ))
    (hLfull_len : Lfull.length = n) (hLfull_rows : ∀ r ∈ Lfull, r.length = n)
    (i0 : ℕ) (Hs Ls : List (List ℤ))
    (hi : i0 + Hs.length = n) (hEqLen : Ls.length = Hs.length)
    (hHrows : ∀ r ∈ Hs, r.length = n) (hLrows : ∀ r ∈ Ls, r.length = n)
    (hcheck : checkAllRowsDD scale Lfull i0 Hs Ls = true) :
    ∀ k : Fin Hs.length,
      let i : Fin n := ⟨i0 + k.val, by omega⟩
      ∑ j ∈ Finset.univ.erase i,
        |scale * (Hs.getD k.val []).getD j.val 0 -
          ∑ t : Fin n, (Ls.getD k.val []).getD t.val 0 * (Lfull.getD j.val []).getD t.val 0| ≤
        scale * (Hs.getD k.val []).getD i.val 0 -
          ∑ t : Fin n, (Ls.getD k.val []).getD t.val 0 * (Lfull.getD i.val []).getD t.val 0 := by
  induction Hs generalizing i0 Ls with
  | nil => intro k; exact Fin.elim0 k
  | cons h0 hs ih =>
    cases Ls with
    | nil => simp at hEqLen
    | cons l0 ls =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hEqLen
      simp only [checkAllRowsDD, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      have hi0 : i0 < n := by simp only [List.length_cons] at hi; omega
      have hh0_len : h0.length = n := hHrows h0 (by simp)
      have hl0_len : l0.length = n := hLrows l0 (by simp)
      have hspec := rowDDAcc_spec scale ⟨i0, hi0⟩ l0 hl0_len h0 Lfull 0
        (by omega) (by omega) hLfull_rows
      rintro ⟨kv, hkv_lt⟩
      cases kv with
      | zero =>
        simp only [add_zero, List.getD_cons_zero]
        have hdiag := hspec.1 ⟨i0, by omega⟩ (by simp)
        have hoff := hspec.2
        have hsum_eq :
            ∑ j ∈ Finset.univ.erase (⟨i0, hi0⟩ : Fin n),
              |scale * h0.getD j.val 0 - ∑ t : Fin n, l0.getD t.val 0 * (Lfull.getD j.val []).getD t.val 0| =
            ∑ j : Fin h0.length,
              if 0 + j.val = i0 then 0
              else |scale * h0.getD j.val 0 - ∑ t : Fin n, l0.getD t.val 0 * (Lfull.getD j.val []).getD t.val 0| := by
          let eFin : Fin h0.length ≃ Fin n := (Fin.castOrderIso hh0_len).toEquiv
          symm
          rw [Fintype.sum_equiv eFin
            (fun j : Fin h0.length => if 0 + j.val = i0 then (0 : ℤ)
              else |scale * h0.getD j.val 0 - ∑ t : Fin n, l0.getD t.val 0 * (Lfull.getD j.val []).getD t.val 0|)
            (fun j : Fin n => if j = ⟨i0, hi0⟩ then (0 : ℤ)
              else |scale * h0.getD j.val 0 - ∑ t : Fin n, l0.getD t.val 0 * (Lfull.getD j.val []).getD t.val 0|)
            (fun j => by simp [eFin, Fin.ext_iff])]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i0, hi0⟩ : Fin n))]
          simp only [↓reduceIte, zero_add]
          apply Finset.sum_congr rfl
          intro j hj
          have hne : j ≠ ⟨i0, hi0⟩ := (Finset.mem_erase.mp hj).1
          simp [hne]
        have hle := hcheck.1
        rw [hdiag, hoff, ← hsum_eq] at hle
        exact hle
      | succ m =>
        have hm : m < hs.length := by simp only [List.length_cons] at hkv_lt; omega
        have hi' : i0 + 1 + hs.length = n := by simp only [List.length_cons] at hi; omega
        have htail := ih (i0 + 1) ls hi' hEqLen
          (fun r hr => hHrows r (by simp [hr]))
          (fun r hr => hLrows r (by simp [hr]))
          hcheck.2 ⟨m, hm⟩
        have hidx : i0 + (m + 1) = i0 + 1 + m := by omega
        have hidxF : (⟨i0 + (m + 1), by omega⟩ : Fin n) = ⟨i0 + 1 + m, by omega⟩ := Fin.ext hidx
        simpa only [List.getD_cons_succ, hidxF, hidx] using htail

/-- Top-level pure-`Bool` checker for symmetric integer Cholesky+DD matrix certificates. -/
def checkIntMatrixDD (n : ℕ) (scale : ℤ) (H L : List (List ℤ)) : Bool :=
  decide (0 < scale) &&
  decide (H.length = n) &&
  decide (L.length = n) &&
  H.all (fun r => decide (r.length = n)) &&
  L.all (fun r => decide (r.length = n)) &&
  decide (∀ i : Fin n, ∀ j : Fin n, (H.getD i.val []).getD j.val 0 = (H.getD j.val []).getD i.val 0) &&
  checkAllRowsDD scale L 0 H L

theorem quadForm_nonneg_of_checkIntMatrixDD {n : ℕ} (scale : ℤ) (H L : List (List ℤ))
    (hchk : checkIntMatrixDD n scale H L = true) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (((H.getD i.val []).getD j.val 0 : ℤ) : ℝ) * v i * v j := by
  simp only [checkIntMatrixDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hscale, hHlen⟩, hLlen⟩, hHrows⟩, hLrows⟩, hSym⟩, hDDrows⟩
  have hDD := checkAllRowsDD_sound scale L hLlen hLrows 0 H L (by omega) (by omega) hHrows hLrows hDDrows
  refine quadForm_nonneg_of_int_cholesky_dd scale hscale
    (fun i j => (H.getD i.val []).getD j.val 0)
    (fun i j => (L.getD i.val []).getD j.val 0)
    hSym (fun i => ?_) v
  have hi := hDD ⟨i.val, by omega⟩
  simpa only [zero_add, Fin.eta] using hi

theorem kron_real6_nonneg_of_checkIntMatrixDD {n p : ℕ} (scale : ℤ) (H L : List (List ℤ))
    (hchk : checkIntMatrixDD n scale H L = true)
    (pi : Fin n → Fin p) (qi : Fin n → Fin 6)
    (v : Fin p → ℝ) {S : Matrix (Fin 3) (Fin 3) ℂ} (hS : S.PosSemidef) :
    0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      (((H.getD a.val []).getD b.val 0 : ℤ) : ℝ) * (v (pi a) * v (pi b) * real6Mat S (qi a) (qi b)) := by
  simp only [checkIntMatrixDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hscale, hHlen⟩, hLlen⟩, hHrows⟩, hLrows⟩, hSym⟩, hDDrows⟩
  have hDD := checkAllRowsDD_sound scale L hLlen hLrows 0 H L (by omega) (by omega) hHrows hLrows hDDrows
  refine kron_real6_nonneg_of_int_cholesky_dd scale hscale
    (fun i j => (H.getD i.val []).getD j.val 0)
    (fun i j => (L.getD i.val []).getD j.val 0)
    hSym (fun i => ?_) pi qi v hS
  have hi := hDD ⟨i.val, by omega⟩
  simpa only [zero_add, Fin.eta] using hi

end LiebSubgroup
