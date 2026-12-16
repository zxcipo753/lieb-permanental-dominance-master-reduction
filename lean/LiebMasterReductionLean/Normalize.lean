module

public import LiebMasterReductionLean.Edges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I : Type} [Fintype I] [DecidableEq I]

def Rescaling (A B : Matrix I I ℂ) (w : I → ℝ) : Prop :=
  ∀ i j, A i j = (w i : ℂ) * B i j * (w j : ℂ)

theorem normalize_all {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    ∃ (B : Matrix I I ℂ) (w : I → ℝ), B.PosSemidef ∧ (∀ i, B i i = 1) ∧
      (∀ i, 0 ≤ w i) ∧ Rescaling A B w := by
  let w (i : I) := Real.sqrt (A i i).re
  let D : Matrix I I ℂ := diagonal fun i => ((w i)⁻¹ : ℂ)
  let E : Matrix I I ℂ := diagonal fun i => if w i = 0 then (1 : ℂ) else 0
  have he : E.PosSemidef := posSemidef_diagonal_iff.mpr fun i => by
    split <;> simp
  have hd : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D]
    · simp [D,diagonal_apply_ne _ h,diagonal_apply_ne _ (Ne.symm h)]
  have hBij (i j : I) : (Dᴴ * A * D + E) i j =
      (w i : ℂ)⁻¹ * A i j * (w j : ℂ)⁻¹ + E i j := by
    rw [hd, Matrix.add_apply]
    unfold D
    rw [mul_diagonal, diagonal_mul]
  have hw (i : I) : (w i : ℂ)^2 = A i i := by
    rw [← Complex.ofReal_pow, show w i ^ 2 = _ from
      Real.sq_sqrt (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1,
      real_cast hA.diag_nonneg]
  have hz {i : I} (h : w i = 0) (j : I) : A i j = 0 := by
    have h0 := psd_edge hA i j
    have hii := hw i
    rw [h, Complex.ofReal_zero, zero_pow (by decide)] at hii
    rw [← hii, Complex.zero_re, zero_mul] at h0
    exact norm_eq_zero.mp (le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) le_rfl (by simpa using h0)) (norm_nonneg _))
  refine ⟨_,w,(hA.conjTranspose_mul_mul_same D).add he,?_,fun i => Real.sqrt_nonneg _,?_⟩
  · intro i
    rw [hBij, ← hw i, show E i i = _ from diagonal_apply_eq _ _]
    by_cases h : w i = 0
    · simp [h]
    · have hc : (w i : ℂ) ≠ 0 := by exact_mod_cast h
      rw [ite_eq_right h,add_zero]
      field_simp
  intro i j
  rw [hBij]
  by_cases hi : w i = 0
  · simp [hi,hz hi j]
  by_cases hj : w j = 0
  · rw [← hA.isHermitian.apply i j, hz hj i]
    simp [hj]
  have hij : E i j = 0 := by
    by_cases h : i = j
    · subst j
      simp [E,hi]
    · exact diagonal_apply_ne _ h
  have h₁ : (w i : ℂ) ≠ 0 := by exact_mod_cast hi
  have h₂ : (w j : ℂ) ≠ 0 := by exact_mod_cast hj
  rw [hij, add_zero]
  field_simp

omit [DecidableEq I] in
theorem scaled_term {R : Type} [CommSemiring R] {A B : Matrix I I R}
    (l r : I → R) (h : ∀ i j, A i j = l i * B i j * r j) (g : Perm I) :
    ∏ i, A i (g i) = ((∏ i, l i) * ∏ i, r i) * ∏ i, B i (g i) := by
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp g r]
  ring

theorem scaled_perm {R : Type} [CommSemiring R] {A B : Matrix I I R}
    (l r : I → R) (h : ∀ i j, A i j = l i * B i j * r j) :
    A.permanent = ((∏ i, l i) * ∏ i, r i) * B.permanent := by
  rw [perm_rows, perm_rows, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => scaled_term l r h g

theorem normalized_permanent {A B : Matrix I I ℂ} {w : I → ℝ} (h : Rescaling A B w) :
    A.permanent = (((∏ i, w i)^2 : ℝ) : ℂ) * B.permanent := by
  rw [Complex.ofReal_pow, Complex.ofReal_prod, sq]
  exact scaled_perm _ _ h

theorem normalized_line {H : Subgroup (Perm I)} (χ : H →* ℂ)
    {A B : Matrix I I ℂ} (l r : I → ℝ) (h : ∀ i j, A i j = (l i : ℂ) * B i j * r j) :
    lineSum χ A = (((∏ i, l i) * ∏ i, r i : ℝ) : ℂ) * lineSum χ B := by
  rw [lineSum, lineSum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_prod]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [term, scaled_term _ _ h, mul_left_comm]
  rfl

end Lieb
