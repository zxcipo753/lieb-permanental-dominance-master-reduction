module

public import LiebMasterReductionLean.CofactorGap

/-!
# A bound for the sum of principal cofactors
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction.Minors

variable {n : ℕ}

theorem avoid (i : Fin (n+1)) (x : Fin n → Fin (n+1)) (hx : Function.Injective x)
    (hi : ∀ k, x k ≠ i) : ∃ u : Perm (Fin n), x = i.succAbove ∘ u := by
  let f (k : Fin n) := (finSuccAboveEquiv i).symm ⟨x k,hi k⟩
  have he (k : Fin n) : i.succAbove (f k) = x k :=
    congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨x k,hi k⟩)
  have hu : Function.Injective f := fun a b h => hx (by rw [← he a,← he b,h])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hu),funext fun k => (he k).symm⟩

theorem reindex (A : Square n) (u v : Perm (Fin n)) :
    ‖(A.submatrix u v).det‖ = ‖A.det‖ := by
  have h (w : Perm (Fin n)) : ‖((Perm.sign w : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign w) with he|he <;> simp [he]
  rw [show A.submatrix u v = (A.submatrix u id).submatrix id v from rfl,det_permute',
    det_permute,norm_mul,norm_mul,h,h,one_mul,one_mul]

def D (A : Square (n+1)) (i : Fin (n+1)) := (A.submatrix i.succAbove i.succAbove).det

variable {A : Square (n+2)} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)

include hp hu in
theorem pair (i j : Fin (n+2)) (hij : i ≠ j) (hd : (D A i).re ≤ (D A j).re) :
    ‖A i j‖^2 + 1 ≤ A.permanent.re ∧
    ‖(A.submatrix i.succAbove j.succAbove).det‖ ≤ ‖A i j‖ + (1 - (D A i).re) := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
  let f := i.succAbove ∘ k.succAbove
  have hfi (r : Fin n) : f r ≠ i := Fin.succAbove_ne _ _
  have hfj (r : Fin n) : f r ≠ j := fun e => Fin.succAbove_ne k r
    (Fin.succAbove_right_injective (e.trans hk.symm))
  have hf : Function.Injective f := Fin.succAbove_right_injective.comp Fin.succAbove_right_injective
  have h₁ : Function.Injective (addSlot f j) :=
    Fin.cons_injective_of_injective (fun ⟨r,hr⟩ => hfj r hr) hf
  have h₂ : Function.Injective (addSlot f i) :=
    Fin.cons_injective_of_injective (fun ⟨r,hr⟩ => hfi r hr) hf
  obtain ⟨u,eu⟩ := avoid i _ h₁ (by intro r; cases r using Fin.cases <;> simp [hij.symm,hfi])
  obtain ⟨v,ev⟩ := avoid j _ h₂ (by intro r; cases r using Fin.cases <;> simp [hij,hfj])
  constructor
  · let p : Fin 2 → Fin (n+2) := ![i,j]
    let x := Sum.elim p f
    have hi : Function.Injective x := by
      rintro (a|a) (b|b) h
      · fin_cases a <;> fin_cases b
        · rfl
        · exact (hij h).elim
        · exact (hij h.symm).elim
        · rfl
      · fin_cases a
        · exact (hfi b h.symm).elim
        · exact (hfj b h.symm).elim
      · fin_cases b
        · exact (hfi a h).elim
        · exact (hfj a h).elim
      · exact congrArg Sum.inr (hf h)
    let e := Equiv.ofBijective x ((Fintype.bijective_iff_injective_and_card x).mpr
      ⟨hi,by simp [add_comm]⟩)
    have ht := cut_sum (hp.submatrix e)
    rw [perm_reindex] at ht
    change (A.submatrix p p).permanent * (A.submatrix f f).permanent ≤ _ at ht
    have hf' : 1 ≤ (A.submatrix f f).permanent := by
      simpa [hu] using (diagonal_sandwich (hp.submatrix f)).2
    have hh := Complex.re_le_re ((le_mul_of_one_le_right
      (permanent_nonneg (hp.submatrix p)) hf').trans ht)
    rw [perm_two] at hh
    change (A i i * A j j + A i j * A j i).re ≤ _ at hh
    rw [hu,hu,one_mul,← hp.isHermitian.apply j i,← norm_sq_complex,Complex.add_re,
      Complex.one_re,Complex.ofReal_re,add_comm] at hh
    exact hh
  · have he (z : Fin (n+2)) (σ : Perm (Fin (n+1))) :
        (A.submatrix (z.succAbove ∘ σ) (z.succAbove ∘ σ)).det = D A z :=
      det_submatrix_equiv_self σ (A.submatrix z.succAbove z.succAbove)
    have hb := border_bound hp hu f j i (by rw [eu,ev,he,he]; exact hd)
    rw [eu,ev,he,← hp.isHermitian.apply j i,norm_star] at hb
    exact (reindex (A.submatrix i.succAbove j.succAbove) u v).symm.trans_le hb

include hp hu in
theorem sum_D :
    (∑ i, D A i) - A.det ≤ (↑(n+1 : ℕ) : ℂ) * A.permanent := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => (D A i).re)
    Finset.univ_nonempty
  let S := Finset.univ.erase j
  let F (i : Fin (n+2)) := (-1:ℂ) ^ (i.val+j.val) * A i j *
    (A.submatrix i.succAbove j.succAbove).det
  have hdet : A.det = D A j + ∑ i ∈ S, F i := by
    rw [det_succ_column A j]
    change ∑ i, F i = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    simp only [F,hu,D,← two_mul,pow_mul,neg_sq,one_pow,one_mul]
  have hc : S.card = n+1 := by simp [S,Finset.card_erase_of_mem]
  have hh (i) (hi : i ∈ S) : (D A i).re - (F i).re ≤ A.permanent.re := by
    obtain ⟨h₁,h₂⟩ := pair hp hu i j (Finset.mem_erase.mp hi).1 (hj i (Finset.mem_univ _))
    have ht : 0 ≤ 1 - (D A i).re := sub_nonneg.mpr (by
      simpa [D,hu] using Complex.re_le_re (diagonal_sandwich (hp.submatrix i.succAbove)).1)
    have h₃ : -(F i).re ≤ ‖A i j‖^2 + (1 - (D A i).re) := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      simp only [F,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      refine (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans ?_
      rw [mul_add,sq]
      exact add_le_add le_rfl (mul_le_of_le_one_left ht (Path.unit_edge hp hu _ _))
    linarith
  have him (i) : (D A i).im = 0 := (Complex.nonneg_iff.mp (hp.submatrix i.succAbove).det_nonneg).2.symm
  apply Complex.le_def.mpr
  constructor
  · rw [hdet,← Finset.add_sum_erase _ (D A) (Finset.mem_univ j),add_sub_add_left_eq_sub,
      Complex.sub_re,Complex.re_sum,Complex.re_sum,← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum hh).trans_eq ?_
    rw [Finset.sum_const,hc,nsmul_eq_mul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero]
  · simp [Complex.im_sum,him,← (Complex.nonneg_iff.mp hp.det_nonneg).2,
      ← (Complex.nonneg_iff.mp (permanent_nonneg hp)).2]

end Lieb.Reduction.Minors
