module

public import LiebMasterReductionLean.FiveLog
public import LiebMasterReductionLean.FiveArray

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five

theorem trace_square {n : ℕ} {A : Square n} (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ i, (hA.eigenvalues i)^2 := by
  let D : Square n := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let U := hA.eigenvectorUnitary
  have h : A * A = Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U (D * D) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) hA.spectral_theorem hA.spectral_theorem
  rw [h, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  unfold D
  rw [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((hA.eigenvalues i : ℂ) * (hA.eigenvalues i : ℂ)).re = _
  rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]

theorem trace_norms {n : ℕ} {A : Square n} (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hA.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem trace_energy {A : Square 5} (hA : A.IsHermitian) (hu : ∀ i, A i i = 1) :
    (A * A).trace.re = 5 + 2 * offEnergy A := by
  have hs (i j : Fin 5) : ‖A j i‖ = ‖A i j‖ := by rw [← hA.apply i j, norm_star]
  rw [trace_norms hA]
  simp only [Fin.sum_univ_five, hu, norm_one, hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 1 2, hs 1 3, hs 1 4, hs 2 3, hs 2 4, hs 3 4]
  unfold offEnergy energy
  ring

theorem eigen_sum {A : Square 5} (hA : A.IsHermitian) (hu : ∀ i, A i i = 1) :
    ∑ i, hA.eigenvalues i = 5 := by
  have h := congrArg Complex.re hA.trace_eq_sum_eigenvalues
  simp [Matrix.trace, hu, Complex.re_sum] at h
  exact h.symm

theorem eigen_product {A : Square 5} (hA : A.IsHermitian) :
    ∏ i, hA.eigenvalues i = A.det.re := by
  rw [hA.det_eq_prod_eigenvalues]
  change _ = (∏ i, (hA.eigenvalues i : ℂ)).re
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- Only a threshold is needed for the diagonal, not the sharp shape
functions. Large determinant forces small second spectral moment. -/
theorem unit_threshold {A : Square 5} (hA : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (hp : 11/5 ≤ A.permanent.re) : A.det.re ≤ 29/40 := by
  by_contra! hd
  let h := hA.isHermitian
  rw [← eigen_product h] at hd
  have hn : 0 < ∏ i, h.eigenvalues i := by linarith only [hd]
  have hx (i) : 0 < h.eigenvalues i :=
    lt_of_le_of_ne (hA.eigenvalues_nonneg i)
      (Finset.prod_ne_zero_iff.mp hn.ne' i (Finset.mem_univ i)).symm
  have ht := eigen_sum h hu
  have hs := log_eigen _ hx ht hd
  have he : ∑ i, (h.eigenvalues i-1)^2 = 2 * offEnergy A := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ht, ← trace_square h, trace_energy h hu]
    norm_num
    ring
  have hc : offEnergy A ≤ 27/50 := by linarith only [he,hs]
  exact (small_perm h hu hc).not_ge hp

end Five
end Lieb
