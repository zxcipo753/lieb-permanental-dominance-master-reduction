module

public import LiebMasterReductionLean.TripleKernel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Three
open Real Reduction

theorem kernel_pos {x y z : ℝ} {u : ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : x ≤ 1) (h₂ : y ≤ 1) (h₃ : z ≤ 1) (he : ‖u‖^2 = x*y*z)
    (hd : x+y+z-2*u.re ≤ 1) : (kernel x y z u).PosSemidef := by
  have hu : -u.re ≤ ‖u‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm u)
  have hk : (-u.re)^2 ≤ x*y*z := by
    rw [← he,neg_sq,Complex.sq_norm,Complex.normSq_apply]
    linarith only [sq_nonneg u.im]
  apply psd_two (hermitian _ _ _ _)
  · have ha : 2*‖u‖ ≤ x+y := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (add_nonneg hx hy)
      linarith only [he,mul_le_mul_of_nonneg_left h₃ (mul_nonneg hx hy),sq_nonneg (x-y)]
    have hb : 2*‖u‖ ≤ x+z := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (add_nonneg hx hz)
      linarith only [he,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hx hz),sq_nonneg (x-z)]
    have ht : (kernel x y z u).trace = ((2*x+y+z+4*u.re : ℝ) : ℂ) := by
      have hm : 2*(u.re:ℂ) = u + star u := by
        rw [Complex.star_def,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
      simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two,kernel]
      rw [Complex.star_def] at hm
      linear_combination -2*hm
    rw [ht]
    exact cast_mono (show 0 ≤ 2*x+y+z+4*u.re by linarith only [ha,hb,hu])
  rw [kernel_det,he]
  have ht := triangle hx hy hz h₁ h₂ h₃ hk (by linarith only [hd])
  have hh : 0 ≤ x*y+y*z+z*x+2*(x+y+z)*u.re+4*u.re^2-x*y*z := by linarith only [ht]
  exact cast_mono hh

end Three
end Lieb
