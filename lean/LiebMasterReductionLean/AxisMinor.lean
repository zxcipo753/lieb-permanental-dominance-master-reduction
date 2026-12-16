module

public import LiebMasterReductionLean.AxisTrace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Axis
open Real Pairs
variable {d b : ℕ}

theorem off_le_trace {T : Square 2} (ht : T.PosSemidef) :
    2 * ‖T 0 1‖ ≤ T.trace.re := by
  have h₀ := (Complex.nonneg_iff.mp (ht.diag_nonneg (i:=0))).1
  have h₁ := (Complex.nonneg_iff.mp (ht.diag_nonneg (i:=1))).1
  rw [Matrix.trace,Fin.sum_univ_two,diag_apply,diag_apply,Complex.add_re]
  apply le_of_sq_le_sq _ (add_nonneg h₀ h₁)
  linarith only [sq_nonneg ((T 0 0).re-(T 1 1).re),psd_edge ht 0 1]

theorem small_axis {B T : Square 2} {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i, B i i = 1) (ht : ((r:ℂ) • B - T).PosSemidef) :
    T.trace.re/2 - (1 - ‖B 0 1‖) * r ≤ ‖T 0 1‖ := by
  have h := off_le_trace ht
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,Complex.sub_re] at h
  have he : B.trace = 2 := by simp [Matrix.trace,hu]
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  have hh := norm_sub_norm_le ((r : ℂ) * B 0 1) (T 0 1)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hh
  norm_num at h
  linarith only [h,hh]

theorem two_energy {T : Square 2} (ht : T.PosSemidef) :
    2 * (T.trace.re/2)^2 + 2 * ‖T 0 1‖^2 ≤ energy T := by
  simp only [energy,Matrix.trace,diag_apply,Fin.sum_univ_two,Complex.add_re,
    ← ht.isHermitian.apply 1 0,norm_star]
  have h (i) : ‖T i i‖ = (T i i).re := by
    simpa using congrArg Complex.re (norm_cast (ht.diag_nonneg (i:=i)))
  rw [h,h]
  linarith only [sq_nonneg ((T 0 0).re-(T 1 1).re)]

theorem pair_axes (U V : Columns d) (hu : ∀ i, (Uᴴ * U) i i = 1)
    (hv : ∀ i, (Vᴴ * V) i i = 1) :
    2 * weight (Uᴴ * V)^2 + 2*(max
      (weight (Uᴴ * V) - (1-‖(Uᴴ * U) 0 1‖)*√(2*(Vᴴ * V).permanent.re)) 0)^2 ≤
      (firstPrice (Uᴴ * U) (Uᴴ * V) (Vᴴ * V)).re := by
  have hh := small_axis (sqrt_nonneg _) hu (cross_cap U V hv)
  have hw : weight (Uᴴ * V) ≤ ((Uᴴ * V) * (Uᴴ * V)ᴴ).trace.re/2 := by
    rw [trace_norm]
    exact (le_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact weight_energy _)
  refine le_trans ?_ ((two_energy (posSemidef_self_mul_conjTranspose _)).trans
    (first_lower U V hu hv))
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weight_nonneg _) hw _) (by norm_num))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((sub_le_sub hw le_rfl).trans hh) (norm_nonneg _)) _) (by norm_num))

end Axis
end Lieb
