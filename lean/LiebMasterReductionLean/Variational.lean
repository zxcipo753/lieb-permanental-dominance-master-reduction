module

public import LiebMasterReductionLean.TiltCost

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

/-- The change-of-measure estimate (tilt) of Section 2 in the
eigenbasis of S, in exponential form. -/
theorem variational {a : I → ℝ} (ha : ∀ k, 0 ≤ a k) {f : (I → ℂ) → ℝ}
    (hc : Continuous f) (hp : ∀ z, 0 < f z)
    (hi : Integrable (fun z => f z * gaussian z))
    (hl : Integrable (fun z => log (f (dilate a z)) * gaussian z)) :
    exp ((∫ z, log (f (dilate a z)) * gaussian z) - ∑ k, (a k - log (1+a k))) ≤
      ∫ z, f z * gaussian z := by
  let h := fun z => log (f (dilate a z)) + logRatio a z
  have he (z) : exp (h z) * gaussian z =
      (∏ i, (1+a i)) * (f (dilate a z) * gaussian (dilate a z)) := by
    unfold h
    rw [exp_add,exp_log (hp _),mul_assoc,density_ratio ha]
    ring
  have hh := mean_logRatio a
  have h₁ : Integrable (fun z => h z * gaussian z) := by
    unfold h
    simp_rw [add_mul]
    exact hl.add hh.1
  have h₂ := dilate_integral (f := fun z => f z * gaussian z) ha (hc.mul gaussian_cont) hi
  have h₃ : Integrable (fun z => exp (h z) * gaussian z) := by
    simp_rw [he]
    exact h₂.1
  have hj := exponential_jensen h₁ h₃
  simp_rw [he] at hj
  unfold h at hj
  simp_rw [add_mul] at hj
  rw [integral_add hl hh.1,hh.2,h₂.2] at hj
  exact hj

def inc (v : I → ℂ) (a : I → ℝ) := ∑ k, ‖v k‖^2 * a k

theorem inc_nonneg (v : I → ℂ) {a : I → ℝ} (ha : ∀ k, 0 ≤ a k) :
    0 ≤ inc v a := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (ha k)

theorem proj_dilate (v z : I → ℂ) (a : I → ℝ) :
    proj v (dilate a z) = proj (dilate a v) z := by
  unfold proj dotProduct
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dilate,stretch,LinearMap.coe_mk,AddHom.coe_mk,Pi.star_apply,
    star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

theorem square_dilate {v : I → ℂ} (hv : square v = 1) {a : I → ℝ} (ha : ∀ k, 0 ≤ a k) :
    square (dilate a v) = 1 + inc v a := by
  unfold square
  have h (k : I) : ‖dilate a v k‖^2 = ‖v k‖^2 + ‖v k‖^2 * a k := by
    change ‖↑(√(1+a k)) * v k‖^2 = _
    rw [scaled_norm (ha k)]
    ring
  simp_rw [h,Finset.sum_add_distrib]
  exact congrArg (· + inc v a) hv

theorem tilt_direction {v : I → ℂ} (hv : square v = 1) {a : I → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ∃ u : I → ℂ, square u = 1 ∧
      ∀ z, ‖proj v (dilate a z)‖^2 = (1+inc v a) * ‖proj u z‖^2 := by
  let d := 1+inc v a
  have hd : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one (inc_nonneg v ha)
  let c : ℂ := ↑(√d)
  have he : ‖c‖^2 = d := by
    rw [show c = ↑(√d) from rfl, Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hd.le]
  let u := c⁻¹ • (dilate a v)
  have hu : square u = 1 := by
    simp only [u,square, Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum,norm_inv,
      inv_pow,he]
    change d⁻¹ * square (dilate a v) = 1
    rw [square_dilate hv ha]
    exact inv_mul_cancel₀ hd.ne'
  refine ⟨u,hu,fun z => ?_⟩
  rw [proj_dilate]
  have ht : proj u z = star (c⁻¹) * proj (dilate a v) z := by
    simp only [u,proj,star_smul,smul_dotProduct, smul_eq_mul]
  rw [ht,norm_mul,mul_pow,norm_star,norm_inv,inv_pow,he]
  exact (mul_inv_cancel_left₀ hd.ne' _).symm

end Tilt
end Lieb
