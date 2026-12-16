module

public import LiebMasterReductionLean.TwoResolvents

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Laplace
open Real Set Tilt MeasureTheory PairCov PairCov.Trial _root_.Lieb.Affine
variable {p y t V a b c : ℝ}

theorem contract (hp : 0 < p) (hy : 0 ≤ y) (hv : 0 ≤ V) (he : y ≤ V*p)
    (hc : 0 ≤ c) (hb : c ≤ b) (ht : 0 < t) :
    0 ≤ exp (-t)/t*((p+t*c*y)⁻¹-(p+t*b*y)⁻¹) ∧
    exp (-t)/t*((p+t*c*y)⁻¹-(p+t*b*y)⁻¹) ≤
      (b-c)*V * (exp (-t)/(p*(1+(b+c)*V*t))) := by
  have hb' := hc.trans hb
  have h : (p+t*c*y)⁻¹-(p+t*b*y)⁻¹ =
      t*((b-c)*y/((p+t*c*y)*(p+t*b*y))) := by field_simp; ring
  rw [h,← mul_assoc,div_mul_cancel₀ _ ht.ne']
  have hd := sub_nonneg.mpr hb
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc ((b-c)*V),mul_comm ((b-c)*V) (exp (-t)),
    mul_div_assoc (exp (-t)) ((b-c)*V)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_div_assoc (b-c),mul_div_assoc (b-c)]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he hp.le,
    show 0 ≤ V*t^2*b*c*y^2 by positivity]

variable {n : ℕ} (u v : Fin n → ℂ)

theorem sq_nn (u : Fin n → ℂ) : 0 ≤ square u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem denom_estimate (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : c ≤ b) (ht : 0 < t) :
    0 ≤ exp (-t)/t*((denom u v a c t)⁻¹-(denom u v a b t)⁻¹) ∧
    exp (-t)/t*((denom u v a c t)⁻¹-(denom u v a b t)⁻¹) ≤
      (b-c)*square v * joint (a*square u) ((b+c)*square v) t := by
  have hu := sq_nn u
  have hv := sq_nn v
  have hD := det_bounds u v
  let p := 1+a*square u*t
  let y := square v + t*a*detGram u v
  have he : y ≤ square v*p := by
    unfold y p
    linarith only [mul_le_mul_of_nonneg_left hD.2 (mul_nonneg ht.le ha)]
  have hg (r : ℝ) : denom u v a r t = p+t*r*y := by unfold denom p y; ring
  rw [hg,hg,joint]
  have h₀ : 0 ≤ detGram u v := hD.1
  exact contract (by unfold p; positivity) (by unfold y; positivity) hv he hc hb ht

/-- A covariance-free upper bound on the loss when only the second
coefficient decreases. The same determinant occurs in the two transforms. -/
theorem loss (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : c ≤ b) :
    expected (fun z => log (1+energy u v a b z) - log (1+energy u v a c z)) ≤
      (b-c)*square v * K (a*square u) ((b+c)*square v) := by
  have hb' := hc.trans hb
  have h₁ (z) : 0 ≤ energy u v a c z := by unfold energy; positivity
  have h₂ (z) : energy u v a c z ≤ energy u v a b z := by unfold energy; gcongr
  have hu := sq_nn u
  have hv := sq_nn v
  rw [swap h₁ h₂ (energy_mean u v a b) (energy_cont _ _ _ _) (energy_cont _ _ _ _)
    (fun _ ht => transform u v ha hc ht) (fun _ ht => transform u v ha hb' ht),
    K,← integral_const_mul]
  refine integral_mono_of_nonneg ?_
    ((joint_int (by positivity) (by positivity)).const_mul _) ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (denom_estimate u v ha hc hb ht).1
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  exact (denom_estimate u v ha hc hb ht).2

end Laplace
end Lieb
