module

public import LiebMasterReductionLean.LogSupport

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

theorem U_fixed {x : ℝ} (hx : 0 ≤ x) : ∃ s : ℝ, 0 < s ∧ U x s = s := by
  rcases hx.eq_or_lt with e|hp
  · subst x
    exact ⟨1,one_pos,U_zero 1⟩
  have ht : U x (1/x) ≤ 1/x := by
    have he := Real.add_one_le_exp (-(1/(1+x)))
    rw [exp_neg,← one_div (exp _)] at he
    rw [U,mul_one_div,div_self hp.ne',ite_eq_left (le_refl 1)]
    field_simp at he ⊢
    linarith only [he]
  have h0 := U_pos hx 0
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (by positivity : 0 ≤ 1/x)
    ((U_cont hx).sub continuous_id).continuousOn (show (0:ℝ) ∈ Icc (U x (1/x)-1/x) (U x 0-0)
      from ⟨sub_nonpos.mpr ht, by linarith⟩)
  have h : U x s = s := sub_eq_zero.mp he
  exact ⟨s,(U_pos hx s).trans_eq h,h⟩

theorem U_cross {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : MonotoneOn f (Ioi 0)) :
    ∃ a : ℝ, ∀ t : ℝ, 0 < t → 0 ≤ (f t - a) * (t - U x t) := by
  obtain ⟨s,hs,he⟩ := U_fixed hx
  refine ⟨f s,fun t ht => ?_⟩
  rcases le_total s t with h|h
  · have hr := U_ratio hx hs h
    rw [he,div_self hs.ne',div_le_one ht] at hr
    exact mul_nonneg (sub_nonneg.mpr (hf hs ht h)) (sub_nonneg.mpr hr)
  have hr := U_ratio hx ht h
  rw [he,div_self hs.ne',one_le_div ht] at hr
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf ht hs h)) (sub_nonpos.mpr hr)

/-- Exponential radial comparison for any increasing circular mean. -/
theorem replace_radial {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : MonotoneOn f (Ioi 0))
    (h₁ : IntegrableOn (fun t => f t * (U x t * exp (-t))) (Ioi 0))
    (h₂ : IntegrableOn (fun t => f t * (t * exp (-t))) (Ioi 0)) :
    (∫ t in Ioi 0, f t * (U x t * exp (-t))) ≤ ∫ t in Ioi 0, f t * (t * exp (-t)) := by
  obtain ⟨a,ha⟩ := U_cross hx hf
  obtain ⟨hu,he⟩ := U_mean hx
  obtain ⟨ht,hv⟩ := weighted_exp le_rfl
  have h := setIntegral_mono_on (h₁.sub (hu.const_mul a)) (h₂.sub (ht.const_mul a))
    measurableSet_Ioi (fun t hp => by
      simp only [Pi.sub_apply]
      linarith only [mul_nonneg (ha t hp) (exp_pos (-t)).le])
  simp only [Pi.sub_apply,integral_sub h₁ (hu.const_mul a),integral_sub h₂ (ht.const_mul a),
    integral_const_mul,he,hv,neg_zero,exp_zero,add_zero,mul_one] at h
  exact (sub_le_sub_iff_right a).mp h

end Tilt
end Lieb
