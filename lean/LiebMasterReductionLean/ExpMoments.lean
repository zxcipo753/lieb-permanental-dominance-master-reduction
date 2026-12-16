module

public import LiebMasterReductionLean.Tail

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

theorem split_mean {f g h : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi b))
    (h₁ : EqOn f g (Ioc 0 b)) (h₂ : EqOn f h (Ioi b)) :
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) =
      (∫ t in Ioi 0, g t) - (∫ t in Ioi b, g t) + ∫ t in Ioi b, h t := by
  have hl := hg.mono_set (show Ioc 0 b ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hf := hl.congr_fun h₁.symm measurableSet_Ioc
  have hk := hh.congr_fun h₂.symm measurableSet_Ioi
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hb]
    exact hf.union hk
  rw [intervalIntegral.integral_Ioi_sub_Ioi hg hb,intervalIntegral.integral_of_le hb]
  conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hb, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hf hk]
  rw [setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioi h₂]

theorem weighted_exp_limit : Tendsto (fun t => t * exp (-t)) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

theorem weighted_exp {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun t => t * exp (-t)) (Ioi b) ∧
    (∫ t in Ioi b, t * exp (-t)) = (1+b)*exp (-b) := by
  let f := fun t => - (t*exp (-t)) - exp (-t)
  have hd (t : ℝ) (_ : t ∈ Ici b) : HasDerivAt f (t * exp (-t)) t := by
    have ht := hasDerivAt_id' t
    convert (ht.mul ht.neg.exp).neg.sub ht.neg.exp using 1
    norm_num
  have hp (t : ℝ) (h : t ∈ Ioi b) : 0 ≤ t * exp (-t) :=
    mul_nonneg (hb.trans (le_of_lt h)) (exp_pos _).le
  have hl : Tendsto f atTop (𝓝 0) := by
    simpa [f] using weighted_exp_limit.neg.sub tendsto_exp_neg_atTop_nhds_zero
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  unfold f
  ring

theorem log_exp_limit : Tendsto (fun t => log t * exp (-t)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds weighted_exp_limit ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_nonneg (log_nonneg ht) (exp_pos _).le
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos ht).trans (by linarith)) (exp_pos _).le

theorem log_tail {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    IntegrableOn (fun t => (log t - log b + c)*exp (-t)) (Ioi b) ∧
      (∫ t in Ioi b, (log t - log b + c)*exp (-t)) = c * exp (-b) + tail b := by
  let f := fun t => -((log t - log b + c)*exp (-t)) - tail t
  have hd (t : ℝ) (h : t ∈ Ici b) : HasDerivAt f ((log t-log b+c)*exp (-t)) t := by
    have ht := hb.trans_le h
    have h₁ := ((hasDerivAt_log ht.ne').sub_const (log b)).add_const c
    convert (h₁.mul (hasDerivAt_id' t).neg.exp).neg.sub (tail_deriv ht) using 1
    norm_num [kernel]
    ring
  have hp (t : ℝ) (h : t ∈ Ioi b) : 0 ≤ (log t - log b + c)*exp (-t) :=
    mul_nonneg (add_nonneg (sub_nonneg.mpr (log_le_log hb (le_of_lt h))) hc) (exp_pos _).le
  have hl : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto tail atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
    have he := tendsto_exp_neg_atTop_nhds_zero
    unfold f
    simp only [add_mul,sub_mul]
    simpa using ((log_exp_limit.sub (he.const_mul (log b))).add (he.const_mul c)).neg.sub h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  unfold f
  ring

end Tilt
end Lieb
