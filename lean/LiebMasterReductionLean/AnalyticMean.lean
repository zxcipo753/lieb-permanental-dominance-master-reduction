module

public import LiebMasterReductionLean.Submean

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology
open Metric MeromorphicOn

theorem log_circle {p : ℂ → ℂ} (hp : AnalyticOnNhd ℂ p univ) {c : ℂ} (hc : p c ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    log ‖p c‖ ≤ circleAverage (fun z => log ‖p z‖) c r := by
  have hd := hp.mono (subset_univ (closedBall c |r|))
  rw [hd.circleAverage_log_norm hc]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  have hn : 0 ≤ divisor p (closedBall c |r|) z := hd.divisor_nonneg z
  by_cases hz : z ∈ closedBall c |r|
  · apply mul_nonneg (by exact_mod_cast hn)
    by_cases he : c = z
    · simp [he]
    apply log_nonneg
    rw [← div_eq_mul_inv,one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr he))]
    rw [mem_closedBall,dist_comm,dist_eq_norm,abs_of_pos hr] at hz
    exact hz
  simp [hz]

theorem analytic_support {p : ℂ → ℂ} (hp : AnalyticOnNhd ℂ p univ)
    {c : ℂ} (hc : p c ≠ 0) {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ∃ g : ℂ → ℝ, CircleIntegrable g c r ∧ 0 ≤ circleAverage g c r ∧
      ∀ᶠ z in codiscreteWithin (sphere c |r|), 0 < ‖p z‖^2 ∧
        g z = a * (log (‖p z‖^2) - log (‖p c‖^2)) := by
  let v := fun z => log ‖p z‖
  have hv : CircleIntegrable v c r :=
    (hp.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have hu := circleIntegrable_const (log ‖p c‖) c r
  refine ⟨(2*a) • (v - fun _ => log ‖p c‖), (hv.sub hu).const_smul,?_,?_⟩
  · rw [circleAverage_smul,smul_eq_mul,circleAverage_sub hv hu,circleAverage_const]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (log_circle hp hc hr))
  have he : p ⁻¹' {0}ᶜ ∈ codiscreteWithin (sphere c |r|) :=
    codiscreteWithin_mono (subset_univ _) (hp.preimage_zero_mem_codiscrete hc)
  filter_upwards [he] with z hz
  have h : p z ≠ 0 := hz
  refine ⟨pow_pos (norm_pos_iff.mpr h) 2,?_⟩
  norm_num [Pi.smul_apply,Pi.sub_apply,v,log_pow]
  ring

theorem raw_mean {p : ℂ → ℂ} (hp : AnalyticOnNhd ℂ p univ) :
    LogMean (fun z => ‖p z‖^2) := by
  have h : Continuous p := continuous_iff_continuousAt.mpr fun z =>
    (hp z (mem_univ _)).continuousAt
  refine ⟨h.norm.pow 2,fun _ => sq_nonneg _,fun c r hr hc => ?_⟩
  have hn : p c ≠ 0 := by intro e; simp [e] at hc
  obtain ⟨g,hg,hl,he⟩ := analytic_support hp hn hr zero_le_one
  refine ⟨g,hg,hl,?_⟩
  filter_upwards [he] with z hz
  exact ⟨hz.1,by rw [hz.2,one_mul]⟩

theorem U_mean_circle {p : ℂ → ℂ} (hp : AnalyticOnNhd ℂ p univ)
    {x : ℝ} (hx : 0 ≤ x) : LogMean (fun z => U x (‖p z‖^2)) := by
  refine ⟨(U_cont hx).comp (raw_mean hp).cont,fun _ => (U_pos hx _).le,fun c r hr _ => ?_⟩
  obtain ⟨a,ha,he⟩ := U_support hx (sq_nonneg ‖p c‖)
  by_cases hn : p c = 0
  · refine ⟨fun _ => 0, circleIntegrable_const _ _ _,by rw [circleAverage_const],?_⟩
    filter_upwards with z
    refine ⟨U_pos hx _,sub_nonneg.mpr ?_⟩
    rw [hn,norm_zero,zero_pow (by decide : 2 ≠ 0),log_U_low hx (by simp)]
    rcases le_or_gt (x * ‖p z‖^2) 1 with h|h
    · rw [log_U_low hx h,mul_zero,zero_div]
      gcongr
      positivity
    rw [U,ite_eq_right h.not_ge,log_div
      (mul_pos (zero_lt_one.trans h) (exp_pos _)).ne' (by positivity),mul_zero,zero_div]
    rw [sub_le_sub_iff_right]
    apply log_nonneg
    exact one_le_mul_of_one_le_of_one_le h.le (one_le_exp_iff.mpr (by positivity))
  obtain ⟨g,hg,hl,hv⟩ := analytic_support hp hn hr ha.1
  refine ⟨g,hg,hl,?_⟩
  filter_upwards [hv] with z hz
  exact ⟨U_pos hx _,hz.2.trans_le (by linarith only [he _ hz.1])⟩

end Tilt
end Lieb
