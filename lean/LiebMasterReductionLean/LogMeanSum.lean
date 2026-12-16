module

public import LiebMasterReductionLean.AnalyticMean

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Tilt
open Real MeasureTheory
open Metric Filter

theorem log_mix {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    x/(x+y) * (log u - log x) + y/(x+y) * (log v - log y) ≤
      log (u+v) - log (x+y) := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a * ((log b - log a) - (log (u+v) - log (x+y))) ≤ b*(x+y)/(u+v) - a := by
    have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < (b/a)/((u+v)/(x+y)) by positivity)) ha.le
    rw [log_div (by positivity) (by positivity),log_div hb.ne' ha.ne',
      log_div (by positivity) (by positivity)] at he
    refine he.trans_eq ?_
    field_simp
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ (by positivity)]
  have hh : u*(x+y)/(u+v) + v*(x+y)/(u+v) = x+y := by
    rw [← add_div,← add_mul,mul_div_cancel_left₀ _ (by positivity)]
  linarith only [h x u hx hu,h y v hy hv,hh]

namespace LogMean
variable {f g : ℂ → ℝ}

theorem constant {c : ℝ} (h : 0 ≤ c) : LogMean (fun _ => c) := by
  refine ⟨continuous_const,fun _ => h,fun z r _ hc =>
    ⟨fun _ => 0,circleIntegrable_const _ _ _,by rw [circleAverage_const],?_⟩⟩
  simp [hc]

theorem add (hf : LogMean f) (hg : LogMean g) : LogMean (fun z => f z + g z) := by
  refine ⟨hf.cont.add hg.cont,fun z => add_nonneg (hf.nn z) (hg.nn z),?_⟩
  intro c r hr hp
  rcases (hf.nn c).eq_or_lt with h|h
  · rw [← h,zero_add] at hp
    obtain ⟨b,hb,hh,he⟩ := hg.lower c r hr hp
    refine ⟨b,hb,hh,?_⟩
    filter_upwards [he] with z hz
    rw [← h,zero_add]
    exact ⟨add_pos_of_nonneg_of_pos (hf.nn z) hz.1,
      hz.2.trans (sub_le_sub (log_le_log hz.1 (le_add_of_nonneg_left (hf.nn z))) le_rfl)⟩
  obtain ⟨a,ha,ha',ea⟩ := hf.lower c r hr h
  rcases (hg.nn c).eq_or_lt with k|k
  · refine ⟨a,ha,ha',?_⟩
    filter_upwards [ea] with z hz
    rw [← k,add_zero]
    exact ⟨add_pos_of_pos_of_nonneg hz.1 (hg.nn z),
      hz.2.trans (sub_le_sub (log_le_log hz.1 (le_add_of_nonneg_right (hg.nn z))) le_rfl)⟩
  obtain ⟨b,hb,hb',eb⟩ := hg.lower c r hr k
  let p := f c/(f c+g c)
  let q := g c/(f c+g c)
  have hn : 0 ≤ p := div_nonneg h.le hp.le
  have hm : 0 ≤ q := div_nonneg k.le hp.le
  have h₁ : CircleIntegrable (p • a) c r := ha.const_smul
  have h₂ : CircleIntegrable (q • b) c r := hb.const_smul
  refine ⟨p • a + q • b,h₁.add h₂,?_,?_⟩
  · rw [circleAverage_add h₁ h₂,circleAverage_smul,circleAverage_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg hn ha') (mul_nonneg hm hb')
  filter_upwards [ea,eb] with z hz hw
  exact ⟨add_pos hz.1 hw.1, (add_le_add (mul_le_mul_of_nonneg_left hz.2 hn)
    (mul_le_mul_of_nonneg_left hw.2 hm)).trans (log_mix h k hz.1 hw.1)⟩

end LogMean

end Tilt
end Lieb
