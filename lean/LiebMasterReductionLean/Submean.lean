module

public import LiebMasterReductionLean.Crossing
public import Mathlib.Analysis.Complex.JensenFormula

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology
open Metric MeromorphicOn

/-- Logarithmic submean with an integrable lower support. A discrete
exceptional set allows zeros of analytic factors on the contour. -/
structure LogMean (f : ℂ → ℝ) : Prop where
  cont : Continuous f
  nn : ∀ z, 0 ≤ f z
  lower : ∀ c : ℂ, ∀ r : ℝ, 0 < r → 0 < f c →
    ∃ g : ℂ → ℝ, CircleIntegrable g c r ∧ 0 ≤ circleAverage g c r ∧
      ∀ᶠ z in codiscreteWithin (sphere c |r|), 0 < f z ∧ g z ≤ log (f z) - log (f c)

theorem LogMean.mul {f g : ℂ → ℝ} (hf : LogMean f) (hg : LogMean g) :
    LogMean (fun z => f z * g z) := by
  refine ⟨hf.cont.mul hg.cont,fun z => mul_nonneg (hf.nn z) (hg.nn z),?_⟩
  intro c r hr hp
  have ha := pos_of_mul_pos_left hp (hg.nn c)
  have hb := pos_of_mul_pos_right hp (hf.nn c)
  obtain ⟨u,hu,h₁,h₂⟩ := hf.lower c r hr ha
  obtain ⟨v,hv,h₃,h₄⟩ := hg.lower c r hr hb
  refine ⟨u+v,hu.add hv, ?_, ?_⟩
  · rw [circleAverage_add hu hv]
    exact add_nonneg h₁ h₃
  filter_upwards [h₂,h₄] with z hz hy
  refine ⟨mul_pos hz.1 hy.1, ?_⟩
  rw [Pi.add_apply,log_mul hz.1.ne' hy.1.ne',log_mul ha.ne' hb.ne']
  linarith only [hz.2,hy.2]

theorem LogMean.prod {I : Type} (s : Finset I) (f : I → ℂ → ℝ)
    (h : ∀ i ∈ s, LogMean (f i)) : LogMean (fun z => ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨continuous_const,fun _ => zero_le_one,fun c r _ _ =>
      ⟨fun _ => 0,circleIntegrable_const _ _ _,by rw [circleAverage_const],?_⟩⟩
    simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem circle_le_of_eventually {f g : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : CircleIntegrable f c r) (hg : CircleIntegrable g c r)
    (h : ∀ᶠ z in codiscreteWithin (sphere c |r|), f z ≤ g z) :
    circleAverage f c r ≤ circleAverage g c r := by
  have he : f =ᶠ[codiscreteWithin (sphere c |r|)] (fun z => min (f z) (g z)) := by
    filter_upwards [h] with z hz using (min_eq_left hz).symm
  rw [circleAverage_congr_codiscreteWithin he hr.ne']
  exact circleAverage_mono (CircleIntegrable.congr_codiscreteWithin he hf) hg
    (fun _ _ => min_le_right _ _)

theorem LogMean.submean {f : ℂ → ℝ} (hf : LogMean f) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    f c ≤ circleAverage f c r := by
  rcases (hf.nn c).eq_or_lt with he|hp
  · rw [← he]
    exact circleAverage_nonneg_of_nonneg fun z _ => hf.nn z
  obtain ⟨g,hg,hm,hs⟩ := hf.lower c r hr hp
  have h₁ := circleIntegrable_const (f c) c r
  have h₂ : CircleIntegrable (f c • g) c r := hg.const_smul
  have he := circle_le_of_eventually hr (h₁.add h₂) hf.cont.continuousOn.circleIntegrable'
    (by
      filter_upwards [hs] with z hz
      have hl := log_le_sub_one_of_pos (div_pos hz.1 hp)
      rw [log_div hz.1.ne' hp.ne'] at hl
      have hh := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp (hz.2.trans hl))
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [hh])
  rw [circleAverage_add h₁ h₂,circleAverage_const,circleAverage_smul,smul_eq_mul] at he
  exact (le_add_of_nonneg_right (mul_nonneg hp.le hm)).trans he

end Tilt
end Lieb
