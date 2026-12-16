module

public import LiebMasterReductionLean.Rotate

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology
open Metric MeromorphicOn

theorem strict_circle {f : ℂ → ℝ} (hf : Continuous f) (c : ℂ) {r M : ℝ}
    (h : ∀ θ, f (circleMap c r θ) ≤ M) (h₀ : f (circleMap c r 0) < M) :
    circleAverage f c r < M := by
  conv_rhs => rw [← circleAverage_const M c r]
  simp only [circleAverage_def,smul_eq_mul]
  have hp : 0 < 2 * π := by positivity
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hp
    (hf.comp (continuous_circleMap _ _)).continuousOn continuousOn_const
    (fun θ _ => h θ) ⟨0,⟨le_rfl,hp.le⟩,h₀⟩

theorem LogMean.increasing {f : ℂ → ℝ} (hf : LogMean f) :
    MonotoneOn (circleAverage f 0) (Ici 0) := by
  intro a ha b hb hab
  by_contra! he
  let M := circleAverage f 0
  have hc : Continuous M := hf.cont.circleAverage
  obtain ⟨s,hs,hmax⟩ := (isCompact_Icc (a := 0) (b := b)).exists_isMaxOn
    ⟨a,ha,hab⟩ hc.continuousOn
  have hsm : M b < M s := he.trans_le (hmax (show a ∈ Icc 0 b from ⟨ha,hab⟩))
  have hsb := lt_of_le_of_ne hs.2 (fun e => hsm.ne (congrArg M e.symm))
  have hr : 0 < b-s := sub_pos.mpr hsb
  have hn : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_of_nonneg hs.1]
  have hl := hf.radial (s:ℂ) hr
  rw [hn] at hl
  refine (not_lt_of_ge hl) (strict_circle (hc.comp continuous_norm) _ ?_ ?_)
  · intro θ
    apply hmax
    refine ⟨norm_nonneg _,?_⟩
    have ht := norm_circleMap_sub_le (s:ℂ) (b-s) θ 0
    rw [sub_zero,dist_zero_right,hn,abs_of_pos hr,sub_add_cancel] at ht
    exact ht
  · have hz : circleMap (s:ℂ) (b-s) 0 = (b:ℂ) := by simp [circleMap]
    rw [hz,Function.comp_apply, Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ b from hb)]
    exact hsm

def circular (f : ℂ → ℝ) (t : ℝ) := circleAverage f 0 (Real.sqrt t)

theorem LogMean.circular_mono {f : ℂ → ℝ} (hf : LogMean f) :
    MonotoneOn (circular f) (Ioi 0) :=
  fun _ _ _ _ h => hf.increasing (sqrt_nonneg _) (sqrt_nonneg _) (sqrt_le_sqrt h)

theorem LogMean.radial_comparison {f : ℂ → ℝ} (hf : LogMean f) {x : ℝ} (hx : 0 ≤ x)
    (h₁ : IntegrableOn (fun t => circular f t * (U x t * exp (-t))) (Ioi 0))
    (h₂ : IntegrableOn (fun t => circular f t * (t * exp (-t))) (Ioi 0)) :
    (∫ t in Ioi 0, circular f t * (U x t * exp (-t))) ≤
      ∫ t in Ioi 0, circular f t * (t * exp (-t)) :=
  replace_radial hx hf.circular_mono h₁ h₂

end Tilt
end Lieb
