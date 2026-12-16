module

public import LiebMasterReductionLean.LowRoot

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}

def probed (H X : Weight d) (z : Fin d → ℂ) (t : ℝ) :=
  (H z * gaussian z) * diff (X z) t

theorem root_integrable (h : Cone d H) (hX : Cone d X) :
    Mean (fun z => H z * √(X z)) (expected (fun z => H z * √(X z))) := by
  refine ⟨(h.mean.add (h.mul hX).mean).integrable.mono' ?_ (Eventually.of_forall fun z => ?_),rfl⟩
  · apply Continuous.aestronglyMeasurable
    exact (h.continuous.mul hX.continuous.sqrt).mul gaussian_cont
  have hp := h.nn z
  have hx := hX.nn z
  have hg := gaussian_pos z
  rw [norm_of_nonneg (by positivity : 0 ≤ H z * √(X z)*gaussian z)]
  simp only [Pi.mul_apply,← mul_one_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by nlinarith [sq_sqrt hx,sq_nonneg (√(X z)-1)]) hp) hg.le

theorem probed_int (h : Cone d H) (hX : Cone d X) :
    Integrable (Function.uncurry (probed H X))
      (volume.prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff ?_).mpr ⟨?_,?_⟩
  · apply Measurable.aestronglyMeasurable
    have hh := h.continuous.measurable
    have hx := hX.continuous.measurable
    have hg := (gaussian_cont (I:=Fin d)).measurable
    unfold Function.uncurry probed diff
    exact ((hh.comp measurable_fst).mul (hg.comp measurable_fst)).mul
      ((measurable_const.sub (((hx.comp measurable_fst).mul
        (measurable_snd.pow_const (2:ℕ))).neg.exp)).div (measurable_snd.pow_const (2:ℕ)))
  · exact Eventually.of_forall fun z => (diff_int (hX.nn z)).const_mul (H z * gaussian z)
  refine ((root_integrable h hX).integrable.const_mul (√π)).congr (Eventually.of_forall fun z => ?_)
  have hn (t) : 0 ≤ probed H X z t :=
    mul_nonneg (mul_nonneg (h.nn _) (gaussian_pos _).le) (diff_nn (hX.nn z) _)
  simp only [Function.uncurry,norm_of_nonneg (hn _)]
  simp only [probed,integral_const_mul,root_diff (hX.nn z)]
  ring

theorem probed_value (hX : Cone d X) (H : Weight d) :
    (∫ z, ∫ t in Ioi 0, probed H X z t) =
      √π * expected (fun z => H z * √(X z)) := by
  rw [expected,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [probed,integral_const_mul,root_diff (hX.nn z)]
  ring

end Low
end Lieb
