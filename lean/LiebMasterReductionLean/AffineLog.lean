module

public import LiebMasterReductionLean.DensityChange

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {a : I → ℝ}

def expected (f : (I → ℂ) → ℝ) := ∫ z, f z * gaussian z

theorem Mean.logarithm {f : (I → ℂ) → ℝ} {m c : ℝ}
    (hf : Mean f m) (ht : Continuous f) (hc : 0 < c) (hl : ∀ z, c ≤ f z) :
    Mean (fun z => log (f z)) (expected (fun z => log (f z))) := by
  refine ⟨?_,rfl⟩
  have hh := (hf.add (Mean.const |log c|)).integrable
  have hp (z) := hc.trans_le (hl z)
  refine hh.mono' (((ht.log (fun z => (hp z).ne')).mul gaussian_cont).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (gaussian_pos z)]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (gaussian_pos z).le
  constructor
  · linarith only [Real.log_le_log hc (hl z),neg_le_abs (log c),hp z]
  linarith only [Real.log_le_sub_one_of_pos (hp z),abs_nonneg (log c)]

theorem log_estimate {p q c : ℝ} (hp : 0 < p) (hc : 0 < c) (hq : c ≤ q) :
    log p - log q ≤ 1 - q/p + c⁻¹*((p-q)^2 / p) := by
  have hq' := hc.trans_le hq
  rw [← Real.log_div hp.ne' hq'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq')).trans ?_
  have hh : p/q - 1 = 1 - q/p + q⁻¹*((p-q)^2 / p) := by field_simp; ring
  rw [hh]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hc hq) (by positivity))

def baseLog (a : I → ℝ) := expected (fun z => log (Q a (dilate a z)))

theorem base_mean (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i < 1) :
    Mean (fun z => log (Q a (dilate a z))) (baseLog a) :=
  (Q_tilted ha).logarithm ((Q_cont a).comp (dilate a).continuous_of_finiteDimensional)
    (sub_pos.mpr ht) fun z => Q_lower ha (dilate a z)

end Affine
end Lieb
