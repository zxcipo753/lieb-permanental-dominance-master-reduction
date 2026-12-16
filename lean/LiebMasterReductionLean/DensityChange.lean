module

public import LiebMasterReductionLean.DensitySquare

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {a : I → ℝ}

theorem positive (a : I → ℝ) (z : I → ℂ) : 0 < density a z := exp_pos _

theorem Mean.push {f : (I → ℂ) → ℝ} {m : ℝ} (hf : Mean f m) (hc : Continuous f)
    (ha : ∀ i, 0 ≤ a i) : Mean (fun z => f (dilate a z) / density a z) m := by
  have h := dilate_integral (f:=fun z => f z * gaussian z) ha (hc.mul gaussian_cont) hf.integrable
  have he (z) : f (dilate a z) / density a z * gaussian z =
      (∏ i, (1+a i)) * (f (dilate a z) * gaussian (dilate a z)) := by
    rw [density,exp_neg,div_inv_eq_mul,mul_assoc,density_ratio ha]
    ring
  constructor
  · simp_rw [he]
    exact h.1
  simp_rw [he]
  exact h.2.trans hf.value

theorem density_log (a : I → ℝ) :
    Mean (fun z => log (density a z)) (∑ i, (a i - log (1+a i))) := by
  have h : Mean (logRatio a) (-∑ i, (a i-log (1+a i))) :=
    ⟨(mean_logRatio a).1,(mean_logRatio a).2⟩
  exact (h.mul (-1)).change (fun z => by rw [density,log_exp,neg_one_mul]) (by ring)

def residual (a : I → ℝ) (z : I → ℂ) :=
  (density a z - Q a (dilate a z))^2 / density a z

theorem residual_mean [DecidableEq I] (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i < 1) :
    Mean (residual a) (mass a - 1 - energy a) := by
  have h₂ := (Q_second a).push ((Q_cont a).pow 2) ha
  have h := ((density_mean ha hu).sub ((Q_tilted ha).mul 2)).add h₂
  refine h.change ?_ (by ring)
  intro z
  rw [residual]
  have h₁ := positive a z
  field_simp
  ring

end Affine
end Lieb
