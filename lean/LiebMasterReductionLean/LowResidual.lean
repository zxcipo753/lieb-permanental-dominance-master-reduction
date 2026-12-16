module

public import LiebMasterReductionLean.LowBeamCone

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}

def site (M : Square d) := affine (1-M.trace.re) M
def removed (M : Square d) (v : Fin d → ℂ) :=
  affine (3/4 - (shadow M v).trace.re) (shadow M v)

theorem site_cone (h : Capped M) : Cone d (site M) :=
  affine_cone (sub_nonneg.mpr h.trace) h.psd

theorem removed_cone (h : Capped M) (ha : 0 < quad M v) :
    Cone d (removed M v) := by
  refine affine_cone (sub_nonneg.mpr ?_) (shadow_psd h.psd ha)
  rw [shadow_trace]
  linarith only [h.lower v ha]

theorem removed_compare (h : Capped M) (ha : 0 < quad M v) (hh : Cone d H) :
    Compare H (removed M v) := by
  refine affine_compare hh (sub_nonneg.mpr ?_) (shadow_psd h.psd ha)
    (shadow_bound h.psd h.bound v) (sub_add_cancel _ _)
  rw [shadow_trace]
  linarith only [h.lower v ha]

theorem removed_value (ha : 0 < quad M v) (z) :
    quad M v * site M z - ‖proj z (M *ᵥ v)‖^2 =
      quad M v * (removed M v z + (1/4 - loss M v)) := by
  have he : ‖proj z (M *ᵥ v)‖ = ‖proj (M *ᵥ v) z‖ := by
    rw [proj,Matrix.star_dotProduct z (M *ᵥ v),norm_star]; rfl
  rw [he,site,removed,affine,affine,shadow_eval,shadow_trace]
  field_simp
  ring

def payment (a t c w x y : ℝ) :=
  a * (2*t*(c*√x+y)-t^2*(c^2+y)*w)

theorem payment_valid {j : Jet} {x y t c : ℝ} (hw : 0 ≤ j.val)
    (ha : 0 < j.cost) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : j.cost*j.val - ‖j.slope‖^2 = j.cost*(x+y)) :
    j.Valid (payment j.cost t c j.val x y) := by
  have hh : ‖j.slope‖^2 ≤ j.val * (j.cost-payment j.cost t c j.val x y) := by
    have hn := mul_nonneg ha.le (add_nonneg
      (sq_nonneg (√x-t*c*j.val)) (mul_nonneg hy (sq_nonneg (1-t*j.val))))
    rw [payment]
    linear_combination hn + j.cost * sq_sqrt hx - he
  refine ⟨hw,?_,hh⟩
  rcases hw.eq_or_lt with h|h
  · rw [← h,payment]
    have hp : x+y ≤ 0 := nonpos_of_mul_nonpos_right
      (by nlinarith only [he,h,sq_nonneg ‖j.slope‖,congrArg (j.cost*·) h]) ha
    have h₁ : x = 0 := by linarith
    have h₂ : y = 0 := by linarith
    simpa [h₁,h₂] using ha.le
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hh) h)

end Low
end Lieb
