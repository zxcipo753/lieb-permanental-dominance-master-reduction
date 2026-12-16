module

public import LiebMasterReductionLean.MixedMoment

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {K : Type} [Fintype K] (v : K → I → ℂ)

variable [DecidableEq I] {a : I → ℝ}

theorem tangent {x y r : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    2*r*y - (y*x + y^2) ≤ r^2 * (log (x+y) - log x) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hx (show 0 < x+y by positivity))
  rw [Real.log_div hx.ne' (by positivity)] at hh
  have he : y/(x+y) ≤ log (x+y) - log x := by
    have h : x/(x+y) + y/(x+y) = 1 := by rw [← add_div,div_self (by positivity)]
    linarith only [h,hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hy (sq_nonneg (r-(x+y)))]

def shifted (a : I → ℝ) (z : I → ℂ) := Q a (dilate a z) + Y v z
def after (a : I → ℝ) := expected (fun z => log (shifted v a z))

theorem shift_mean (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i < 1) :
    Mean (fun z => log (shifted v a z)) (after v a) := by
  have he := (Q_tilted ha).add (Y_mean v)
  have hc : Continuous (shifted v a) :=
    ((Q_cont a).comp (dilate a).continuous_of_finiteDimensional).add (Y_cont v)
  exact he.logarithm hc (sub_pos.mpr ht) (fun z => le_add_of_le_of_nonneg
    (Q_lower ha (dilate a z)) (Y_nn v z))

theorem improvement {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.1)
    (ha : ∀ i, 0 ≤ a i) (he : energy a ≤ s^2) (hu : ∑ i, a i < 1) :
    size v / (1.12 + 2*size v) ≤ after v a - baseLog a := by
  let r := 1.12 + 2*size v
  have hv := size_nn v
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨m,hm,h₁⟩ := mixed_bound v hs ha he
  obtain ⟨n,hn,h₂⟩ := Y_second v
  have hh := (((Y_mean v).mul (2*r)).sub (hm.add hn)).le
    (((shift_mean v ha hu).sub (base_mean ha hu)).mul (r^2)) fun z =>
    tangent ((sub_pos.mpr hu).trans_le (Q_lower ha _)) (Y_nn v z) (r:=r)
  have h₃ : 1+2*s^2+s ≤ 1.12 := by nlinarith
  have hm' : m+n ≤ r*size v := by
    unfold r
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hv]
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  change r^2 * (size v / r) ≤ _
  rw [sq,mul_assoc,mul_div_cancel₀ _ hr.ne']
  linarith only [hm',hh]

end Affine
end Lieb
