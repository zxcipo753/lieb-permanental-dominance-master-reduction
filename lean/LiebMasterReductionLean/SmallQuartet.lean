module

public import LiebMasterReductionLean.Triangle

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

theorem z_nonneg (e : Edges) : 0 ≤ z₁ e ∧ 0 ≤ z₂ e ∧ 0 ≤ z₃ e :=
  ⟨add_nonneg (N_nonneg _) (N_nonneg _), add_nonneg (N_nonneg _) (N_nonneg _),
    add_nonneg (N_nonneg _) (N_nonneg _)⟩

theorem V_nonneg (e : Edges) : 0 ≤ V e := by unfold V; positivity

theorem V_sum (e : Edges) :
    z₁ e*z₂ e + z₂ e*z₃ e + z₃ e*z₁ e = (S e)^2/3 - V e/2 := by
  unfold V z₁ z₂ z₃ S
  ring

theorem V_le (e : Edges) : V e ≤ 2*(S e)^2/3 := by
  obtain ⟨ha,hb,hc⟩ := z_nonneg e
  linarith only [V_sum e,mul_nonneg ha hb,mul_nonneg hb hc,mul_nonneg hc ha]

theorem D_formula (e : Edges) : D e = (S e)^2/12 + V e/4 - Q e/4 := by
  unfold D V Q z₁ z₂ z₃ S
  ring

theorem z_product (e : Edges) :
    9*(z₁ e*z₂ e*z₃ e) ≤ S e*((S e)^2/3 - V e/2) := by
  obtain ⟨ha,hb,hc⟩ := z_nonneg e
  have hs : S e = z₁ e + z₂ e + z₃ e := by unfold S z₁ z₂ z₃; ring
  rw [← V_sum,hs]
  linarith only [mul_nonneg ha (sq_nonneg (z₂ e-z₃ e)),
    mul_nonneg hb (sq_nonneg (z₁ e-z₃ e)),mul_nonneg hc (sq_nonneg (z₁ e-z₂ e))]

theorem small_face {e : Edges} {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hs : S e = 2*u^2) {w : ℂ} (hw : w^2+w+1=0) :
    2*(w*T e).re ≤ 4/3*u^3 - V e/4 := by
  have h := z_product e
  have hl := V_le e
  rw [hs] at h hl
  have hp : 0 ≤ 4/3*u^3 - V e/4 := by
    linarith only [hl,mul_le_mul_of_nonneg_left hv (pow_nonneg hu 3),pow_nonneg hu 3]
  have he : (2*(w*T e).re)^2 ≤ (4/3*u^3 - V e/4)^2 := by
    linarith only [triangle_bound e hw,h,sq_nonneg (V e),
      mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg u) (V_nonneg e))]
  exact le_of_sq_le_sq he hp

theorem price_small {e : Edges} {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hs : S e = 2*u^2) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (lineSum χ (corr e)).re ≤ 1 + 5/3*u^3 - Q e/4 := by
  have hl := small_face hu hv hs (root_eq hn)
  rw [line_corr e hn,Complex.ofReal_re,D_formula,hs]
  linarith only [hl,mul_le_mul_of_nonneg_left hv (pow_nonneg hu 3)]

end Quartet
end Lieb
