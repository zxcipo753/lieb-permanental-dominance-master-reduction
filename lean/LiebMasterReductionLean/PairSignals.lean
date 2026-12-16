module

public import LiebMasterReductionLean.PairCosts

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real
variable {x r s : ℝ}

theorem high_gain (hl : 0.59 ≤ x) (hu : x ≤ 1) (hs : 1 ≤ s) :
    0.36 + 2*(log (2+s)-log 3) ≤ gain x s := by
  have hx : 0 < x := by linarith
  have hp : 0 < s := by linarith
  have h₁ : (2+s)*((x+1.2*(1+1))/4) ≤ 3*((x+1.2*(1+s))/4) := by
    linarith only [mul_nonneg (show 0 ≤ 1.2-x by linarith) (sub_nonneg.mpr hs)]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at h₂
  have h₃ := Real.log_le_log (by norm_num : (0:ℝ)<3) (show (3:ℝ) ≤ 2+s by linarith)
  have h₄ := second hl hu
  unfold gain at h₄ ⊢
  have hb : 0 ≤ 1-beta x := by linarith only [(beta_range hx hu).2]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ hb,
    mul_le_mul_of_nonneg_right (show 0.5 ≤ 1-beta x by linarith only [(beta_range hx hu).2])
      (sub_nonneg.mpr h₃)]

theorem dense_cost (hl : 0.59 ≤ x) (hu : x ≤ 1)
    (hr : 0 ≤ r) (hs : r ≤ s) (ht : r ≤ s^2) (hd : 0.8 ≤ s) :
    price r ≤ gain x s := by
  rcases le_total s 1 with he|he
  · exact (price_mono hr ht).trans ((low_price hd he).trans (low_gain hl hu hd he))
  unfold price
  linarith only [Route.high_cost hr hs he (le_refl 2),high_gain hl hu he]

theorem third_gain (hl : 0.59 ≤ x) (hu : x ≤ 1) (hs : 1.2 ≤ s) (ht : s ≤ 2) :
    0.55 + 0.6*(s-1.2) ≤ gain x s := by
  have hx : 0 < x := by linarith
  have hp : 0 < s := by linarith
  have h₁ := Reveal.log_tangent (by positivity : 0 < (x+1.2*(1+1.2))/4)
    (by positivity : 0 < (x+1.2*(1+s))/4)
  have h₂ : (x+1.2*(1+1.2))/4 / ((x+1.2*(1+s))/4) ≤ 1 - 0.26*(s-1.2) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 4.6-(x+1.2*(1+s)) by linarith)]
  have h₃ := third hl hu
  unfold gain at h₃ ⊢
  have hb : 0.592 ≤ 1-beta x := by linarith only [(beta_range hx hu).2]
  have hn : 0 ≤ 1-beta x := by linarith
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ hn,
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hs),hs]

theorem face_cost {a b : ℝ} (hl : 0.59 ≤ x) (hu : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≤ 1) (hd : b ≤ 1) (hs : 1.2 ≤ √a+√b) :
    price (a+b) + 0.18 ≤ gain x (√a+√b) := by
  have ha' := sqrt_le_one.mpr hc
  have hb' := sqrt_le_one.mpr hd
  have ht : √a+√b ≤ 2 := by linarith
  have he : a+b ≤ 1 + (√a+√b-1)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'),sq_sqrt ha,sq_sqrt hb]
  have hp : price 1 ≤ 0.35 := by norm_num [price]; linarith only [Five.log_two]
  linarith only [hp,price_mono (add_nonneg ha hb) he,
    price_lipschitz (le_add_of_nonneg_right (sq_nonneg (√a+√b-1)) : (1:ℝ) ≤ _),
    third_gain hl hu hs ht,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]

end Discount
end Lieb
