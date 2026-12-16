module

public import LiebMasterReductionLean.ClockRectangle

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Panel
variable {x y a b k z c d q t : ℝ} {p : Panel} {i j : ℕ}
theorem ray_log (hx : validShape x) (hk : 0.75 ≤ k) (hq : 28 ≤ q) :
    0.84*log (q/28) ≤ log (height k x q/x) - log (height k x 28/x) := by
  have hp : 0 < k := by linarith
  have hh : height k x 28 ≤ 33*k := by
    have hl : threshold x ≤ 2 := (min_le_right _ _).trans (by linarith only [hx.1])
    unfold height
    linarith only [hx.2,hk,mul_le_mul_of_nonneg_left hl hp.le]
  have hb := height_pos hx hp (by norm_num : (0:ℝ) ≤ 28)
  have hz : 0 < q/28 := by linarith
  have hw : UnitWeight 0.84 := ⟨by norm_num,by norm_num⟩
  have hg := log_blend hw zero_lt_one hz
  rw [Real.log_one,show blend 0.84 0 (log (q/28)) = 0.84*log (q/28) by unfold blend;ring] at hg
  have ht : height k x q = height k x 28 + k*(q-28) := by unfold height;ring
  rw [← Real.log_div (div_pos (height_pos hx hp (by linarith : 0 ≤ q)) hx.pos).ne'
    (div_pos hb hx.pos).ne',div_div_div_cancel_right₀ hx.pos.ne']
  refine hg.trans (Real.log_le_log (blend_pos hw zero_lt_one hz) ((le_div_iff₀ hb).mpr ?_))
  rw [ht,blend]
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hq),
    mul_nonneg hp.le (sub_nonneg.mpr hq)]

theorem estimate_ray (hx : validShape x) (hk : 0.75 ≤ k) (hq : 28 ≤ q)
    (hs : 2 ≤ tilt x k z) : estimate k z x (height k x 28) + 1.68*log (q/28) ≤
      estimate k z x (height k x q) := by
  have hh := ray_log hx hk hq
  have hl := Real.log_nonneg (by linarith : 1 ≤ q/28)
  unfold estimate
  linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ tilt x k z),
    mul_le_mul_of_nonneg_right hs hl]

theorem ray_upper (p : Panel) (hx : validShape x) (hq : 28 ≤ q)
    (hl : (p.low.get i).m = 60000000000) (hh : (p.high.get j).m = 60000000000) :
    p.eval x q ≤ p.roof i j x 28 + 1.68*log (q/28) := by
  refine (blend_le (normalized hx) (p.low.upper i q) (p.high.upper j q)).trans_eq ?_
  rw [roof,axis_high hq]
  simp only [Line.eval,hl,hh,show val 60000000000 = 0.06 by norm_num [val,unit],mix,blend]
  ring

theorem ray (ha : validShape a) (hb : validShape b) (hk : 0.75 ≤ val p.coeff)
    (hz : 1 < z) (hs : p.Slopes z a b) (h₁ : p.Border i j z a b 28)
    (ht : 2 ≤ tilt a (val p.coeff) z) (ht' : 2 ≤ tilt b (val p.coeff) z)
    (hi : (p.low.get i).m = 60000000000) (hj : (p.high.get j).m = 60000000000)
    (hl : a ≤ x) (hu : x ≤ b) (hq : 28 ≤ q) : p.Under x q := by
  have hp : 0 < val p.coeff := by linarith
  have hx : validShape x := ⟨ha.1.trans hl,hu.trans hb.2⟩
  have h₂ : 2 ≤ tilt x (val p.coeff) z := by
    obtain ⟨t,h,rfl⟩ := interpolate hl hu
    rw [tilt_blend]
    exact (blend_const _ _).symm.le.trans (blend_le h ht ht')
  exact (p.ray_upper hx hq hi hj).trans ((add_le_add
    (border_est ha hb hp (by norm_num) hs h₁ hl hu) le_rfl).trans
    ((estimate_ray hx hk hq h₂).trans (estimate_height hx hp hz (by linarith))))

end Panel

end Clock
end Lieb
