module

public import LiebMasterReductionLean.SharpQuartet
public import LiebMasterReductionLean.QuartetScale

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

def residual (x d : ℝ) := 9*(1-x^4)^2-25*x^2*(d-x^2)^3

set_option maxHeartbeats 1000000 in
theorem lower_interval {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    let x := (313+47*t)/400
    0 ≤ residual x (1.18+0.38*(0.90-x)) := by
  intro x
  have hv := sub_nonneg.mpr hu
  rw [show residual x (1.18+0.38*(0.90-x)) =
      (585200272378527157*(1-t)^8 +
      118067629063946786820*t*(1-t)^7 +
      730564129590108146400*t^2*(1-t)^6 +
      1895046395476944268800*t^3*(1-t)^5 +
      2622319069774052352000*t^4*(1-t)^4 +
      2055697051958046720000*t^5*(1-t)^3 +
      888761542346752000000*t^6*(1-t)^2 +
      186093660487680000000*t^7*(1-t) +
      12675199795200000000*t^8)/327680000000000000000 by
        unfold residual x; ring]
  positivity

theorem upper_interval {t : ℝ} (ht : 0 ≤ t) :
    let x := 0.90+t
    0 ≤ residual x (1+1.8*(1-x)) := by
  intro x
  rw [show residual x (1+1.8*(1-x)) = (10*t-1)^2 *
      (8500000*t^6+96650000*t^5+432900000*t^4+898705000*t^3+
        813085250*t^2+259591365*t+967041)/25000000 by
      unfold residual x; ring]
  positivity

theorem threshold_polynomial {x : ℝ} (hx : 0.7825 ≤ x) :
    25*x^2*(threshold x - x^2)^3 ≤ 9*(1-x^4)^2 := by
  rcases le_total x 0.90 with h|h
  · have he := lower_interval (t := (400*x-313)/47) (by linarith) (by linarith)
    dsimp only at he
    rw [show (313+47*((400*x-313)/47))/400 = x by ring] at he
    rw [threshold,min_eq_right (by linarith)]
    exact sub_nonneg.mp he
  have he := upper_interval (show 0 ≤ x-0.90 by linarith)
  dsimp only at he
  rw [add_sub_cancel] at he
  rw [threshold,min_eq_left (by linarith)]
  exact sub_nonneg.mp he

theorem threshold_bound {m b : ℝ} (hb : 1 ≤ b) (hm : m ≤ 8/3)
    (he : m ≤ 1+5/3*(Real.sqrt (b-1))^3) :
    let x := (max 1 m)^(-1/4:ℝ)
    0.7825 ≤ x ∧ x ≤ 1 ∧ threshold x ≤ x^2*b := by
  intro x
  let q := max 1 m
  let y := Real.sqrt (b-1)
  have hq : 1 ≤ q := le_max_left _ _
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx : 0 < x := Real.rpow_pos_of_pos hp _
  have hxq : x^4 * q = 1 := by
    change (q^(-1/4:ℝ))^(4:ℕ) * q = 1
    rw [← Real.rpow_mul_natCast hp.le,show (-1/4:ℝ)*↑(4:ℕ) = -1 by norm_num,
      Real.rpow_neg_one,inv_mul_cancel₀ hp.ne']
  have ha : 0.7825 ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hx.le
    have hu : q ≤ 8/3 := max_le (by norm_num) hm
    linarith only [hxq,mul_le_mul_of_nonneg_left hu (pow_nonneg hx.le 4)]
  have hu : x ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) zero_le_one
    linarith only [hxq,mul_le_mul_of_nonneg_left hq (pow_nonneg hx.le 4)]
  refine ⟨ha,hu,?_⟩
  have hr : q ≤ 1+5/3*y^3 := max_le (le_add_of_nonneg_right (by positivity)) he
  have h₁ : 3*(1-x^4) ≤ 5*x^4*y^3 := by
    linarith only [hxq,mul_le_mul_of_nonneg_left hr (pow_nonneg hx.le 4)]
  have hl := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr
    (pow_le_one₀ hx.le hu (n := 4)))) h₁ 2
  suffices threshold x - x^2 ≤ x^2*y^2 by
    rw [show y^2 = b-1 from Real.sq_sqrt (sub_nonneg.mpr hb)] at this
    linarith only [this]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 25*x^2)
  linarith only [hl,threshold_polynomial ha]

theorem shape : ShapeBound := by
  intro G hp hu χ hn
  obtain ⟨hl,hm,he⟩ := sharp hp hu hn
  exact threshold_bound hl hm he

end Quartet

theorem alternating_of_nested (h : NestedCuts) : AlternatingQuartic :=
  Quartet.alternating_of_shape h Quartet.shape

end Lieb
