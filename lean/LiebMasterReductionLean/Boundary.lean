module

public import LiebMasterReductionLean.FaceBound

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

def Safe (s r h : ℝ) : Prop :=
  0 ≤ s+3*r+h ∧ s*(s^2/3-2*h)/3 ≤ (s+3*r+h)^2

theorem safe_mono {s r r' h h' : ℝ} (hs : 0 ≤ s) (hr : r ≤ r') (hh : h ≤ h')
    (he : Safe s r h) : Safe s r' h' := by
  have ha : s+3*r+h ≤ s+3*r'+h' := by linarith
  refine ⟨he.1.trans ha, le_trans ?_ (he.2.trans (pow_le_pow_left₀ he.1 ha 2))⟩
  linarith only [mul_le_mul_of_nonneg_left hh hs]

theorem boundary_0 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    let s := (2+t^2)/3
    let r := -((t-2)^2 * (t+1))/27
    let h := 1-s+2*r
    Safe s r h := by
  intro s r h
  have hh := sub_nonneg.mpr hu
  constructor
  · rw [show s+3*r+h =
        7/27*(1-t)^3 +
        7/9*t*(1-t)^2 +
        4/3*t^2*(1-t) +
        17/27*t^3 by unfold h r s; ring]
    positivity
  rw [← sub_nonneg,show (s+3*r+h)^2-s*(s^2/3-2*h)/3 =
        37/729*(1-t)^6 +
        74/243*t*(1-t)^5 +
        233/243*t^2*(1-t)^4 +
        1222/729*t^3*(1-t)^3 +
        442/243*t^4*(1-t)^2 +
        244/243*t^5*(1-t) +
        136/729*t^6 by unfold h r s; ring]
  positivity

theorem boundary_1 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    let s := (2+(1+t)^2)/3
    let r := -((1+t-2)^2 * (1+t+1))/27
    let h := -s^2/6
    Safe s r h := by
  intro s r h
  have hh := sub_nonneg.mpr hu
  constructor
  · rw [show s+3*r+h =
        11/18*(1-t)^4 +
        29/9*t*(1-t)^3 +
        166/27*t^2*(1-t)^2 +
        44/9*t^3*(1-t) +
        4/3*t^4 by unfold h r s; ring]
    positivity
  rw [← sub_nonneg,show (s+3*r+h)^2-s*(s^2/3-2*h)/3 =
        49/324*(1-t)^8 +
        139/81*t*(1-t)^7 +
        1955/243*t^2*(1-t)^6 +
        1648/81*t^3*(1-t)^5 +
        21916/729*t^4*(1-t)^4 +
        2104/81*t^5*(1-t)^3 +
        328/27*t^6*(1-t)^2 +
        64/27*t^7*(1-t) by unfold h r s; ring]
  positivity

theorem boundary_2 {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    let s := 2+4*t
    let r := s-2
    let h := -s^2/6
    Safe s r h := by
  intro s r h
  have hh := sub_nonneg.mpr hu
  constructor
  · rw [show s+3*r+h =
        4/3*(1-t)^2 +
        16*t*(1-t) +
        12*t^2 by unfold h r s; ring]
    positivity
  rw [← sub_nonneg,show (s+3*r+h)^2-s*(s^2/3-2*h)/3 =
        224/9*t*(1-t)^3 +
        224*t^2*(1-t)^2 +
        288*t^3*(1-t) +
        96*t^4 by unfold h r s; ring]
  positivity

theorem safe_small {e : Edges} (hd : (corr e).det = 0) {v : ℝ} (hv : 0 ≤ v)
    (hs : S e = (2+v^2)/3) (hr : -((v-2)^2*(v+1))/27 ≤ (T e).re) (hu : v ≤ 2) :
    Safe (S e) (T e).re (H e) := by
  have hh : 1 - S e + 2*(T e).re ≤ H e := by
    rw [det_corr,Complex.ofReal_eq_zero] at hd
    linarith only [hd,D_nonneg e]
  rcases le_total v 1 with h|h
  · refine safe_mono (S_nonneg e) hr (h := 1-S e+2*(-((v-2)^2*(v+1))/27))
      (by linarith only [hh,hr]) ?_
    rw [hs]
    exact boundary_0 hv h
  refine safe_mono (S_nonneg e) hr (cycle_bounds e).1 ?_
  rw [hs]
  have he := boundary_1 (sub_nonneg.mpr h) (by linarith : v-1 ≤ 1)
  dsimp only at he
  rw [add_sub_cancel] at he
  exact he

theorem safe_large {e : Edges} (hs : 2 ≤ S e) (hu : S e ≤ 6)
    (hr : S e-2 ≤ (T e).re) : Safe (S e) (T e).re (H e) := by
  refine safe_mono (S_nonneg e) hr (cycle_bounds e).1 ?_
  have he := boundary_2 (t := (S e-2)/4) (by linarith) (by linarith)
  dsimp only at he
  rwa [show 2+4*((S e-2)/4)=S e by ring] at he

theorem safe_ordinary {e : Edges} (hs : Safe (S e) (T e).re (H e))
    {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (lineSum χ (corr e)).re ≤ (corr e).permanent.re := by
  have he : ((2*(χ cycle).im)*(T e).im)^2 ≤ (S e + 3*(T e).re + H e)^2 := by
    rw [mul_pow,(primitive (root_eq hn)).2.1]
    exact (imaginary_bound e).trans hs.2
  rw [← sub_nonneg,deficit e hn]
  have h := (sq_le_sq.mp he)
  rw [abs_of_nonneg hs.1] at h
  linarith only [(abs_le.mp h).1]

end Quartet
end Lieb
