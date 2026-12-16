module

public import LiebMasterReductionLean.TransitionRadialBox

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {L s a b c e f m o p q r u v w g j l h t : ℝ}

theorem shift_panel (hl : l ≤ L) (hh : L ≤ h) (hs : p ≤ s) (ht : s ≤ q)
    (hlp : 0 < l) (htp : 0 ≤ t) (hp : 0 < p) (hu : PairScale.k p = u) (hv : PairScale.k q = v)
    (hr : 0 ≤ r) (hf : 0 ≤ f) (hx : h ≤ u*(1+p)+t)
    (ha : 0 ≤ a) (hg : 0 < g)
    (hlo : m+j*(l+u*(1+p)+t) ≤ log (l+u*(1+p)+t))
    (hhi : m+j*(h+v*(1+q)+t) ≤ log (h+v*(1+q)+t))
    (hb' : b ≤ j-der a*l/g^2)
    (hc : 2*(0.578-intercept a-der a*l*(2/g-1/(h+v*(1+q)+t)))+0.69315 ≤ c)
    (hw : -2*der a/(h+v*(1+q)+t) ≤ w)
    (hj : ∀ x, 0 ≤ x → J x ≤ e+r*x)
    (hb : B s ≤ o+f*s^4)
    (h₁ : 0 ≤ margin (m+b*t) b c w e r (o+v*r*t) f l p u) (h₂ : 0 ≤ margin (m+b*t) b c w e r (o+v*r*t) f h p u)
    (h₃ : 0 ≤ margin (m+b*t) b c w e r (o+v*r*t) f l q u) (h₄ : 0 ≤ margin (m+b*t) b c w e r (o+v*r*t) f h q u)
    (h₅ : 0 ≤ margin (m+b*t) b c w e r (o+v*r*t) f l p v) (h₆ : 0 ≤ margin (m+b*t) b c w e r (o+v*r*t) f h p v)
    (h₇ : 0 ≤ margin (m+b*t) b c w e r (o+v*r*t) f l q v) (h₈ : 0 ≤ margin (m+b*t) b c w e r (o+v*r*t) f h q v) :
    B s ≤ radial L (k s) (L+k s*(1+s)+t) := by
  have hL : 0 < L := by linarith
  have h₀ := hp.trans_le hs
  have hk := k_pos h₀
  have hu' : 0 < u := hu ▸ k_pos hp
  have hu₀ : u ≤ PairScale.k s := hu ▸ k_mono hp.le hs
  have hv₀ : PairScale.k s ≤ v := hv ▸ k_mono h₀.le ht
  have hv' := hk.trans_le hv₀
  have hₗ : l+u*(1+p)+t ≤ L+PairScale.k s*(1+s)+t := by gcongr
  have hᵣ : L+PairScale.k s*(1+s)+t ≤ h+v*(1+q)+t := by gcongr
  have hm := range_box hp.le hr hf hl hh hs ht hu₀ hv₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have h₂L : 2*L ≤ L+PairScale.k s*(1+s)+t := by
    have : u*(1+p) ≤ PairScale.k s*(1+s) := by gcongr
    linarith
  have hsig := signal_bound hlp.le hl h₂L (by positivity) hᵣ hₗ ha hg hlo hhi hb' hc hw
  have hJ := mul_le_mul_of_nonneg_left (hj ((PairScale.k s*(1+s)+t)/L) (by positivity)) hL.le
  rw [mul_add L e,mul_left_comm L r,mul_div_cancel₀ _ hL.ne'] at hJ
  rw [radial,show L+k s*(1+s)+t-L = k s*(1+s)+t by ring]
  unfold margin at hm
  linarith only [hb,hsig,hm,mul_le_mul_of_nonneg_left hJ hk.le,
    mul_le_mul_of_nonneg_right hv₀ (mul_nonneg hr htp)]

end Transition
end Lieb
