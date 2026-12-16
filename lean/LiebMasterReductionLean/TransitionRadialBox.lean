module

public import LiebMasterReductionLean.TransitionRadial

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {L s a b c e f m o p q r u v w g j : ℝ}

theorem high_panel (hl : 1.24 ≤ L) (hh : L ≤ 1.415) (hs : p ≤ s) (ht : s ≤ q)
    (hp : 0 < p) (hu : PairScale.k p = u) (hv : PairScale.k q = v)
    (hr : 0 ≤ r) (hf : 0 ≤ f) (hx : 1.415 ≤ u*(1+p))
    (ha : 0 ≤ a) (hg : 0 < g)
    (hlo : m+j*(1.24+u*(1+p)) ≤ log (1.24+u*(1+p)))
    (hhi : m+j*(1.415+v*(1+q)) ≤ log (1.415+v*(1+q)))
    (hb' : b ≤ j-der a*1.24/g^2)
    (hc : 2*(0.578-intercept a-der a*1.24*(2/g-1/(1.415+v*(1+q))))+0.69315 ≤ c)
    (hw : -2*der a/(1.415+v*(1+q)) ≤ w)
    (hj : ∀ x, 0 ≤ x → J x ≤ e+r*x)
    (hb : B s ≤ o+f*s^4)
    (h₁ : 0 ≤ margin m b c w e r o f 1.24 p u) (h₂ : 0 ≤ margin m b c w e r o f 1.415 p u)
    (h₃ : 0 ≤ margin m b c w e r o f 1.24 q u) (h₄ : 0 ≤ margin m b c w e r o f 1.415 q u)
    (h₅ : 0 ≤ margin m b c w e r o f 1.24 p v) (h₆ : 0 ≤ margin m b c w e r o f 1.415 p v)
    (h₇ : 0 ≤ margin m b c w e r o f 1.24 q v) (h₈ : 0 ≤ margin m b c w e r o f 1.415 q v) :
    B s ≤ radial L (k s) (L+k s*(1+s)) := by
  have hL : 0 < L := by linarith
  have h₀ := hp.trans_le hs
  have hk := k_pos h₀
  have hu' : 0 < u := hu ▸ k_pos hp
  have hu₀ : u ≤ PairScale.k s := hu ▸ k_mono hp.le hs
  have hv₀ : PairScale.k s ≤ v := hv ▸ k_mono h₀.le ht
  have hv' := hk.trans_le hv₀
  have hₗ : 1.24+u*(1+p) ≤ L+PairScale.k s*(1+s) := by gcongr
  have hᵣ : L+PairScale.k s*(1+s) ≤ 1.415+v*(1+q) := by gcongr
  have hm := range_box hp.le hr hf hl hh hs ht hu₀ hv₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have h₂L : 2*L ≤ L+PairScale.k s*(1+s) := by
    have : u*(1+p) ≤ PairScale.k s*(1+s) := by gcongr
    linarith
  exact radial_margin hL hk.le h₀.le
    (signal_bound (by norm_num) hl h₂L (by positivity) hᵣ hₗ ha hg hlo hhi hb' hc hw) hj hb hm

end Transition
end Lieb
