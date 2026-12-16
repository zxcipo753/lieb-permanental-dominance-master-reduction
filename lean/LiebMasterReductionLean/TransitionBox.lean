module

public import LiebMasterReductionLean.TransitionPrice

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {L s a b c e f m o p q r u v w H : ℝ}

theorem panel (hl : 1 ≤ L) (hh : L ≤ H) (hs : p ≤ s) (ht : s ≤ q)
    (hp : 0 < p) (hu : PairScale.k p = u) (hv : PairScale.k q = v)
    (ha : 0 < a) (ha' : a ≤ u*(1+p)/2) (hr : 0 ≤ r) (hf : 0 ≤ f)
    (hlo : m+b*(1+u*(1+p)) ≤ C (a*(1+u*(1+p))))
    (hhi : m+b*(H+v*(1+q)) ≤ C (a*(H+v*(1+q))))
    (hd : v*H/2 ≤ 2*(1-I (a*(1+u*(1+p)))))
    (hn : log (1+2*a*L+2*a^2) ≤ c+w*L)
    (hj : ∀ x, 0 ≤ x → J x ≤ e+r*x)
    (hb : B s ≤ o+f*s^4)
    (h₁ : 0 ≤ margin m b c w e r o f 1 p u) (h₂ : 0 ≤ margin m b c w e r o f H p u)
    (h₃ : 0 ≤ margin m b c w e r o f 1 q u) (h₄ : 0 ≤ margin m b c w e r o f H q u)
    (h₅ : 0 ≤ margin m b c w e r o f 1 p v) (h₆ : 0 ≤ margin m b c w e r o f H p v)
    (h₇ : 0 ≤ margin m b c w e r o f 1 q v) (h₈ : 0 ≤ margin m b c w e r o f H q v) :
    Good L s := by
  have hL : 0 < L := by linarith
  have h₀ := hp.trans_le hs
  have hk := k_pos h₀
  have hu' : 0 < u := hu ▸ k_pos hp
  have hu₀ : u ≤ PairScale.k s := hu ▸ k_mono hp.le hs
  have hv₀ : PairScale.k s ≤ v := hv ▸ k_mono h₀.le ht
  have hv' := hk.trans_le hv₀
  have hₗ : 1+u*(1+p) ≤ L+PairScale.k s*(1+s) := by gcongr
  have hᵣ : L+PairScale.k s*(1+s) ≤ H+v*(1+q) := by gcongr
  refine ⟨a,ha,ha'.trans (by gcongr),?_,?_⟩
  · refine le_trans (b:=v*H/2) (by gcongr) (hd.trans ?_)
    have hd' := decreasing (by positivity : 0 < a*(1+u*(1+p))) (mul_le_mul_of_nonneg_left hₗ ha.le)
    linarith only [hd']
  have hc := C_chord (by positivity) ha hₗ hᵣ hlo hhi
  have hm := range_box hp.le hr hf hl hh hs ht hu₀ hv₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hJ := mul_le_mul_of_nonneg_left (hj (PairScale.k s*(1+s)/L) (by positivity)) hL.le
  rw [mul_add L e,mul_left_comm L r,mul_div_cancel₀ _ hL.ne'] at hJ
  unfold margin at hm
  linarith only [hb,hc,hn,hm,mul_le_mul_of_nonneg_left hJ hk.le]

end Transition
end Lieb
