module

public import LiebMasterReductionLean.RadialSupport

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Radial
open Real Panels
variable {g w m b r c e l h a v L s : ℝ}

theorem across_L (hl : l ≤ L) (hh : L ≤ h) (hb : 0 ≤ b)
    (h₁ : 0 ≤ margin g w m b r c e l s)
    (h₂ : 0 ≤ margin g w m b r c e h s) :
    0 ≤ margin g w m b r c e L s := by
  let t := 1.7*(1+s)
  let u := 2*(m+1-0.578+intercept w)-0.69315 - 1.7*(r*t) - (c+e*s)
  have h₀ (x) : margin g w m b r c e x s =
      u*t-2*g + (u-1.7*b*t+2*slope w)*x - 1.7*b*x^2 := by
    unfold margin signal u t
    ring
  rw [h₀] at h₁ h₂ ⊢
  exact between hl hh (by positivity) h₁ h₂

theorem across_s (ha : a ≤ s) (hv : s ≤ v) (hr : 0 ≤ r) (he : 0 ≤ e)
    (h₁ : 0 ≤ margin g w m b r c e L a)
    (h₂ : 0 ≤ margin g w m b r c e L v) :
    0 ≤ margin g w m b r c e L s := by
  let t := 1.7*r*1.7+e
  let u := 2*(m+1-0.578+intercept w)-0.69315 - 1.7*(b*L+r*1.7) - c
  have h₀ (x) : margin g w m b r c e L x =
      (u*(L+1.7)+2*slope w*L-2*g) + (u*1.7-t*(L+1.7))*x - 1.7*t*x^2 := by
    unfold margin signal u t
    ring
  rw [h₀] at h₁ h₂ ⊢
  have ht : 0 ≤ t := by unfold t; positivity
  exact between ha hv (by positivity) h₁ h₂

theorem rectangle (hl : l ≤ L) (hh : L ≤ h) (ha : a ≤ s) (hv : s ≤ v)
    (hg : 0 < g) (hw : 0 ≤ w) (hm : m ≤ log g)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e) (hj : ∀ x, 0 ≤ x → J x ≤ b+r*x)
    (hp : PairScale.B s ≤ c+e*s)
    (hx : 1 ≤ l ∧ h ≤ 1.415 ∧ 0.86 ≤ a)
    (h₁ : 0 ≤ margin g w m b r c e l a)
    (h₂ : 0 ≤ margin g w m b r c e l v)
    (h₃ : 0 ≤ margin g w m b r c e h a)
    (h₄ : 0 ≤ margin g w m b r c e h v) :
    PairScale.B s ≤ floor L s :=
  margin_bound (hx.1.trans hl) (hh.trans hx.2.1) (hx.2.2.trans ha) hg hw hm hj hp
    (across_L hl hh hb (across_s ha hv hr he h₁ h₂) (across_s ha hv hr he h₃ h₄))

theorem first_cost (ha : 0.86 ≤ s) (hv : s ≤ 1) : PairScale.B s ≤ -0.2734+0.47*s := by
  linarith only [B_initial ha hv]

end Radial
end Lieb
