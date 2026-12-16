module

public import LiebMasterReductionLean.ClockHeight

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Panel
variable {x y a b k z c d q t : ℝ} {p : Panel} {i j : ℕ}
def Border (p : Panel) (i j : ℕ) (z a b q : ℝ) : Prop :=
  let k := val p.coeff
  ∃ δ : ℝ, 0 ≤ δ ∧ (tilt a k z-tilt b k z) * (log (height k a q/a)-log (height k b q/b)) ≤ 4*δ ∧
    p.roof i j a q + δ ≤ estimate k z a (height k a q) ∧
    p.roof i j b q + δ ≤ estimate k z b (height k b q)

def Slopes (p : Panel) (z a b : ℝ) : Prop :=
  let k := val p.coeff
  (0 ≤ tilt a k z ∧ tilt a k z ≤ 4) ∧ (0 ≤ tilt b k z ∧ tilt b k z ≤ 4)

theorem border_est (ha : validShape a) (hb : validShape b) (hk : 0 < val p.coeff)
    (hq : 0 ≤ q) (hs : p.Slopes z a b) (he : p.Border i j z a b q) (hl : a ≤ x) (hu : x ≤ b) :
    p.roof i j x q ≤ estimate (val p.coeff) z x (height (val p.coeff) x q) := by
  obtain ⟨δ,hδ,hh,h₁,h₂⟩ := he
  have ht := tilt_between hs.1 hs.2 hl hu
  obtain ⟨t,h,rfl⟩ := interpolate hl hu
  have hp := height_pos ha hk hq
  have hr := height_pos hb hk hq
  refine le_trans ?_ (estimate_mono (blend_pos h ha.pos hb.pos) ht.1
    (blend_pos h hp hr) (height_x _ _ _ _ hk.le h))
  have hw := (blend_le h h₁ h₂).trans
    (estimate_x h ha.pos hb.pos hp hr ht.1 ht.2 hδ hh)
  rw [roof_x]
  unfold blend at hw ⊢
  linarith only [hw]

def Under (p : Panel) (x q : ℝ) : Prop :=
  p.eval x q ≤ gain x (val p.coeff) (height (val p.coeff) x q/x)

theorem rectangle (ha : validShape a) (hb : validShape b) (hk : 0 < val p.coeff)
    (hc : 0 ≤ c) (hd : d ≤ 28) (hz : 1 < z) (hs : p.Slopes z a b)
    (h₁ : p.Border i j z a b c) (h₂ : p.Border i j z a b d)
    (hl : a ≤ x) (hu : x ≤ b) (hy : c ≤ q) (hv : q ≤ d) : p.Under x q := by
  have hx : validShape x := ⟨ha.1.trans hl,hu.trans hb.2⟩
  refine (p.roof_upper i j hx (hv.trans hd)).trans
    (le_trans ?_ (estimate_height hx hk hz (hc.trans hy)))
  have ht := (tilt_between hs.1 hs.2 hl hu).1
  have hh := hc.trans (hy.trans hv)
  obtain ⟨t,h,rfl⟩ := interpolate hy hv
  rw [p.roof_q,height_q]
  exact (blend_le h (border_est ha hb hk hc hs h₁ hl hu)
    (border_est ha hb hk hh hs h₂ hl hu)).trans
      (estimate_q hx.pos h (height_pos hx hk hc) (height_pos hx hk hh) ht)

end Panel

end Clock
end Lieb
