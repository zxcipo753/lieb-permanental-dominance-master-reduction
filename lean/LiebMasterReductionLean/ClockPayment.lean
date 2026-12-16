module

public import LiebMasterReductionLean.ClockJoint

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
theorem cross_of_joint (hj : ∀ m : ℕ, m ≤ 360 → joint m = true) (m : ℕ) :
    ∃ W D E : ℝ, 0 < W ∧
      (∀ x, validShape x → ∀ a : ℝ, 1 ≤ a →
        W + 0.19*log a ≤ plan.J x m 0 (0.831*scale m^2*a)) ∧
      (∀ y, validShape y → ∀ L : ℝ, 1 ≤ L →
        D + E*log L ≤ plan.J y 0 m (0.826*L/scale m^6)) ∧
      0.2 ≤ 0.988*W/scale m^3 ∧ 0.399 ≤ 0.988*W/scale m^3+D ∧ 0.5 ≤ 0.988*W/scale m^3+E := by
  let k := min m 360
  let w := (earlyEntry k).total
  let z := (lateEntry k).total
  have h : good k w z = true := hj k (min_le_right _ _)
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw,hs⟩,hc⟩,hd⟩,he⟩ := h
  refine ⟨val w.base,val z.base,val z.slope,val_pos.mpr hw,?_,?_,?_⟩
  · intro x hx a ha
    refine le_trans ?_ (Entry.price (early_covers m) hx ha)
    have hh : 0.19 ≤ val w.slope := by
      rw [show (0.19:ℝ) = val 190000000000 by norm_num [val,unit]]
      exact val_le.mpr hs
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (log_nonneg ha))
  · intro y hy L hL
    rw [show 0.826*L/scale m^6 = strongA m * L by unfold strongA; ring]
    exact Entry.price (late_covers m) hy hL
  have hp := discounted_le hw (min_le_left m 360)
  rw [show (0.2:ℝ) = val 200000000000 by norm_num [val,unit],
    show (0.399:ℝ) = val 399000000000 by norm_num [val,unit],
    show (0.5:ℝ) = val 500000000000 by norm_num [val,unit]]
  have ha := val_le.mpr hd
  have hb := val_le.mpr he
  rw [val_add] at ha hb
  exact ⟨(val_le.mpr hc).trans hp,ha.trans (add_le_add hp le_rfl),
    hb.trans (add_le_add hp le_rfl)⟩

end Clock
end Lieb
