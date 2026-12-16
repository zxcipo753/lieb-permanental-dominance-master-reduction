module

public import LiebMasterReductionLean.FixedRadialBound

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
def Shift.check (w : Shift) (b : Box) :=
  b.scaleCheck && w.above b && w.price.check b && w.log.check &&
    chargeCheck w.jt w.jz && decide (0 < (w.X b).lo) && decide (0 ≤ (w.result b).lo)

theorem Shift.sound {w : Shift} {b : Box} (hw : w.check b = true) : b.covered := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨hs,ha⟩,hp⟩,hl⟩,hj⟩,hx⟩,hm⟩ := hw
  intro s L c d r u v hb hd
  obtain ⟨p,h⟩ := Located.exists_point hb hd hs
  have he := bounds h ha
  exact Or.inl ⟨w.x s L d,he.1,he.2,radial_le h hp hl hj he.1
    ((val_nonneg.mpr hm).trans (result_ok h hx).bounds.1)⟩

theorem coverRad (b : Box) (t : Tree Shift) (h : t.check Shift.check b = true) :
    b.covered := Tree.sound Shift.sound h

end Fixed
end Lieb
