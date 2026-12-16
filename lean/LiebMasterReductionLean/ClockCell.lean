module

public import LiebMasterReductionLean.ClockBorder

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Witness
variable {v : Witness} {p : Panel} {k q r l : ℤ} {a : Angle}
def cell (v : Witness) (p : Panel) (a b c d i j u w : ℤ) :=
  v.check p.coeff && decide (v.a.x = a) && decide (v.b.x = b) &&
  v.checkPair p c i j && v.checkPair p d u w

def tail (v : Witness) (p : Panel) (a b i j : ℤ) :=
  v.check p.coeff && decide (v.a.x = a) && decide (v.b.x = b) &&
  v.checkPair p (28*unit) i j &&
  decide (2*unit ≤ v.w.lo p.coeff a) && decide (2*unit ≤ v.w.lo p.coeff b) &&
  decide ((p.low.get v.i).m = 60000000000) && decide ((p.high.get v.j).m = 60000000000)

theorem facts (h : v.check p.coeff = true) :
    v.a.check = true ∧ v.b.check = true ∧ v.w.check = true := by
  simp only [check,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2⟩

theorem cell_ok {a b c d i j u w : ℤ} {x t : ℝ} (h : v.cell p a b c d i j u w = true)
    (hk : 0 < val p.coeff) (hc : 0 ≤ val c) (hd : val d ≤ 28)
    (hx : val a ≤ x) (hy : x ≤ val b) (hl : val c ≤ t) (hu : t ≤ val d) :
    p.Under x t := by
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,rfl⟩,rfl⟩,h₁⟩,h₂⟩ := h
  obtain ⟨ha,hb,hw⟩ := facts hv
  exact Panel.rectangle (Angle.valid ha) (Angle.valid hb) hk hc hd (Anchor.pos hw)
    (slopes hv hk.le) (border hv hk.le h₁) (border hv hk.le h₂) hx hy hl hu

theorem tail_ok {a b i j : ℤ} {x t : ℝ} (h : v.tail p a b i j = true)
    (hk : 0.75 ≤ val p.coeff) (hx : val a ≤ x) (hy : x ≤ val b) (ht : 28 ≤ t) :
    p.Under x t := by
  simp only [tail,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hv,rfl⟩,rfl⟩,h₁⟩,h₂⟩,h₃⟩,hi⟩,hj⟩ := h
  obtain ⟨ha,hb,hw⟩ := facts hv
  have hp : 0 ≤ val p.coeff := by linarith
  have he := border hv hp h₁
  rw [show val (28*unit) = 28 by norm_num [val,unit]] at he
  have hs : val (2*unit) = 2 := by norm_num [val,unit]
  apply Panel.ray (Angle.valid ha) (Angle.valid hb) hk (Anchor.pos hw) (slopes hv hp)
    he _ _ hi hj hx hy ht
  · exact hs.ge.trans ((val_le.mpr h₂).trans (Anchor.tilt_le hw hp (Angle.valid ha).pos.le).1)
  exact hs.ge.trans ((val_le.mpr h₃).trans (Anchor.tilt_le hw hp (Angle.valid hb).pos.le).1)

end Witness

end Clock
end Lieb
