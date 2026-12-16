module

public import LiebMasterReductionLean.ClockCorners

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Witness
variable {v : Witness} {p : Panel} {k q r l : ℤ} {a : Angle}
def checkRow (v : Witness) (p : Panel) (u : Angle) (q r m : ℤ) :=
  chordCheck (raw u.x p.coeff q) (divisor u.x) r &&
    decide (4 * p.cost v.i v.j u.x q + m ≤ 4 * v.w.corner p.coeff u r)

def margin (v : Witness) (k l r : ℤ) :=
  Range.margin (v.w.sl k v.a) (v.w.sl k v.b) (logs l) (logs r)

def checkPair (v : Witness) (p : Panel) (q l r : ℤ) :=
  let m := v.margin p.coeff l r
  v.checkRow p v.a q l m && v.checkRow p v.b q r m

theorem row_ok {m : ℤ} (ha : a.check = true) (hw : v.w.check = true)
    (hk : 0 ≤ val p.coeff) (hh : v.spanCheck p.coeff a = true)
    (h : v.checkRow p a q r m = true) :
    p.roof v.i v.j (val a.x) (val q) + val m/4 ≤
      estimate (val p.coeff) (val v.w.z) (val a.x) (height (val p.coeff) (val a.x) (val q)) := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := val_le.mpr h.2
  rw [val_add,val_four,val_four] at he
  linarith only [he,corner_ok ha hw hk hh h.1,p.cost_le v.i v.j a.x q (Angle.valid ha)]

theorem border (h : v.check p.coeff = true) (hk : 0 ≤ val p.coeff)
    (hp : v.checkPair p q l r = true) :
    p.Border v.i v.j (val v.w.z) (val v.a.x) (val v.b.x) (val q) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hw⟩,hl⟩,hr⟩ := h
  rw [checkPair] at hp
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hp
  have e₁ := Angle.Y_log (k:=p.coeff) (q:=q) (r:=l) ha (Bool.and_eq_true_iff.mp h₁).1
  have e₂ := Angle.Y_log (k:=p.coeff) (q:=q) (r:=r) hb (Bool.and_eq_true_iff.mp h₂).1
  have hm := Range.bounds (a:=v.w.sl p.coeff v.a) (b:=v.w.sl p.coeff v.b)
    (c:=logs l) (d:=logs r)
    (Anchor.tilt_le hw hk (Angle.valid ha).pos.le) (Anchor.tilt_le hw hk (Angle.valid hb).pos.le) e₁ e₂
  refine ⟨val (v.margin p.coeff l r)/4,div_nonneg ((abs_nonneg _).trans hm) (by norm_num),
    ?_,row_ok ha hw hk hl h₁,row_ok hb hw hk hr h₂⟩
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact (le_abs_self _).trans hm

end Witness

end Clock
end Lieb
