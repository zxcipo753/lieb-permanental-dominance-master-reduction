module
public import LiebMasterReductionLean.FourthGain

@[expose] public section
open Real Lieb.Balance Lieb.Panels Lieb.Fixed
namespace Lieb.Reduction.Fourth

structure Cell where
  l : ℤ
  r : ℤ
  s : ℤ
  t : ℤ

def Q (i : ℤ) : ℚ := i / (unit:ℚ)
def rad (x : ℚ) := x^2/(1+x)
def cof (x : ℚ) := x/(1+rad x)
def lower (x k : ℚ) :=
  let w := 1/(1+x)
  max (k - 578/1000 + (w^2/2+w^3/6-w^5/10) - (x-k)/(1+rad x))
    (3/16*(2*rad x^2/(2+rad x^2)))

def check (b : Band) (c : Cell) : Prop :=
  0 < c.l ∧ 0 ≤ b.a ∧ 0 < b.u ∧ 0 < b.d ∧ b.d ≤ unit ∧
  logCheck (unit+c.l) c.s = true ∧ logCheck (unit*unit/b.d+1) c.t = true ∧
  Q b.u ≤ cof (Q c.l) ∧ rad (Q c.r) * cof (Q c.r)^2 ≤ Q b.h ∧
  Q b.a * Q b.h ≤ 288/100 * lower (Q c.l) (Q (logLo c.s)) - 2*Q (logHi (c.t+1)) + 1 - Q b.d^2

instance (b : Band) (c : Cell) : Decidable (check b c) := by unfold check; infer_instance

def Fits (b : Band) (x : ℝ) : Prop :=
  0 ≤ val b.a ∧ 0 < val b.u ∧ 0 < val b.d ∧ val b.d ≤ 1 ∧
  val b.u ≤ coefficient x ∧ load x ≤ val b.h ∧ val b.a * load x ≤ surplus x (val b.d)

theorem castQ (i : ℤ) : (Q i : ℝ) = val i := by simp [Q,val]

theorem cast_cof (x : ℚ) : (cof x : ℝ) = coefficient x := by
  unfold cof rad coefficient radius
  push_cast
  rfl

theorem cast_lower {x k : ℚ} (hx : 0 ≤ (x:ℝ)) (hk : (k:ℝ) ≤ log (1+x)) :
    (lower x k : ℝ) ≤ gain x := by
  unfold lower rad
  push_cast
  exact max_le (gain_high hx hk) (gain_low hx)

theorem fit {b : Band} {c : Cell} {x : ℝ} (h : check b c)
    (hl : val c.l ≤ x) (hr : x ≤ val c.r) : Fits b x := by
  obtain ⟨hx,ha,hu,hd,hd',h1,h2,h3,h4,h5⟩ := h
  have hl' := val_pos.mpr hx
  have h6 : val b.u ≤ coefficient (val c.l) := by
    have he := Rat.cast_le (K:=ℝ) |>.mpr h3
    rwa [cast_cof,castQ,castQ] at he
  have h7 : load (val c.r) ≤ val b.h := by
    have he := Rat.cast_le (K:=ℝ) |>.mpr h4
    rw [Rat.cast_mul,Rat.cast_pow,cast_cof,castQ,castQ] at he
    unfold rad at he
    push_cast at he
    rw [castQ] at he
    exact he
  have h8 := (load_mono (hl'.le.trans hl) hr).trans h7
  refine ⟨val_nonneg.mpr ha,val_pos.mpr hu,val_pos.mpr hd,by simpa using val_le.mpr hd',
    h6.trans (coefficient_mono hl'.le hl),h8,?_⟩
  have hg := (log_correct h1).1
  rw [val_add,val_unit] at hg
  have he := cast_lower (x:=Q c.l) (k:=Q (logLo c.s))
    (by rw [castQ]; exact hl'.le) (by rw [castQ,castQ]; exact hg)
  rw [castQ] at he
  have hi : (val b.d)⁻¹ ≤ val (unit*unit/b.d+1) := by
    refine le_trans (le_of_eq ?_) (ceil_div _ hd)
    have := unit_pos
    have : (0:ℝ) < b.d := by exact_mod_cast hd
    unfold val
    push_cast
    field_simp
  have ht := (log_le_log (inv_pos.mpr (val_pos.mpr hd)) hi).trans (log_correct h2).2
  rw [Real.log_inv] at ht
  have hm := Rat.cast_le (K:=ℝ) |>.mpr h5
  push_cast at hm
  simp only [castQ] at hm
  refine (mul_le_mul_of_nonneg_left h8 (val_nonneg.mpr ha)).trans (hm.trans ?_)
  unfold surplus
  linarith only [ht,he.trans (gain_mono hl' hl)]

end Lieb.Reduction.Fourth
