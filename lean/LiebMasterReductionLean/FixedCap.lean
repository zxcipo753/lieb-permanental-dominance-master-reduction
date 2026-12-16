module

public import LiebMasterReductionLean.FixedPrice

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
namespace Cap

/-- Zero selects the total load. A positive entry selects the second
inequality in the incoming-load estimate. -/
def limit (t : ℤ) (s d r : ℝ) :=
  if t = 0 then base s d+r else k s*d+val t*r

def form (t : ℤ) (b : Box) (r : ℤ) :=
  if t = 0 then b.load+pt r else b.scale*b.d+pt t*pt r

def residual (t : ℤ) (b : Box) :=
  (pt t-one)*b.s.sq - (one+pt 670000000000*b.s.sq)*b.d*(pt t*b.height-b.d)

def check (t : ℤ) (b : Box) :=
  decide (t = 0) || (decide (unit ≤ t) && decide (0 ≤ (residual t b).lo))

variable {b : Box} {p : Point} {s L c d r u v : ℝ} {t : ℤ}
variable (h : Located b p s L c d r u v)
include h

theorem linear (t j : ℤ) : (form t b j).encloses p (limit t s d (val j)) := by
  unfold form limit
  split
  · exact h.hK.add (Form.const p _)
  · exact (h.hk.mul h.hd).add ((Form.const p _).mul (Form.const p _))

theorem residual_ok (t : ℤ) :
    (residual t b).encloses p ((val t-1)*s^2-g s*d*(val t*H s d-d)) := by
  unfold g
  exact (((Form.const p _).sub (known_one p)).mul h.hs.sq).sub
    ((((known_one p).add ((known p _ (by norm_num [val,unit])).mul h.hs.sq)).mul h.hd).mul
      (((Form.const p _).mul h.hH).sub h.hd))

theorem bound (ht : check t b = true) : v ≤ limit t s d r := by
  rw [limit]
  split
  next => linarith only [h.data.hu,h.data.ht]
  next he =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,he,false_or] at ht
    have hn := (val_nonneg.mpr ht.2).trans (residual_ok h t).bounds.1
    have hs := h.data.pos
    have h₁ : 1 ≤ val t*beta s d := by
      rw [beta,← mul_div_assoc,le_div_iff₀ h.data.denom]
      unfold eta
      field_simp
      linarith only [hn]
    exact h.data.minor.trans (add_le_add_right ((div_le_iff₀ h.data.beta_pos).mpr
      (by linarith only [mul_le_mul_of_nonneg_right h₁ h.data.hr])) _)

theorem major (ht : check t b = true) :
    base s d+val b.rh-limit t s d (val b.rh) ≤ u := by
  have hv := bound h ht
  unfold limit at hv ⊢
  split
  next => linarith only [h.data.hu]
  next he =>
    rw [ite_eq_right he] at hv
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,he,false_or] at ht
    have hp := val_le.mpr ht.1
    rw [val_unit] at hp
    linarith only [hv,h.data.ht,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h.inside.2.2.2.2.2)]
end Cap

end Fixed
end Lieb
