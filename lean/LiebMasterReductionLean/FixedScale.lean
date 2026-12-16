module

public import LiebMasterReductionLean.FixedLoss

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
theorem known (p : Point) (n : ℤ) {v : ℝ} (h : val n = v) : (pt n).encloses p v :=
  h ▸ Form.const p n

def one := pt unit
def two := pt 2000000000000
def half := pt 500000000000

theorem known_one (p : Point) : one.encloses p 1 := known p _ val_unit
theorem known_two (p : Point) : two.encloses p 2 := known p _ (by norm_num [val,unit])
theorem known_half (p : Point) : half.encloses p (1/2) := known p _ (by norm_num [val,unit])

namespace Box

def scaleCheck (b : Box) : Bool :=
  if b.sh ≤ 500000000000 then true
  else if b.sh ≤ 750000000000 then decide (500000000000 ≤ b.sl)
  else if b.sh ≤ 850000000000 then decide (750000000000 ≤ b.sl)
  else decide (850000000000 ≤ b.sl)

def scale (b : Box) : Form :=
  if b.sh ≤ 500000000000 then b.s*(pt 350000000000 + pt 2500000000000*b.s)
  else if b.sh ≤ 750000000000 then pt 1600000000000*b.s
  else if b.sh ≤ 850000000000 then pt 5000000000000*b.s-pt 2550000000000
  else pt 1700000000000

def a (b : Box) := (b.scale*(one+b.s))*half

variable {b : Box} {s d r : ℝ} {p : Point}

theorem scale_ok (hs : 0.1 ≤ s) (hb : b.inside s d r)
    (hx : b.s.encloses p s) (h : b.scaleCheck = true) : b.scale.encloses p (k s) := by
  unfold scaleCheck at h
  unfold scale
  split
  next he =>
    have ht : s ≤ 0.5 := hb.2.1.trans ((val_le.mpr he).trans (by norm_num [val,unit]))
    rw [k_second hs ht]
    exact hx.mul ((known p _ (by norm_num [val,unit])).add
      ((known p _ (by norm_num [val,unit])).mul hx))
  next he =>
    rw [ite_eq_right he] at h
    split
    next hl =>
      rw [ite_eq_left hl,decide_eq_true_eq] at h
      have ht : s ≤ 0.75 := hb.2.1.trans ((val_le.mpr hl).trans (by norm_num [val,unit]))
      have hu : 0.5 ≤ s := le_trans (by norm_num [val,unit] : (0.5:ℝ) ≤ val 500000000000)
        ((val_le.mpr h).trans hb.1)
      rw [k_third hu ht]
      exact (known p _ (by norm_num [val,unit])).mul hx
    next hl =>
      rw [ite_eq_right hl] at h
      split
      next hj =>
        rw [ite_eq_left hj,decide_eq_true_eq] at h
        have ht : s ≤ 0.85 := hb.2.1.trans ((val_le.mpr hj).trans (by norm_num [val,unit]))
        have hu : 0.75 ≤ s := le_trans (by norm_num [val,unit] : (0.75:ℝ) ≤ val 750000000000)
          ((val_le.mpr h).trans hb.1)
        rw [k_fourth hu ht]
        exact ((known p _ (by norm_num [val,unit])).mul hx).sub
          (known p _ (by norm_num [val,unit]))
      next hj =>
        rw [ite_eq_right hj,decide_eq_true_eq] at h
        have hu : 0.85 ≤ s := le_trans (by norm_num [val,unit] : (0.85:ℝ) ≤ val 850000000000)
          ((val_le.mpr h).trans hb.1)
        rw [k_large hu]
        exact known p _ (by norm_num [val,unit])

theorem coeff_ok (hx : b.s.encloses p s) (hk : b.scale.encloses p (k s)) :
    b.a.encloses p (coeff s) := by
  rw [coeff,div_eq_mul_one_div]
  exact (hk.mul ((known_one p).add hx)).mul (known_half p)
end Box

end Fixed
end Lieb
