module

public import LiebMasterReductionLean.FixedScale

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
namespace Form

def sq (x : Form) := x*x
def posSq (x : Form) : Form :=
  if 0 ≤ x.lo then x.sq
  else
    let y := (max x.hi 0)^2 / 2000000000000 + 1
    ⟨y,0,0,y⟩

variable {p : Point} {x : Form} {v : ℝ}

theorem encloses.sq (h : x.encloses p v) : x.sq.encloses p (v^2) := by
  rw [pow_two]; exact h.mul h

theorem encloses.posSq (h : x.encloses p v) : x.posSq.encloses p (max v 0 ^2) := by
  unfold Form.posSq
  split
  next hl =>
    rw [max_eq_left ((val_nonneg.mpr hl).trans h.bounds.1)]
    exact h.sq
  next =>
    let y := (max x.hi 0)^2 / 2000000000000 + 1
    have hu : max v 0 ≤ val (max x.hi 0) :=
      max_le (h.bounds.2.trans (val_le.mpr (le_max_left _ _))) (val_nonneg.mpr (le_max_right _ _))
    have ht := upper_square (max x.hi 0) (by decide : (0:ℤ) < 2000000000000)
    rw [show val 2000000000000 = 2 by norm_num [val,unit]] at ht
    have hh : max v 0 ^ 2 / 2 ≤ val y :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hu 2) (by norm_num)).trans ht
    simp only [Form.encloses,eval,lin,val_zero,zero_mul,add_zero]
    change |max v 0 ^ 2-val y| ≤ val y
    exact abs_le.mpr ⟨by linarith [sq_nonneg (max v 0)],by linarith⟩

end Form

def shapeBand : Form := ⟨130000000000,0,0,5000000000⟩

namespace Box
def major (b : Box) := one - b.d.sq*half - b.d.sq.sq*shapeBand
def height (b : Box) := b.s*(one+(b.s-two*b.d).posSq*pt 100000000000)
def load (b : Box) := b.scale*b.height
def N (b : Box) := b.major+b.d+b.scale

variable {p : Point} {b : Box} {s d c : ℝ}

theorem major_ok (hd : b.d.encloses p d) (hc : 0.5 ≤ c) (h₀ : 0 < d)
    (hu : d ≤ 0.35) (he : c^2+d^2 = 1) : b.major.encloses p c := by
  have h₁ : 0.936 ≤ c := by nlinarith
  have h₂ : c ≤ 1 := by nlinarith
  have hp : 0 < 1+c := by linarith
  have hb : shapeBand.encloses p (1/(2*(1+c)^2)) := by
    simp only [Form.encloses,shapeBand,Form.eval,Form.lin,val_zero,zero_mul,add_zero,
      show val 130000000000 = 0.13 by norm_num [val,unit],
      show val 5000000000 = 0.005 by norm_num [val,unit]]
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
      nlinarith
    · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
      nlinarith
  have hi : d^2 = (1-c)*(1+c) := by linarith
  have hj : 1-d^2*(1/2)-(d^2)^2*(1/(2*(1+c)^2)) = c := by
    rw [hi]
    field_simp
    ring
  exact hj ▸ (((known_one p).sub (hd.sq.mul (known_half p))).sub (hd.sq.sq.mul hb) :
    b.major.encloses p (1-d^2*(1/2)-(d^2)^2*(1/(2*(1+c)^2))))

theorem height_ok (hs : b.s.encloses p s) (hd : b.d.encloses p d) :
    b.height.encloses p (H s d) := by
  rw [H,f,div_eq_mul_one_div]
  exact hs.mul ((known_one p).add ((hs.sub ((known_two p).mul hd)).posSq.mul
    (known p _ (by norm_num [val,unit]))))

end Box

end Fixed
end Lieb
