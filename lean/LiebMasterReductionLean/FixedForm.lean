module

public import LiebMasterReductionLean.FixedPoint

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
/-- The two coordinates of the normalized parameter rectangle. -/
structure Point where
  s : ℝ
  d : ℝ
  hs : |s| ≤ 1
  hd : |d| ≤ 1

/-- An affine function plus a uniform error, all in fixed-point units. -/
structure Form where
  c : ℤ
  s : ℤ
  d : ℤ
  e : ℤ

def pt (z : ℤ) : Form := ⟨z,0,0,0⟩

namespace Form

def lin (x : Form) (s d : ℝ) := val x.c + val x.s*s + val x.d*d
def eval (x : Form) (p : Point) := x.lin p.s p.d
def rad (x : Form) : ℤ := |x.s|+|x.d|+x.e
def lo (x : Form) := x.c-x.rad
def hi (x : Form) := x.c+x.rad

def encloses (x : Form) (p : Point) (v : ℝ) : Prop := |v-x.eval p| ≤ val x.e

instance : Add Form := ⟨fun x y => ⟨x.c+y.c,x.s+y.s,x.d+y.d,x.e+y.e⟩⟩
instance : Neg Form := ⟨fun x => ⟨-x.c,-x.s,-x.d,x.e⟩⟩
instance : Sub Form := ⟨fun x y => x + -y⟩

theorem const (p : Point) (x : ℤ) : (pt x).encloses p (val x) := by
  simp [encloses,eval,lin,pt]

variable {p : Point} {x y : Form} {v w : ℝ}

theorem abs_prod {a b : ℝ} (h : |b| ≤ 1) : |a*b| ≤ |a| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h

namespace encloses

theorem error (hx : x.encloses p v) : 0 ≤ val x.e :=
  (abs_nonneg _).trans hx

theorem delta (hx : x.encloses p v) : |v-val x.c| ≤ val x.rad := by
  unfold encloses eval lin at hx
  have h₁ := abs_le.mp (abs_prod (a:=val x.s) p.hs)
  have h₂ := abs_le.mp (abs_prod (a:=val x.d) p.hd)
  simp only [rad,val_add,val_abs]
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,abs_le.mp hx],by linarith only [h₁,h₂,abs_le.mp hx]⟩

theorem bounds (hx : x.encloses p v) : val x.lo ≤ v ∧ v ≤ val x.hi := by
  rw [lo,hi,val_sub,val_add]
  constructor <;> linarith only [abs_le.mp hx.delta]

theorem neg (hx : x.encloses p v) : (-x).encloses p (-v) := by
  have he : (-x).eval p = -x.eval p := by
    change val (-x.c)+val (-x.s)*p.s+val (-x.d)*p.d = -x.eval p
    simp only [eval,lin,val_neg]
    ring
  rw [encloses,he,neg_sub_neg,abs_sub_comm]
  exact hx

theorem add (hx : x.encloses p v) (hy : y.encloses p w) : (x+y).encloses p (v+w) := by
  have he : (x+y).eval p = x.eval p+y.eval p := by
    change val (x.c+y.c)+val (x.s+y.s)*p.s+val (x.d+y.d)*p.d = _
    simp only [eval,lin,val_add]
    ring
  rw [encloses,he,add_sub_add_comm]
  change _ ≤ val (x.e+y.e)
  rw [val_add]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem sub (hx : x.encloses p v) (hy : y.encloses p w) : (x-y).encloses p (v-w) :=
  hx.add hy.neg
end encloses
end Form

end Fixed
end Lieb
