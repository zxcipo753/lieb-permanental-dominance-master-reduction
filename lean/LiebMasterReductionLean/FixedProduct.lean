module

public import LiebMasterReductionLean.FixedForm

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
namespace Form
def spread (x y : Form) : ℤ := (|x.c| *y.e+|y.c| *x.e+x.rad*y.rad)/unit
def product (x y : Form) : Form :=
  ⟨x.c*y.c/unit,(x.c*y.s+y.c*x.s)/unit,(x.c*y.d+y.c*x.d)/unit,spread x y+4⟩

instance : Mul Form := ⟨product⟩

def linearProduct (x y : Form) (p : Point) :=
  val x.c * y.eval p + val y.c * x.eval p - val x.c * val y.c

theorem round_part {v w u : ℝ} (h : |v-w| ≤ val 1) (hu : |u| ≤ 1) :
    |(v-w)*u| ≤ val 1 := (abs_prod hu).trans h

theorem product_rounding (x y : Form) (p : Point) :
    |(x*y).eval p - linearProduct x y p| ≤ 3*val 1 := by
  have h₁ := abs_le.mp (rounded_mul x.c y.c)
  have h₂ := abs_le.mp (round_part (rounded_cross x.c y.s y.c x.s) p.hs)
  have h₃ := abs_le.mp (round_part (rounded_cross x.c y.d y.c x.d) p.hd)
  change |(product x y).eval p - linearProduct x y p| ≤ _
  simp only [linearProduct,eval,lin,product]
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃],by linarith only [h₁,h₂,h₃]⟩

variable {p : Point} {x y : Form} {v w : ℝ}

theorem linear_error (hx : x.encloses p v) (hy : y.encloses p w) :
    |v*w - linearProduct x y p| ≤ val (spread x y)+val 1 := by
  refine le_trans ?_ (upper_sum |x.c| y.e |y.c| x.e x.rad y.rad)
  have h₁ : |val x.c*(w-y.eval p)| ≤ |val x.c| *val y.e := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have h₂ : |val y.c*(v-x.eval p)| ≤ |val y.c| *val x.e := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h₃ : |(v-val x.c)*(w-val y.c)| ≤ val x.rad * val y.rad := by
    rw [abs_mul]
    exact mul_le_mul hx.delta hy.delta (abs_nonneg _) ((abs_nonneg _).trans hx.delta)
  rw [val_abs,val_abs,linearProduct]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃],
    by linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]⟩

theorem encloses.mul (hx : x.encloses p v) (hy : y.encloses p w) :
    (x*y).encloses p (v*w) := by
  change |v*w - (x*y).eval p| ≤ val (spread x y+4)
  rw [val_add,show val 4 = 4*val 1 by simp [val]; ring]
  have h₁ := abs_le.mp (linear_error hx hy)
  have h₂ := abs_le.mp (product_rounding x y p)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Form

end Fixed
end Lieb
