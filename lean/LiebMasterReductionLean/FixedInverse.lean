module

public import LiebMasterReductionLean.FixedProduct

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
namespace Form
def widen (x : Form) (r : ℤ) : Form := {x with e:=x.e+r}
def mag (x : Form) : ℤ := |x.c|+x.rad

def reciprocal (x : Form) : Form :=
  let q := pt (unit^2/x.c)
  let y := pt unit - q*x
  (q + q*y).widen (y.mag^2/x.lo + 1)

theorem upper_square (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val a ^2 / val b ≤ val (a^2/b+1) := by
  have h := (div_bounds (a^2) hb).2
  have hu := unit_pos
  have h' : (0:ℝ) < b := by exact_mod_cast hb
  rw [val,val,val,div_pow,div_div_div_comm,show (unit:ℝ)^2/unit = unit by
    field_simp]
  push_cast at h ⊢
  exact div_le_div_of_nonneg_right h hu.le

variable {p : Point} {x : Form} {v w : ℝ} {r : ℤ}

theorem encloses.widen (hx : x.encloses p v) (h : |w-v| ≤ val r) :
    (x.widen r).encloses p w := by
  change |w-x.eval p| ≤ val (x.e+r)
  rw [val_add]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hx,abs_le.mp h],
    by linarith only [abs_le.mp hx,abs_le.mp h]⟩

theorem encloses.mag (hx : x.encloses p v) : |v| ≤ val x.mag := by
  rw [Form.mag,val_add,val_abs]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hx.delta,neg_le_abs (val x.c)],
    by linarith only [abs_le.mp hx.delta,le_abs_self (val x.c)]⟩

theorem encloses.inv (hx : x.encloses p v) (hl : 0 < x.lo) :
    x.reciprocal.encloses p v⁻¹ := by
  let q := unit^2/x.c
  have hq := const p q
  have he := (const p unit).sub (hq.mul hx)
  rw [val_unit] at he
  have hp := val_pos.mpr hl
  have hv := hp.trans_le hx.bounds.1
  refine (hq.add (hq.mul he)).widen ?_
  rw [show v⁻¹ - (val q + val q * (1-val q*v)) = (1-val q*v)^2/v by field_simp; ring,
    abs_of_nonneg (by positivity)]
  refine le_trans ?_ (upper_square _ hl)
  rw [← sq_abs (1-val q*v)]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he.mag 2) hv.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hp hx.bounds.1)

end Form

end Fixed
end Lieb
