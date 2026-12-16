module

public import LiebMasterReductionLean.FixedCharge
public import LiebMasterReductionLean.JointCoefficients

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
def depth (x : ℤ) : ℕ := 9 + (30*x/unit).toNat

def tangentLine (a t : ℤ) : Line :=
  let u := ihi a (depth a)
  let l := ilo a (depth a)
  let p := ilo t (depth t)
  let q := ihi t (depth t)
  ⟨t*((a-t)*unit^2-a*p*unit+t*q*unit-t*a*l+t^2*q)/(unit*(a-t)^2)+1,
    (a^2*u-a*t*p-(a-t)*unit^2+a*unit*q-t*unit*p)/(a-t)^2+1⟩

variable {a t : ℤ}

theorem loss_line (ha : 0 < a) (ht : 0 < t) (he : a ≠ t) :
    val t*(Laplace.K (val a) (val t)-Laplace.slope (val a) (val t)) ≤
        val (tangentLine a t).b ∧
    Laplace.slope (val a) (val t) ≤ val (tangentLine a t).m := by
  have hp := val_pos.mpr ha
  have hq := val_pos.mpr ht
  have hn : val a ≠ val t := fun h => he (le_antisymm (val_le.mp h.le) (val_le.mp h.ge))
  have hz := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  have hu := unit_pos
  have hr : (a:ℝ)-t ≠ 0 := by exact_mod_cast sub_ne_zero.mpr he
  have h₁ := ilo_le ht (depth t)
  have h₂ := le_ihi ht (depth t)
  constructor
  · refine (Laplace.intercept_upper hp hq hn (ilo_le ha (depth a)) h₁ h₂).trans
      ((le_of_eq ?_).trans (ceil_div _ (mul_pos unit_z hz)))
    unfold val
    push_cast
    field_simp
  · refine (Laplace.slope_upper hp hq hn (le_ihi ha (depth a)) h₁ h₂).trans
      ((le_of_eq ?_).trans (ceil_div _ hz))
    unfold val
    push_cast
    field_simp

end Fixed
end Lieb
