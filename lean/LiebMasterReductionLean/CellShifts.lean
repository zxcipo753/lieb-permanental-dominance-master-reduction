module

public import LiebMasterReductionLean.CellFour

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Cell
variable {a : ℕ}

def shifts (d : Model a) : Subgroup (Perm (Fin a)) where
  carrier := {x | shift x}
  one_mem' := ⟨map_one _,one_mul _⟩
  mul_mem' := by
    intro x y hx hy
    have e := d.abelian x y hx hy
    change shift x at hx
    change shift y at hy
    refine ⟨by unfold even; rw [map_mul,hx.1,hy.1,one_mul],?_⟩
    rw [mul_assoc,← mul_assoc y,← e,mul_assoc x y,hy.2,mul_one,hx.2]
  inv_mem' := by
    intro x hx
    change shift x at hx
    rwa [show x⁻¹ = x from inv_eq_of_mul_eq_one_right hx.2]

instance normal (d : Model a) : (shifts d).Normal where
  conj_mem := by
    intro x hx g
    change shift x at hx
    refine ⟨?_,?_⟩
    · change Perm.sign (g*x*g⁻¹) = 1
      rw [map_mul,map_mul,hx.1,mul_one,map_inv,mul_inv_cancel]
    rw [mul_assoc,← mul_assoc g⁻¹,← mul_assoc g⁻¹,inv_mul_cancel,one_mul,
      ← mul_assoc,mul_assoc g x x,hx.2,mul_one,mul_inv_cancel]

end Cell
end Lieb
