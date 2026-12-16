module

public import LiebMasterReductionLean.DimerStar

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}
variable {I : Type} [DecidableEq I] {S : Finset I} {F : I → Weight d}

variable {i : I}

def Grows (F : I → Weight d) := ∀ i, Below 1 (F i)
def Highlights (F : I → Weight d) (B : I → Square d) :=
  ∀ i, B i = 0 ∨ Capped (B i) ∧ F i = site (B i)

theorem affine_grows (h : Capped M) : Below 1 (site M) := by
  refine ⟨Cone.one,site_cone h,fun H hh => ?_⟩
  rw [one_mul,site_expected h.psd hh]
  exact le_add_of_nonneg_right (price_nonneg h.psd hh)

omit [DecidableEq I] in
theorem Grows.product (h : Grows F) (S : Finset I) :
    Below 1 (∏ i ∈ S, F i) := by
  simpa only [Finset.prod_const_one] using Below.prod S
    (F:=fun _ => (1 : Weight d)) (fun i _ => h i)

omit [DecidableEq I] in
theorem Grows.pos (h : Grows F) (S : Finset I) : 0 < partition F S :=
  zero_lt_one.trans_le ((Mean.const 1).value.symm.le.trans (h.product S).integral)

theorem Grows.erase (h : Grows F) (hi : i ∈ S) :
    partition F (S.erase i) ≤ partition F S := by
  have ht := (h i).test _ (h.product (S.erase i)).high
  rw [one_mul,Finset.mul_prod_erase _ _ hi] at ht
  exact ht

theorem Grows.part (h : Grows F) (i : I) (S : Finset I) :
    partition F (S.erase i) ≤ partition F S := by
  by_cases hi : i ∈ S
  · exact h.erase hi
  rw [Finset.erase_eq_of_notMem hi]

theorem product_update (F : I → Weight d) {i : I} (X : Weight d) (hi : i ∈ S) :
    (∏ j ∈ S, Function.update F i X j) = X * ∏ j ∈ S.erase i, F j := by
  rw [← Finset.mul_prod_erase S _ hi,Function.update_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj =>
    Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)

theorem absent_update (F : I → Weight d) {i : I} (X : Weight d) (hi : i ∉ S) :
    partition (Function.update F i X) S = partition F S := by
  refine congrArg expected (Finset.prod_congr rfl fun j hj => ?_)
  exact Function.update_of_ne (by rintro rfl;contradiction) _ _

end Low
end Lieb
