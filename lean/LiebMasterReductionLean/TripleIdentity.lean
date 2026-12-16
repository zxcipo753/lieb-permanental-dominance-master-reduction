module

public import LiebMasterReductionLean.TriplePermutations

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Three
open Real Reduction

variable {A : Square 3}
local notation "p" => A 0 1
local notation "q" => A 1 2
local notation "r" => A 2 0
local notation "X" => ‖p‖^2
local notation "Y" => ‖q‖^2
local notation "Z" => ‖r‖^2
local notation "U" => (p*q*r)

set_option maxHeartbeats 800000 in
theorem identity (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) (g : Perm (Fin 3)) :
    3 * ((if g = 1 then A.permanent else 0)-term A g) =
      ((X+Y+Z : ℝ) : ℂ)*parity g + outcome (laplace X Y Z U) g := by
  obtain ⟨i,rfl⟩ := enumerate.2 g
  have he := images i
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.fst (congrArg Prod.snd he)
  have h₃ := congrArg Prod.snd (congrArg Prod.snd he)
  dsimp only at h₁ h₂ h₃
  rw [cycle_perm hp hu,parity_list,term,outcome,Fin.prod_univ_succ,Fin.prod_univ_two,
    Fin.sum_univ_succ,Fin.sum_univ_two]
  simp only [list_id,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,h₁,h₂,h₃,
    Complex.ofReal_add,norm_sq_complex,laplace]
  fin_cases i <;> norm_num [hu,← hp.isHermitian.apply 1 0,← hp.isHermitian.apply 2 1,
    ← hp.isHermitian.apply 0 2] <;> ring

end Three
end Lieb
