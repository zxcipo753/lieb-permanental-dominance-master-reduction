module

public import LiebMasterReductionLean.CellModel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Cell
open Quartet

def rotation (i : Fin 3) : Perm (Fin 4) := (![1,cycle,cycle*cycle] i).val

def translation (i : Fin 4) : Perm (Fin 4) := (![1,flip,turn,cross] i).val

theorem translation_shift (j : Fin 4) : shift (translation j) := by
  refine ⟨(![1,flip,turn,cross] j).property,?_⟩
  fin_cases j <;> apply Perm.ext <;> intro k <;> fin_cases k <;> rfl

theorem four_split {x : Perm (Fin 4)} (hx : even x) :
    ∃ i j, x = rotation i * translation j := by
  obtain ⟨⟨i,j⟩,he⟩ := member_bijective.surjective ⟨x,hx⟩
  exact ⟨i,j,congrArg Subtype.val he.symm⟩

theorem four_shift {x : Perm (Fin 4)} (hx : shift x) : ∃ i, x = translation i := by
  obtain ⟨i,j,rfl⟩ := four_split hx.1
  have hs := congrArg (fun g : Perm (Fin 4) => (g 0,g 1)) hx.2
  fin_cases i
  · exact ⟨j,one_mul _⟩
  all_goals fin_cases j <;> exact absurd hs (by decide)

def four : Model 4 where
  rot := rotation
  flip := swap 0 1
  odd := Perm.sign_swap (by decide)
  zero := rfl
  pos := fun i => (![1,cycle,cycle*cycle] i).property
  commute := by
    intro i j
    fin_cases i <;> fin_cases j <;> apply Perm.ext <;> intro k <;> fin_cases k <;> rfl
  reflect := by
    intro i
    fin_cases i <;> apply Perm.ext <;> intro k <;> fin_cases k <;> rfl
  abelian := by
    intro x y hx hy
    obtain ⟨i,rfl⟩ := four_shift hx
    obtain ⟨j,rfl⟩ := four_shift hy
    fin_cases i <;> fin_cases j <;> apply Perm.ext <;> intro k <;> fin_cases k <;> rfl
  moved := by
    intro x hx
    obtain ⟨i,rfl⟩ := four_shift hx
    refine ⟨_,translation_shift (![0,3,1,2] i),?_⟩
    fin_cases i <;> apply Perm.ext <;> intro k <;> fin_cases k <;> rfl
  split := by
    intro x hx
    obtain ⟨i,j,e⟩ := four_split hx
    exact ⟨i,_,translation_shift j,e⟩

theorem model {a : ℕ} (h : a = 3 ∨ a = 4) : Nonempty (Model a) := by
  rcases h with rfl|rfl
  · exact ⟨three⟩
  exact ⟨four⟩

end Cell
end Lieb
