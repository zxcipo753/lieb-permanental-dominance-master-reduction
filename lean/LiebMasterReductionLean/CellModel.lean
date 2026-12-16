module

public import LiebMasterReductionLean.TriplePermutations
public import LiebMasterReductionLean.QuartetGroup

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Cell
variable {a : ℕ}

def even (x : Perm (Fin a)) := Perm.sign x = 1

def shift (x : Perm (Fin a)) := even x ∧ x*x = 1

structure Model (a : ℕ) where
  rot : Fin 3 → Perm (Fin a)
  flip : Perm (Fin a)
  odd : Perm.sign flip = -1
  zero : rot 0 = 1
  pos : ∀ i, even (rot i)
  commute : ∀ i j, rot i * rot j = rot j * rot i
  reflect : ∀ i, flip * rot i * flip⁻¹ * (rot i)⁻¹ = rot i
  abelian : ∀ x y : Perm (Fin a), shift x → shift y → x*y = y*x
  moved : ∀ x : Perm (Fin a), shift x → ∃ y, shift y ∧ rot 1 * y * (rot 1)⁻¹ * y⁻¹ = x
  split : ∀ x : Perm (Fin a), even x → ∃ i y, shift y ∧ x = rot i * y

theorem no_shift {x : Perm (Fin 3)} (hx : shift x) : x = 1 := by
  obtain ⟨i,rfl⟩ := Three.enumerate.surjective x
  have hp := Three.parity_list i
  have h := hx.1
  unfold even at h
  rw [Three.parity,MonoidHom.comp_apply,h,map_one] at hp
  have hs : (Three.list i * Three.list i) 0 = 0 := congrArg (fun g : Perm (Fin 3) => g 0) hx.2
  fin_cases i
  · rfl
  all_goals first | (exfalso; exact absurd hs (by decide)) | norm_num at hp

def three : Model 3 where
  rot := ![1,Three.list 4,Three.list 5]
  flip := swap 0 1
  odd := Perm.sign_swap (by decide)
  zero := rfl
  pos := by
    intro i
    fin_cases i
    · exact map_one _
    · change Perm.sign (swap (0:Fin 3) 1 * swap 1 2) = 1
      rw [map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide),neg_mul_neg,one_mul]
    change Perm.sign (swap (1:Fin 3) 2 * swap 0 1) = 1
    rw [map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide),neg_mul_neg,one_mul]
  commute := by
    intro i j
    fin_cases i <;> fin_cases j <;> apply Perm.ext <;> intro k <;> fin_cases k <;> rfl
  reflect := by
    intro i
    fin_cases i <;> apply Perm.ext <;> intro k <;> fin_cases k <;> rfl
  abelian := fun x y hx _ => by rw [no_shift hx,one_mul,mul_one]
  moved := fun x hx => ⟨1,⟨map_one _,one_mul _⟩,by simp [no_shift hx]⟩
  split := by
    intro x hx
    obtain ⟨i,rfl⟩ := Three.enumerate.surjective x
    have hp := Three.parity_list i
    unfold even at hx
    rw [Three.parity,MonoidHom.comp_apply,hx,map_one] at hp
    have ht : shift (1 : Perm (Fin 3)) := ⟨map_one _,one_mul _⟩
    fin_cases i
    · exact ⟨0,1,ht,mul_one _ |>.symm⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨1,1,ht,mul_one _ |>.symm⟩
    exact ⟨2,1,ht,mul_one _ |>.symm⟩

end Cell
end Lieb
