module

public import LiebMasterReductionLean.Alternating

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

def cycle : A4 := by
  refine ⟨swap 0 1 * swap 1 2, ?_⟩
  change Perm.sign (swap (0 : Fin 4) 1 * swap 1 2) = 1
  rw [map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide),neg_mul_neg,one_mul]

def flip : A4 := by
  refine ⟨swap 0 1 * swap 2 3, ?_⟩
  change Perm.sign (swap (0 : Fin 4) 1 * swap 2 3) = 1
  rw [map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide),neg_mul_neg,one_mul]

def turn : A4 := by
  refine ⟨swap 0 2 * swap 1 3, ?_⟩
  change Perm.sign (swap (0 : Fin 4) 2 * swap 1 3) = 1
  rw [map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide),neg_mul_neg,one_mul]

def cross : A4 := by
  refine ⟨swap 0 3 * swap 1 2, ?_⟩
  change Perm.sign (swap (0 : Fin 4) 3 * swap 1 2) = 1
  rw [map_mul,Perm.sign_swap (by decide),Perm.sign_swap (by decide),neg_mul_neg,one_mul]

def member (p : Fin 3 × Fin 4) : A4 :=
  ![1,cycle,cycle*cycle] p.1 * ![1,flip,turn,cross] p.2

def table (p : Fin 3 × Fin 4) : Fin 4 × Fin 4 :=
  ![![(0,1),(1,0),(2,3),(3,2)],
    ![(1,2),(2,1),(0,3),(3,0)],
    ![(2,0),(0,2),(1,3),(3,1)]] p.1 p.2

theorem member_table (p : Fin 3 × Fin 4) :
    ((member p).val 0,(member p).val 1) = table p := by
  rcases p with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

set_option maxRecDepth 2048 in
theorem member_bijective : Function.Bijective member := by
  have ht : ∀ i j, table i = table j → i = j := by decide
  have h : Function.Injective member := by
    intro i j e
    apply ht
    rw [← member_table,← member_table,e]
  refine (Fintype.bijective_iff_injective_and_card member).mpr ⟨h,?_⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,alternatingGroup.card_of_card_eq_four]
  all_goals simp

theorem sum_A4 (f : A4 → ℂ) : ∑ g, f g = ∑ i : Fin 3, ∑ j : Fin 4, f (member (i,j)) := by
  rw [← Fintype.sum_prod_type' (fun i j => f (member (i,j)))]
  exact (Equiv.sum_comp (Equiv.ofBijective member member_bijective) f).symm

theorem group_relations :
    cycle * cycle * cycle = 1 ∧ cycle * flip = cross * cycle ∧
    cycle * cross = turn * cycle ∧ flip * turn = cross :=
  by refine ⟨?_,?_,?_,?_⟩ <;> apply Subtype.ext <;> ext i <;> fin_cases i <;> rfl

theorem three_values (χ : A4 →* ℂ) :
    χ flip = 1 ∧ χ turn = 1 ∧ χ cross = 1 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := group_relations
  have hn := (Group.isUnit cycle).map χ |>.ne_zero
  have h (a b : A4) (e : cycle * a = b * cycle) : χ a = χ b := by
    apply mul_left_cancel₀ hn
    rw [← map_mul,e,map_mul,mul_comm]
  have hf := h _ _ h₁
  have ht := h _ _ h₂
  have he := congrArg χ h₃
  rw [map_mul,hf] at he
  have hn' := (Group.isUnit cross).map χ |>.ne_zero
  have e := mul_left_cancel₀ hn' (he.trans (mul_one _).symm)
  exact ⟨hf.trans (ht.trans e), e, ht.trans e⟩

theorem root_eq {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    χ cycle ^ 2 + χ cycle + 1 = 0 := by
  have h : χ cycle ≠ 1 := by
    intro h
    apply hn
    ext g
    obtain ⟨⟨i,j⟩,rfl⟩ := member_bijective.2 g
    obtain ⟨he,hf,hg⟩ := three_values χ
    fin_cases i <;> fin_cases j <;> norm_num [member, map_mul,h,he,hf,hg]
  have hh := congrArg χ group_relations.1
  rw [map_mul,map_mul,map_one] at hh
  apply (mul_eq_zero.mp (show (χ cycle-1)*(χ cycle^2+χ cycle+1)=0 by
    linear_combination hh)).resolve_left
  exact sub_ne_zero.mpr h

end Quartet
end Lieb
