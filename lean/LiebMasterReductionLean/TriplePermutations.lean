module

public import LiebMasterReductionLean.TripleLift

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Three
open Real Reduction

def list : Fin 6 → Perm (Fin 3) :=
  ![1,swap 0 1,swap 1 2,swap 2 0,swap 0 1*swap 1 2,swap 1 2*swap 0 1]

theorem enumerate : Function.Bijective list := by
  apply (Fintype.bijective_iff_injective_and_card list).mpr
  refine ⟨?_,by norm_num [Fintype.card_perm,Nat.factorial]⟩
  have h : ∀ i j, (list i 0,list i 1) = (list j 0,list j 1) → i = j := by decide
  exact fun i j e => h i j (by rw [e])

theorem odd (i j : Fin 3) (h : i ≠ j) : parity (swap i j) = -1 := by
  rw [parity,MonoidHom.comp_apply,Perm.sign_swap h]
  simp [signCast]

theorem parity_list (i : Fin 6) : parity (list i) = ![(1:ℂ),-1,-1,-1,1,1] i := by
  fin_cases i
  · exact map_one _
  · exact odd _ _ (by decide)
  · exact odd _ _ (by decide)
  · exact odd _ _ (by decide)
  · change parity (swap 0 1 * swap 1 2) = 1
    rw [map_mul,odd _ _ (by decide),odd _ _ (by decide),neg_mul_neg,one_mul]
  · change parity (swap 1 2 * swap 0 1) = 1
    rw [map_mul,odd _ _ (by decide),odd _ _ (by decide),neg_mul_neg,one_mul]

theorem list_id (i : Fin 6) : list i = 1 ↔ i = 0 := (enumerate.1.eq_iff (a:=i) (b:=0))

theorem images (i : Fin 6) :
    (list i 0,list i 1,list i 2) = ![(0,1,2),(1,0,2),(0,2,1),(2,1,0),(1,2,0),(2,0,1)] i := by
  fin_cases i <;> rfl

end Three
end Lieb
