module

public import LiebMasterReductionLean.SupportedExclusion

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SignCode

theorem alternating_movers {b : ℕ} {G : Type} [Group G] {t : G →* Perm (Fin b)}
    (hb : 4 ≤ b) (h : alternatingGroup (Fin b) ≤ t.range) : Movers t := by
  intro i j hij
  have h₂ : ({i,j} : Finset (Fin b)).card ≤ 2 :=
    (Finset.card_insert_le i {j}).trans (by simp)
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (t:=Finset.univ)
    (h₂.trans_lt (by simp; omega))
  have h₃ : ({k,i,j} : Finset (Fin b)).card ≤ 3 :=
    (Finset.card_insert_le k {i,j}).trans (Nat.succ_le_succ h₂)
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (t:=Finset.univ)
    (h₃.trans_lt (by simp; omega))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk hl
  have hs : swap i j * swap j k ∈ alternatingGroup (Fin b) := by
    change Perm.sign (swap i j * swap j k) = 1
    rw [map_mul,Perm.sign_swap hij,Perm.sign_swap (Ne.symm hk.2),neg_mul_neg,one_mul]
  obtain ⟨g,hg⟩ := h hs
  refine ⟨l,g,?_,?_⟩
  · rw [hg,Perm.mul_apply,swap_apply_of_ne_of_ne hij (Ne.symm hk.1),swap_apply_left]
  rw [hg,Perm.mul_apply,swap_apply_of_ne_of_ne hl.2.2 hl.1,
    swap_apply_of_ne_of_ne hl.2.1 hl.2.2]

end SignCode

namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

variable {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)

variable [Fintype J] [DecidableEq J]

theorem exclude_alt (hb : SignedBlocks) (hm : Minimal H)
    (hb' : 4 ≤ b) (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (ht : alternatingGroup (Fin b) ≤ c.top.range) (ha : a = 3 ∨ a = 4) : False := by
  have : NeZero b := ⟨by omega⟩
  exact c.exclude_larger h hb hm (by omega) hs he (alternating_movers hb' ht) ha

end Components
end Lieb
