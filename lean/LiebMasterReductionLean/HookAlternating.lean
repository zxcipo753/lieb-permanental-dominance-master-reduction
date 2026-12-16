module

public import LiebMasterReductionLean.HookAll

/-!
# Hook comparisons on the alternating action

Twisting by sign exchanges a determinant subset with its complement.
The hook recurrence reverses, so the two symmetric comparisons average
to a bound for the restricted character.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Hook

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} {k l : ℕ}

theorem part_twist (A : Matrix I I ℂ) (s : Finset I) :
    ∑ g : Perm I, part s g * signCast (Perm.sign g) * term A g = value A sᶜ := by
  simp only [part,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  have hd : (minor A sᶜ).det = ∑ g, signCast (Perm.sign g) * term (minor A sᶜ) g := by
    rw [← det_transpose (minor A sᶜ),det_apply']
    rfl
  rw [value,compl_compl,mul_comm,hd]
  rw [perm_rows,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have he : signCast (Perm.sign g) * signCast (Perm.sign (Barrier.join s (g,h))) =
      signCast (Perm.sign h) := by
    rw [Barrier.join,map_mul,Perm.sign_ofSubtype,Perm.sign_ofSubtype,map_mul,← mul_assoc]
    rw [← map_mul signCast,Int.units_mul_self,map_one,one_mul]
  rw [he,mul_left_comm]
  apply congrArg (signCast (Perm.sign h) * ·)
  rw [term,← Finset.prod_mul_prod_compl s]
  congr 1
  · rw [Finset.prod_subtype _ (p := fun i => i ∈ s) (fun i => Iff.rfl)]
    exact Finset.prod_congr rfl fun i _ => congrArg (A i.val) (Barrier.join_left _ i.property)
  · rw [Finset.prod_subtype _ (p := fun i => i ∈ sᶜ) (fun i => Iff.rfl)]
    exact Finset.prod_congr rfl fun i _ => congrArg (A i.val) (Barrier.join_right _ i.property)


theorem exterior_twist (A : Matrix I I ℂ) (hk : k+l = Fintype.card I) :
    ∑ g, exterior k g * signCast (Perm.sign g) * term A g =
      ∑ g, exterior l g * term A g := by
  rw [exterior_sum]
  simp only [exterior,sum_mul]
  rw [sum_comm]
  simp_rw [part_twist]
  refine sum_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) (fun _ _ => rfl)
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_compl,(mem_powersetCard.mp hs).2]; omega⟩
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_compl,(mem_powersetCard.mp hs).2]; omega⟩

theorem last_zero [Nonempty I] (A : Matrix I I ℂ) :
    ∑ g, character (Fintype.card I) g * term A g = 0 := by
  apply (mul_eq_zero.mp (show (Fintype.card I:ℂ) * _ = 0 from ?_)).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← total_eq,total,← card_univ,powersetCard_self,sum_singleton,compl_univ,sum_empty]

theorem twist [Nonempty I] (A : Matrix I I ℂ) (hk : k+l+1 = Fintype.card I) :
    ∑ g, character k g * signCast (Perm.sign g) * term A g =
      ∑ g, character l g * term A g := by
  induction k generalizing l with
  | zero =>
    have he := last_zero A
    rw [← show l+1 = Fintype.card I by omega] at he
    simp only [character,sub_mul,sum_sub_distrib,sub_eq_zero] at he
    exact (exterior_twist A (k:=0) (l:=l+1) (by omega)).trans he
  | succ k ih =>
    have hh := ih (l:=l+1) (by omega)
    simp only [character,sub_mul,sum_sub_distrib] at hh ⊢
    rw [exterior_twist A (l:=l+1) (by omega),hh,sub_sub_cancel]

theorem twist_degree [Nonempty I] (hk : k+l+1 = Fintype.card I) :
    character k (1 : Perm I) = character l (1 : Perm I) := by
  have he (g : Perm I) : term (1 : Matrix I I ℂ) g = if g = 1 then 1 else 0 := by
    by_cases hg : g = 1
    · subst g; simp [term,Matrix.one_apply]
    obtain ⟨i,hi⟩ : ∃ i, g i ≠ i := by
      by_contra! hn
      exact hg (Perm.ext hn)
    rw [ite_eq_right hg,term,prod_eq_zero (mem_univ i) (by rw [Matrix.one_apply,ite_eq_right hi.symm])]
  simpa [he] using twist (1 : Matrix I I ℂ) hk

theorem even_upper [Nonempty I] (hp : A.PosSemidef) (hk : k < Fintype.card I) :
    ∑ g : alternatingGroup I, character k g.val * term A g.val ≤
      character k (1 : Perm I) * A.permanent := by
  obtain ⟨l,hl⟩ : ∃ l, k+l+1 = Fintype.card I := ⟨Fintype.card I - (k+1),by omega⟩
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℂ) < 2)).mp
  rw [two_mul (character _ _ * _)]
  have hh := all_upper hp l
  rw [← twist_degree hl,← twist A hl] at hh
  refine le_trans (le_of_eq ?_) (add_le_add (all_upper hp k) hh)
  rw [← sum_subtype (univ.filter (· ∈ alternatingGroup I))
    (by intro g; simp : ∀ g, g ∈ univ.filter (· ∈ alternatingGroup I) ↔ g ∈ alternatingGroup I)
    (fun g => character k g * term A g),sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rcases Int.units_eq_one_or (Perm.sign g) with h|h
  · rw [ite_eq_left (show g ∈ alternatingGroup I from h),h,map_one,mul_one,two_mul]
  · have hn : g ∉ alternatingGroup I := by change Perm.sign g ≠ 1; rw [h]; decide
    rw [ite_eq_right hn,h]
    simp [signCast]

theorem giant [Nontrivial I] {H : Subgroup (Perm I)} (ha : alternatingGroup I ≤ H)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ H V} (hi : ρ.IsIrreducible)
    (hp : A.PosSemidef) (hk : k < Fintype.card I)
    (hc : ∀ g, ρ.character g = character k g.val) :
    immanant ρ.character A ≤ A.permanent := by
  rcases giant_dichotomy ha with rfl|rfl
  · rw [immanant,inv_mul_le_iff₀ (Inertia.degree_pos ρ hi)]
    simp_rw [hc]
    convert even_upper hp hk using 1
    congr 5
    exact Subsingleton.elim _ _
  exact all_symmetric hi hp hc

end Lieb.Reduction.Hook
