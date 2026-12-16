module

public import LiebMasterReductionLean.Edges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I J K L D : Type}

/-- A cross-permanent. If the two lists have unequal lengths, the indexing
type of bijections is empty, hence the value is zero. -/
def mixed (A : Matrix D D ℂ) (x : I → D) (y : J → D) : ℂ :=
  ∑ᶠ g : I ≃ J, ∏ᶠ i, A (x i) (y (g i))

theorem mixed_sum [Fintype I] [Fintype (I ≃ J)]
    (A : Matrix D D ℂ) (x : I → D) (y : J → D) :
    mixed A x y = ∑ g : I ≃ J, ∏ i, A (x i) (y (g i)) :=
  by simp only [mixed, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

theorem mixed_reindex [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : Matrix D D ℂ) (x : I → D) (y : J → D) (e : K ≃ I) (f : L ≃ J) :
    mixed A (x ∘ e) (y ∘ f) = mixed A x y := by
  rw [mixed_sum, mixed_sum]
  refine Fintype.sum_equiv (Equiv.equivCongr e f) _ _ fun σ => ?_
  exact Fintype.prod_equiv e _ _ (fun i => by simp)

theorem mixed_eq [Fintype I] [DecidableEq I] (A : Matrix D D ℂ) (x y : I → D) :
    mixed A x y = (A.submatrix x y).permanent := by
  rw [mixed_sum, perm_rows]
  rfl

theorem mixed_zero [Fintype I] [Fintype J] (A : Matrix D D ℂ) (x : I → D) (y : J → D)
    (hne : Fintype.card I ≠ Fintype.card J) : mixed A x y = 0 := by
  have : IsEmpty (I ≃ J) := ⟨fun e => hne (Fintype.card_congr e)⟩
  simp [mixed_sum]

theorem mixed_star [Fintype I] [Fintype J] {A : Matrix D D ℂ} (hA : A.IsHermitian)
    (x : I → D) (y : J → D) : star (mixed A x y) = mixed A y x := by
  rw [mixed_sum, mixed_sum, star_sum]
  refine Fintype.sum_equiv (Equiv.mk Equiv.symm Equiv.symm (fun _ => rfl) (fun _ => rfl)) _ _ fun g => ?_
  rw [star_prod]
  refine Fintype.prod_equiv g _ _ fun i => ?_
  change star (A (x i) (y (g i))) = A (y (g i)) (x (g.symm (g i)))
  rw [Equiv.symm_apply_apply, hA.apply]

abbrev Assignment (I J K : Type) := Σ s : Set K, (I ≃ s) × (J ≃ (sᶜ : Set K))

def joinAssignment (p : Assignment I J K) : I ⊕ J ≃ K :=
  (Equiv.sumCongr p.2.1 p.2.2).trans (Equiv.Set.sumCompl p.1)

theorem join_range (p : Assignment I J K) :
    Set.range (fun i => joinAssignment p (Sum.inl i)) = p.1 := by
  ext k
  constructor
  · rintro ⟨i, rfl⟩
    exact (p.2.1 i).property
  · intro h
    exact ⟨p.2.1.symm ⟨k,h⟩, congrArg Subtype.val (p.2.1.apply_symm_apply ⟨k,h⟩)⟩

theorem join_bijective : Function.Bijective (joinAssignment (I:=I) (J:=J) (K:=K)) := by
  constructor
  · rintro ⟨s,e,f⟩ ⟨t,g,h⟩ he
    have hst : s = t := (join_range ⟨s,e,f⟩).symm.trans
      ((congrArg (fun a : I ⊕ J ≃ K => Set.range (fun i => a (Sum.inl i))) he).trans
        (join_range ⟨t,g,h⟩))
    subst t
    have heq : e = g := Equiv.ext fun i => Subtype.ext
      (congrArg (fun a : I ⊕ J ≃ K => a (Sum.inl i)) he)
    have hfq : f = h := Equiv.ext fun j => Subtype.ext
      (congrArg (fun a : I ⊕ J ≃ K => a (Sum.inr j)) he)
    rw [heq, hfq]
  · intro g
    let s := Set.range (fun i => g (Sum.inl i))
    let e : I ≃ s := Equiv.ofInjective _ (g.injective.comp Sum.inl_injective)
    have hc : Set.range (fun j => g (Sum.inr j)) = sᶜ := by
      ext k
      obtain ⟨u,rfl⟩ := g.surjective k
      cases u <;> simp [s, Set.mem_range]
    let f := (Equiv.ofInjective (fun j => g (Sum.inr j))
      (g.injective.comp Sum.inr_injective)).trans (Equiv.subtypeEquivRight (fun k => Set.ext_iff.mp hc k))
    exact ⟨⟨s,e,f⟩, Equiv.ext fun z => by cases z <;> rfl⟩

theorem mixed_split [Fintype I] [Fintype J] [Fintype K] (A : Matrix D D ℂ)
    (x : I → D) (y : J → D) (z : K → D) :
    mixed A (Sum.elim x y) z =
      ∑ s : Set K, mixed A x (fun i : s => z i.val) *
        mixed A y (fun i : (sᶜ : Set K) => z i.val) := by
  let e : Assignment I J K ≃ (I ⊕ J ≃ K) := Equiv.ofBijective joinAssignment join_bijective
  rw [mixed_sum, ← Equiv.sum_comp e (fun g => ∏ i, A (Sum.elim x y i) (z (g i))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, mixed_sum, mixed_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.prod_sum_type]
  rfl

end Lieb
