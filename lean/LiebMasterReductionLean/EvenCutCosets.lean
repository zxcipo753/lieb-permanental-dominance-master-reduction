module

public import LiebMasterReductionLean.VisibleColors

/-!
# Even double cosets across a cut

A swap inside one of the four intersections of two cuts corrects
the parities of both factors without changing their product.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Crossing

variable {I J : Type} [Fintype I] [Fintype J]

def side (x : I ⊕ J) := decide (x ∈ left I J)

omit [Fintype I] [Fintype J] in
theorem swap_young {x y : I ⊕ J} (h : side x = side y) : swap x y ∈ young I J := by
  have ht : x ∈ left I J ↔ y ∈ left I J := by simpa [side] using h
  intro z
  by_cases hx : z = x
  · subst z; rw [swap_apply_left]; exact ht.symm
  by_cases hy : z = y
  · subst z; rw [swap_apply_right]; exact ht
  rw [swap_apply_of_ne_of_ne hx hy]

theorem joint_swap (hn : 5 ≤ Fintype.card (I ⊕ J)) (g : Perm (I ⊕ J)) :
    ∃ x y : I ⊕ J, x ≠ y ∧ swap x y ∈ young I J ∧ swap (g x) (g y) ∈ young I J := by
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (side i,side (g i))) (by simp only [Fintype.card_prod,Fintype.card_bool]; omega)
  exact ⟨x,y,hne,swap_young (congrArg Prod.fst he),swap_young (congrArg Prod.snd he)⟩

abbrev evenYoung (I J : Type) [Fintype I] [Fintype J] :=
  (young I J).subgroupOf (alternatingGroup (I ⊕ J))

theorem even_double (hn : 5 ≤ Fintype.card (I ⊕ J)) (g h : alternatingGroup (I ⊕ J))
    (hc : count g.val = count h.val) :
    ∃ u v : evenYoung I J, h = u.val * g * v.val := by
  obtain ⟨u,v,he⟩ := double_coset g.val h.val hc
  have hv : Perm.sign v.val = Perm.sign u.val := by
    have ht : Perm.sign h.val = 1 := h.property
    rw [he,map_mul,map_mul,show Perm.sign g.val = 1 from g.property,mul_one] at ht
    exact mul_left_cancel (ht.trans (Int.units_mul_self _).symm)
  rcases Int.units_eq_one_or (Perm.sign u.val) with hu|hu
  · exact ⟨⟨⟨u.val,hu⟩,u.property⟩,⟨⟨v.val,hv.trans hu⟩,v.property⟩,Subtype.ext he⟩
  obtain ⟨x,y,hxy,h₁,h₂⟩ := joint_swap hn g.val
  have h₃ : u.val * swap (g.val x) (g.val y) ∈ alternatingGroup (I ⊕ J) := by
    rw [Perm.mem_alternatingGroup,map_mul,Perm.sign_swap (g.val.injective.ne hxy),hu,neg_mul_neg,one_mul]
  have h₄ : swap x y * v.val ∈ alternatingGroup (I ⊕ J) := by
    rw [Perm.mem_alternatingGroup,map_mul,Perm.sign_swap hxy,hv,hu,neg_mul_neg,one_mul]
  refine ⟨⟨⟨_,h₃⟩,(young I J).mul_mem u.property h₂⟩,
    ⟨⟨_,h₄⟩,(young I J).mul_mem h₁ v.property⟩,Subtype.ext ?_⟩
  change h.val = (u.val * swap (g.val x) (g.val y))*g.val*(swap x y * v.val)
  rw [he,mul_assoc u.val (swap _ _) g.val,← mul_swap_eq_swap_mul]
  simp [mul_assoc]

omit [Fintype I] [Fintype J] in
theorem count_right (g : Perm (I ⊕ J)) {v : Perm (I ⊕ J)} (hv : v ∈ young I J) :
    count (g * v) = count g := by
  apply congrArg rightSize
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := (hv (Sum.inl i)).mpr (Set.mem_range_self _)
    exact ⟨j,congrArg g hj⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := ((young I J).inv_mem hv (Sum.inl i)).mpr (Set.mem_range_self _)
    refine ⟨j,?_⟩
    change g (v (Sum.inl j)) = g (Sum.inl i)
    rw [hj]; simp

end Lieb.Reduction.Crossing
