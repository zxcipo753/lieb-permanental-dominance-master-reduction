module

public import LiebMasterReductionLean.Pairing
public import Mathlib.GroupTheory.GroupAction.Primitive

/-! A block in a transitive action gives an explicit labeling by packets. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction

variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} [IsPretransitive H I]

theorem block_label {B : Set I} (hB : IsBlock H B) (hn : B.Nonempty)
    {a b : ℕ} (ha : B.ncard = a) (hb : (orbit H B).ncard = b) :
    ∃ e : I ≃ Fin b × Fin a, ∀ g : H, e.permCongr g.val ∈ wreath a b := by
  have : NeZero a := ⟨(ha ▸ (Set.ncard_pos (Set.toFinite B)).mpr hn : 0 < a).ne'⟩
  let p := (Fintype.equivFinOfCardEq (show Fintype.card B = a by
    rw [Set.fintypeCard_eq_ncard, ha])).symm
  let t := (Fintype.equivFinOfCardEq (show Fintype.card (orbit H B) = b by
    rw [Set.fintypeCard_eq_ncard, hb])).symm
  choose s hs using fun i => mem_orbit_iff.mp (t i).property
  let f (x : Fin b × Fin a) : I := s x.1 • (p x.2).val
  have hm (x : Fin b × Fin a) : f x ∈ s x.1 • B := ⟨_,(p x.2).property,rfl⟩
  have ht {i j} (he : s i • B = s j • B) : i = j :=
    t.injective (Subtype.ext ((hs i).symm.trans (he.trans (hs j))))
  have hi : Function.Injective f := by
    rintro ⟨i,r⟩ ⟨j,u⟩ he
    have hij : i = j := ht (hB.smul_eq_smul_of_nonempty
      ⟨f (i,r),hm (i,r),he.symm ▸ hm (j,u)⟩)
    subst j
    exact Prod.ext rfl (p.injective (Subtype.ext ((s i).val.injective he)))
  have hc := hB.ncard_block_mul_ncard_orbit_eq hn
  rw [ha,hb,Nat.card_eq_fintype_card] at hc
  let v := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simp [mul_comm b a,hc]⟩)
  refine ⟨v.symm,fun g => (mem_wreath _).mpr ?_⟩
  let w := v.symm.permCongr g.val
  have hw (x : Fin b × Fin a) : s (w x).1 • B = g • (s x.1 • B) := by
    rw [← mul_smul]
    have hx : f (w x) = g • f x := v.apply_symm_apply _
    exact hB.smul_eq_smul_of_nonempty ⟨f (w x),hm _,_,(p x.2).property,
      (mul_smul g (s x.1) (p x.2).val).trans hx.symm⟩
  intro x y
  change (w x).1 = (w y).1 ↔ x.1 = y.1
  constructor
  · intro h
    apply ht
    apply (MulAction.injective g)
    change g • (s x.1 • B) = g • (s y.1 • B)
    rw [← hw x,← hw y,h]
  intro h
  apply ht
  rw [hw,hw,h]

end Lieb.Reduction
