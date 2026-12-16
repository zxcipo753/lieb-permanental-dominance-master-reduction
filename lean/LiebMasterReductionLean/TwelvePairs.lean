module

public import LiebMasterReductionLean.TenPairs
public import LiebMasterReductionLean.SixPairCode

/-! The imprimitive twelve-letter case has a primitive top of order
60 or 120 and at most one nonidentity element in the pair kernel. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
open PairTransport
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {i : I} {b : ℕ} {u : orbit H i ≃ Fin b × Fin 2} {p : H →* Perm (Fin b)}

theorem Minimal.short_pair_primitive (h : Minimal H) (hb : b < 10)
    (hp : ∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1) :
    IsPreprimitive p.range (Fin b) := by
  have : IsPretransitive p.range (Fin b) := ⟨fun x y => by
    obtain ⟨g,hg⟩ := blocks_transitive hp x y
    exact ⟨p.rangeRestrict g,hg⟩⟩
  have : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  choose r hr using (orbitAction H i).rangeRestrict_surjective
  let f : (orbit H i) →ₑ[fun x => p.rangeRestrict (r x)] Fin b :=
    { toFun := fun j => (u j).1
      map_smul' := fun g j => by
        change (u (g.val j)).1 = p (r g) (u j).1
        rw [← hp,show orbitAction H i (r g) = g.val from congrArg Subtype.val (hr g)] }
  have hf : Function.Surjective f := fun j =>
    ⟨u.symm (j,0),congrArg Prod.fst (u.apply_symm_apply (j,0))⟩
  constructor
  intro B hB
  by_contra hn
  obtain ⟨ha,_,_⟩ := block_bounds hB hn
  let C := f ⁻¹' B
  have hc : IsBlock (orbitAction H i).range C := hB.preimage f
  have hi : Function.Injective (fun z : B × Fin 2 => (⟨u.symm (z.1.val,z.2),
      show (u (u.symm (z.1.val,z.2))).1 ∈ B by rw [u.apply_symm_apply]; exact z.1.property⟩ : C)) := by
    intro x y hxy
    have he := u.symm.injective (congrArg Subtype.val hxy)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : Fin b × Fin 2 => z.2) he)
  have hl := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_fin,Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard] at hl
  have hnt : ¬ IsTrivialBlock C := by
    rintro (hs|he)
    · exact (Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < C.ncard)).not_subsingleton hs
    apply hn
    right
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := hf x
    exact (show y ∈ C from he.symm ▸ Set.mem_univ y)
  have hh := (h.all_blocks i C hc hnt).1
  obtain ⟨_,_,hm⟩ := block_bounds hc hnt
  rw [Fintype.card_congr u,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hm
  have := Nat.mul_le_mul_left C.ncard hh
  omega

def SixPairAction (H : Subgroup (Perm I)) : Prop :=
  ∃ (u : I ≃ Fin 6 × Fin 2) (p : H →* Perm (Fin 6)),
    (∀ g j, (u (g.val j)).1 = p g (u j).1) ∧
    IsPreprimitive p.range (Fin 6) ∧ ¬ alternatingGroup (Fin 6) ≤ p.range ∧
    (Nat.card p.range = 60 ∨ Nat.card p.range = 120) ∧ Nat.card p.ker ≤ 2 ∧
    (Nat.card H = 60 ∨ Nat.card H = 120 ∨ Nat.card H = 240)

theorem Minimal.six_pairs (h : Minimal H) (hs : SignedBlocks)
    (ht : ∀ x y, ∃ g : H, g.val x = y)
    {v : orbit H i ≃ Fin 6 × Fin 2} {q : H →* Perm (Fin 6)}
    (hp : ∀ g j, (v (orbitAction H i g j)).1 = q g (v j).1) :
    SixPairAction H := by
  have hpr := h.short_pair_primitive (by decide) hp
  have ha := h.pair_nongiant hs ht (by decide) hp
  have ho := six_top_order (Fintype.card_fin _) hpr ha
  have hdt := double_six hpr (by omega)
  obtain ⟨s,hsg,hinj,_,he⟩ := h.pair_obstruction hs (by decide) hp
  rw [outside_trivial ht] at he
  have hu := six_uniform hsg hdt he
  let e : I ≃ orbit H i := Equiv.ofBijective (fun j => ⟨j,mem_orbit_iff.mpr (ht i j)⟩)
    ⟨fun _ _ he => congrArg Subtype.val he,fun j => ⟨j.val,rfl⟩⟩
  have hi : Function.Injective (fun x : q.ker => s x.val 0) := by
    intro x y hxy
    have px := MonoidHom.mem_ker.mp x.property
    have py := MonoidHom.mem_ker.mp y.property
    have heq := hinj x.val y.val (px.trans py.symm) (funext fun j =>
      (hu _ (Subgroup.mem_top _) px j 0).trans
        (hxy.trans (hu _ (Subgroup.mem_top _) py 0 j)))
    exact Subtype.ext (Subtype.ext (Perm.ext fun j => congrArg Subtype.val
      (DFunLike.congr_fun heq (e j))))
  have hk := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at hk
  refine ⟨e.trans v,q,fun g j => hp g (e j),hpr,ha,ho,hk,?_⟩
  have hpos := Nat.card_pos (α:=q.ker)
  rw [← Subgroup.card_ker_mul_card_range q]
  rcases ho with h|h <;> rw [h] <;> omega

theorem Minimal.small_pair_action [Nonempty I] (h : Minimal H) (hs : SignedBlocks)
    (ht : ∀ x y, ∃ g : H, g.val x = y) (hc : Fintype.card I < 14)
    (hn : ¬ IsPreprimitive H I) : Fintype.card I = 12 ∧ SixPairAction H := by
  have h12 := (h.transitive_cutoff ht hc hn).resolve_left (fun e => hn (h.ten_primitive hs ht e))
  let i := Classical.arbitrary I
  have : IsPretransitive H I := ⟨ht⟩
  let e : I →ₑ[(orbitAction H i).rangeRestrict] (orbit H i) :=
    { toFun := fun j => ⟨j,mem_orbit_iff.mpr (ht i j)⟩
      map_smul' := fun _ _ => rfl }
  have he : Function.Bijective e :=
    ⟨fun _ _ h => congrArg Subtype.val h, fun j => ⟨j.val,rfl⟩⟩
  have hc' : Fintype.card (orbit H i) = 12 :=
    (Fintype.card_congr (Equiv.ofBijective e he)).symm.trans h12
  have hnp := mt (isPreprimitive_congr (orbitAction H i).rangeRestrict_surjective he).mpr hn
  have : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  obtain ⟨B,hB,h₂,hb⟩ := h.small_orbit_blocks i (by omega) hnp
  have htB : ¬ IsTrivialBlock B := by
    rintro (h|h)
    · exact (Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < B.ncard)).not_subsingleton h
    rw [h,Set.ncard_univ,Nat.card_eq_fintype_card,hc'] at h₂
    contradiction
  have hpart := (h.all_blocks i B hB htB).2
  rw [h₂] at hpart
  rcases hb with h5|h6
  · rw [h5] at hpart
    obtain ⟨v,q,hq,_⟩ := hpart
    exact (h.no_five_pairs hs ht hq).elim
  rw [h6] at hpart
  obtain ⟨v,q,hq,_⟩ := hpart
  exact ⟨h12,h.six_pairs hs ht hq⟩

end Lieb.Reduction
