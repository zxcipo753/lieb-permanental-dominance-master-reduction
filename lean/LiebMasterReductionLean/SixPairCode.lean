module

public import LiebMasterReductionLean.FivePairCode
public import LiebMasterReductionLean.SixTopOrder
public import Mathlib.GroupTheory.GroupAction.Jordan

/-! Restrict to the stabilizer of one of six pairs. If its kernel
projects onto the even words on the other five, triangular cancellation
removes the extra bit at the fixed pair. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction.PairTransport
open SignCode

theorem double_six {T : Subgroup (Perm (Fin 6))} (ht : IsPreprimitive T (Fin 6))
    (hd : 5 ∣ Nat.card T) : IsMultiplyPretransitive T (Fin 6) 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 5 hd
  have he : orderOf g.val = 5 := (orderOf_injective T.subtype T.subtype_injective g).trans hg
  have hcy := Perm.isCycle_of_prime_order' (σ:=g.val) (by rw [he]; decide)
    (by rw [Fintype.card_fin]; omega)
  have hm : Set.ncard ((g.val.supportFinset : Set (Fin 6))ᶜ) = 0 + 1 := by
    have := Set.ncard_add_ncard_compl (g.val.supportFinset : Set (Fin 6))
    rw [Set.ncard_coe_finset,← hcy.orderOf,he,Nat.card_fin] at this
    omega
  apply ht.is_two_pretransitive hm (by rw [Nat.card_fin]; decide)
  exact Perm.isPretransitive_of_isCycle_mem hcy g.property

variable {G : Type} [Group G] {p : G →* Perm (Fin 6)} {s : G → Bits 6}

theorem no_double_pair (hs : Signs p s) (ht : IsMultiplyPretransitive p.range (Fin 6) 2)
    (hn : ¬ (∀ v : Bits 6, (∏ j, v j) = 1 → ∃ g ∈ (⊤ : Subgroup G), p g = 1 ∧ s g = v))
    {i j : Fin 6} (ij : i ≠ j) : pair i j ∉ code p s hs ⊤ := by
  intro h
  apply hn
  intro v hv
  apply generate (code p s hs ⊤) j _ hv
  intro k
  by_cases hk : k = j
  · rw [hk,pair_self]; exact Subgroup.one_mem _
  obtain ⟨⟨_,g,rfl⟩,gi,gj⟩ := is_two_pretransitive_iff.mp ht ij hk
  change p g i = k at gi
  change p g j = j at gj
  obtain ⟨w,hw,he⟩ := shuffle hs h (Subgroup.mem_top g)
  suffices w = pair k j by rwa [← this]
  funext a
  obtain ⟨x,rfl⟩ := (p g).surjective a
  rw [he,← permute (p g) i j x,gi,gj]

theorem six_uniform (hs : Signs p s) (ht : IsMultiplyPretransitive p.range (Fin 6) 2)
    (hn : ¬ (∀ v : Bits 6, (∏ j, v j) = 1 → ∃ g ∈ (⊤ : Subgroup G), p g = 1 ∧ s g = v)) :
    Uniform p s ⊤ := by
  intro g _ hg a b
  obtain ⟨i,ia,ib,_,_⟩ := spare (by decide : 5 ≤ 6) a b a b
  let S := (stabilizer (Perm (Fin 6)) i).comap p
  let e : Fin 5 ≃ {x : Fin 6 // x ≠ i} := finSuccAboveEquiv i
  let t (j : Fin 5) := (e j).val
  have it : Function.Injective t := Subtype.val_injective.comp e.injective
  have ti (j) : t j ≠ i := (e j).property
  have tv (x : Fin 6) (h : x ≠ i) : ∃ j, t j = x := by
    obtain ⟨k,hk⟩ := e.surjective ⟨x,h⟩
    exact ⟨k,congrArg Subtype.val hk⟩
  have fix (x : S) : p x.val i = i := mem_stabilizer_iff.mp x.property
  have mem (x : S) (k) : p x.val k ≠ i ↔ k ≠ i := by
    conv_lhs => rhs; rw [← fix x]
    exact not_congr (p x.val).injective.eq_iff
  let f (x : S) := e.symm.permCongr ((p x.val).subtypePerm (mem x))
  have ef (x : S) (j) : t (f x j) = p x.val (t j) := by
    unfold f t
    rw [Equiv.permCongr_apply,Equiv.apply_symm_apply]
    rfl
  let q : S →* Perm (Fin 5) :=
    { toFun := f
      map_one' := Perm.ext fun j => it (by rw [ef,Subgroup.coe_one,map_one]; rfl)
      map_mul' := fun x y => Perm.ext fun j => it (by
        rw [ef,Subgroup.coe_mul,map_mul,Perm.mul_apply,Perm.mul_apply,ef,ef]) }
  let r (x : S) (j : Fin 5) := s x.val (t j)
  have hr : Signs q r := by
    refine ⟨fun j => hs.one (t j),?_⟩
    intro x y j
    change s (x.val*y.val) (t j) = s x.val (t (f y j)) * _
    rw [hs.mul,ef]
  have hq (j k) : ∃ x, q x j = k := by
    obtain ⟨⟨_,x,rfl⟩,xi,xj⟩ := is_two_pretransitive_iff.mp ht (ti j).symm (ti k).symm
    let y : S := ⟨x,mem_stabilizer_iff.mpr xi⟩
    exact ⟨y,it ((ef y j).trans xj)⟩
  rcases five_code hr hq with hu|hl
  · let x : S := ⟨g,show p g ∈ stabilizer (Perm (Fin 6)) i by rw [hg]; exact Subgroup.one_mem _⟩
    have hx : q x = 1 := Perm.ext fun j => it ((ef x j).trans
      (show p g (t j) = t j by rw [hg]; rfl))
    obtain ⟨j,rfl⟩ := tv a ia.symm
    obtain ⟨k,rfl⟩ := tv b ib.symm
    exact hu x (Subgroup.mem_top _) hx j k
  let K := code p s hs ⊤
  have lift (j k : Fin 5) : ∃ w ∈ K, ∀ l, w (t l) = pair j k l := by
    obtain ⟨x,_,hx,he⟩ := show pair j k ∈ code q r hr ⊤ from hl
      (MonoidHom.mem_ker.mpr (pair_total j k))
    have hpx : p x.val = 1 := by
      apply Perm.ext
      intro z
      by_cases hz : z = i
      · subst z; exact fix x
      obtain ⟨l,rfl⟩ := tv z hz
      exact (ef x l).symm.trans (congrArg t (DFunLike.congr_fun hx l))
    exact ⟨s x.val,⟨x.val,Subgroup.mem_top _,hpx,rfl⟩,fun l => congrFun he l⟩
  have extra {j k : Fin 5} (jk : j ≠ k) {w : Bits 6} (hw : w ∈ K)
      (he : ∀ l, w (t l) = pair j k l) : w i = -1 := by
    apply (Int.units_eq_one_or _).resolve_left
    intro h
    apply no_double_pair hs ht hn (it.ne jk)
    suffices w = pair (t j) (t k) by rwa [← this]
    funext z
    by_cases hz : z = i
    · subst z; simp [h,pair,value,(ti j).symm,(ti k).symm]
    obtain ⟨l,rfl⟩ := tv z hz
    simp only [he,pair,Pi.mul_apply,value,it.eq_iff]
  obtain ⟨v,hv,ev⟩ := lift 0 2
  obtain ⟨w,hw,ew⟩ := lift 1 2
  have hh := extra (by decide : (0:Fin 5) ≠ 1) (K.mul_mem hv hw) (fun l => by
    rw [Pi.mul_apply,ev,ew,← Pi.mul_apply,chain])
  rw [Pi.mul_apply,extra (by decide) hv ev,extra (by decide) hw ew] at hh
  exact False.elim ((by decide : (-1 : ℤˣ) * -1 ≠ -1) hh)

end Lieb.Reduction.PairTransport
