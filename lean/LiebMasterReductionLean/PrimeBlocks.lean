module
public import LiebMasterReductionLean.RigidImage
public import LiebMasterReductionLean.AllBlocks

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

theorem prime_block_dvd [IsPretransitive H I] {B : Set I} (hB : IsBlock H B)
    (hn : ¬ IsTrivialBlock B) (hp : p.Prime) (hd : p ∣ Nat.card H) :
    p ≤ B.ncard ∨ p ≤ (orbit H B).ncard := by
  obtain ⟨ha,_,_⟩ := block_bounds hB hn
  let a := B.ncard
  let b := (orbit H B).ncard
  have : NeZero a := ⟨by unfold a; omega⟩
  obtain ⟨u,hu⟩ := block_label hB ((Set.ncard_pos (Set.toFinite B)).mp (by omega)) rfl rfl
  let r : H →* wreath a b := (u.permCongrHom.toMonoidHom.comp H.subtype).codRestrict _ hu
  have hr : Function.Injective r := fun x y he =>
    Subtype.ext (u.permCongr.injective (congrArg Subtype.val he))
  have hm := r.range.card_subgroup_dvd_card
  rw [← Nat.card_congr (MonoidHom.ofInjective hr).toEquiv,
    ← Nat.card_congr (wreathEquiv (a:=a) (b:=b)),Nat.card_prod,Nat.card_fun,
    Nat.card_perm,Nat.card_perm,Nat.card_fin,Nat.card_fin] at hm
  rcases hp.dvd_mul.mp (hd.trans hm) with h|h
  · exact Or.inr (hp.dvd_factorial.mp h)
  exact Or.inl (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h))

theorem long_prime_primitive [IsPretransitive H I] (hp : p.Prime)
    (hd : p ∣ Nat.card H) (hu : Nat.card I < 2*p) : IsPreprimitive H I := by
  constructor
  intro B hB
  by_contra hn
  obtain ⟨ha,hb,hm⟩ := block_bounds hB hn
  rw [← Nat.card_eq_fintype_card] at hm
  rcases prime_block_dvd hB hn hp hd with h|h
  · have := Nat.mul_le_mul h hb; omega
  have := Nat.mul_le_mul ha h; omega

omit [Fintype I] in
theorem pair_commuting {b : ℕ} (u : I ≃ Fin b × Fin 2) {g h : Perm I}
    (hg : ∀ j, (u (g j)).1 = (u j).1) (hh : ∀ j, (u (h j)).1 = (u j).1) :
    Commute g h := by
  obtain ⟨v,hv⟩ := shear (u.permCongr g) 1 (fun i j => by
    rw [Equiv.permCongr_apply,hg,u.apply_symm_apply]; rfl)
  obtain ⟨w,hw⟩ := shear (u.permCongr h) 1 (fun i j => by
    rw [Equiv.permCongr_apply,hh,u.apply_symm_apply]; rfl)
  apply u.permCongrHom.injective
  rw [map_mul,map_mul]
  change u.permCongr g * u.permCongr h = u.permCongr h * u.permCongr g
  rw [hv,hw]
  apply Perm.ext
  rintro ⟨i,j⟩
  have he : v i * w i = w i * v i := sign_inj_two (by rw [map_mul,map_mul,mul_comm])
  exact congrArg (Prod.mk i) (DFunLike.congr_fun he j)

end Lieb.Reduction
