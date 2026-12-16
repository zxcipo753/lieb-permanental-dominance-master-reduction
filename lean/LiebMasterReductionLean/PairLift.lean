module
public import LiebMasterReductionLean.BinaryBase

/-! Lifting a base through a system of pairs, including on a single orbit. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
open PairTransport
variable {G I : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I]
  {b : ℕ} {p : G →* Perm (Fin b)}

omit [DecidableEq I] in
theorem pair_base {q : G →* Perm I} {u : I ≃ Fin b × Fin 2}
    (hb : 2 ≤ b) (hp : ∀ g j, (u (q g j)).1 = p g (u j).1)
    (ht : IsPreprimitive p.range (Fin b)) (ha : ¬ alternatingGroup (Fin b) ≤ p.range)
    (hc : Nat.card p.ker ^ 2 ≤ 2^b) :
    ∃ k, 4*k ≤ Fintype.card I ∧ ∃ a : Fin k → I, Determines q.range a := by
  let w := u.permCongrHom.toMonoidHom.comp q
  choose τ hτ using fun g : G => shear (w g) (p g) (fun j k => by
    change (u.permCongr (q g) (j,k)).1 = _
    rw [Equiv.permCongr_apply,hp,u.apply_symm_apply])
  let s (g : G) : SignCode.Bits b := fun j => Perm.sign (τ g j)
  have hs : Signs p s := by
    constructor
    · intro j
      have he : τ 1 j = 1 := by
        apply Perm.ext
        intro k
        exact congrArg Prod.snd (DFunLike.congr_fun ((hτ 1).symm.trans (map_one w)) (j,k))
      unfold s
      rw [he,map_one]
    intro g h j
    have he : τ (g*h) j = τ g (p h j) * τ h j := by
      apply Perm.ext
      intro k
      exact congrArg Prod.snd (DFunLike.congr_fun
        (show prodShear (p (g*h)) (τ (g*h)) = prodShear (p g) (τ g) * prodShear (p h) (τ h)
          by rw [← hτ,← hτ,← hτ,map_mul]) (j,k))
    unfold s
    rw [he,map_mul]
  obtain ⟨D,hd,hfix⟩ := Half.reconstruct hb hs ht ha hc
  let e := Fintype.equivFin ↥D
  let a (i : Fin b) := u.symm (i,0)
  refine ⟨Fintype.card ↥D,?_,fun i => a (e.symm i).val,?_⟩
  · rw [Fintype.card_congr u,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_coe]
    omega
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
  let g := y⁻¹ * x
  have h (j : Fin b) (hj : j ∈ D) : q g (a j) = a j := by
    have heq := congrFun he (e ⟨j,hj⟩)
    change q x (a (e.symm (e ⟨j,hj⟩)).val) = q y (a (e.symm (e ⟨j,hj⟩)).val) at heq
    rw [e.symm_apply_apply] at heq
    change q x (a j) = q y (a j) at heq
    unfold g
    rw [map_mul,map_inv,Perm.mul_apply,heq]
    exact (q y).symm_apply_apply _
  have test (j : Fin b) (hj : j ∈ D) : p g j = j ∧ s g j = 1 := by
    have hv : u (q g (a j)) = (p g j,τ g j 0) := DFunLike.congr_fun (hτ g) (j,0)
    rw [h j hj,show u (a j) = (j,0) from u.apply_symm_apply _] at hv
    have hz : τ g j 0 = 0 := congrArg Prod.snd hv.symm
    have htau : τ g j = 1 := by
      have hne := (τ g j).injective.ne (by decide : (1:Fin 2) ≠ 0)
      rw [hz] at hne
      apply Perm.ext
      intro z
      fin_cases z
      · exact hz
      change τ g j 1 = 1
      omega
    exact ⟨congrArg Prod.fst hv.symm,by unfold s; rw [htau,map_one]⟩
  obtain ⟨pg,sg⟩ := hfix g test
  have hw : w g = w 1 := by
    have eτ : τ g = τ 1 := funext fun j => sign_inj_two
      ((congrFun sg j).trans (hs.one j).symm)
    rw [hτ,hτ,pg,map_one,eτ]
  have eq : q g = q 1 := u.permCongr.injective hw
  unfold g at eq
  rw [map_one,map_mul,map_inv,inv_mul_eq_one] at eq
  exact Subtype.ext eq.symm

theorem Minimal.pair_kernel_bound {H : Subgroup (Perm I)} {i : I}
    {u : orbit H i ≃ Fin b × Fin 2} {r : H →* Perm (Fin b)}
    (h : Minimal H) (hb : 2 ≤ b)
    (hp : ∀ g j, (u (orbitAction H i g j)).1 = r g (u j).1)
    (ht : IsPreprimitive r.range (Fin b)) (ha : ¬ alternatingGroup (Fin b) ≤ r.range) :
    2^b < Nat.card r.ker ^ 2 := by
  by_contra! hc
  obtain ⟨_,hl,_,he⟩ := pair_base hb hp ht ha hc
  exact hl.not_gt (h.quarter_orbit_base i he)

end Lieb.Reduction
