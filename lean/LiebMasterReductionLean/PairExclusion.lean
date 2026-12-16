module

public import LiebMasterReductionLean.PairFrame
public import LiebMasterReductionLean.PairCode

/-! No alternating top supported on an orbit of pairs in a least failure. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
open PairTransport
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {b : ℕ} {i : I} {u : orbit H i ≃ Fin b × Fin 2} {p : H →* Perm (Fin b)}

def outside (H : Subgroup (Perm I)) (i : I) :=
  action H (orbit H i)ᶜ (fun g k => not_congr (orbit_invariant H i g k))

theorem sign_inj_two {x y : Perm (Fin 2)} (he : Perm.sign x = Perm.sign y) : x = y :=
  mul_inv_eq_one.mp (Components.binary_even (x * y⁻¹)
    (by rw [map_mul,map_inv,he,mul_inv_cancel]))

theorem Minimal.pair_obstruction (hm : Minimal H) (hs : SignedBlocks) (hb : 5 ≤ b)
    (hp : ∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1)
    : ∃ s : H → SignCode.Bits b, Signs p s ∧
      (∀ g h, p g = p h → s g = s h → orbitAction H i g = orbitAction H i h) ∧
      (¬ ∃ (v : SignCode.Bits b) (f : H →* ℤˣ), ∀ g j, f g = v (p g j) * s g j * v j) ∧
      ¬ (∀ v : SignCode.Bits b, (∏ j, v j) = 1 →
        ∃ g ∈ (outside H i).ker, p g = 1 ∧ s g = v) := by
  have : NeZero b := ⟨by omega⟩
  let q := outside H i
  let w := u.permCongrHom.toMonoidHom.comp (orbitAction H i)
  choose τ hτ using fun g : H => shear (w g) (p g) (fun j k => by
    change (u.permCongr (orbitAction H i g) (j,k)).1 = _
    rw [Equiv.permCongr_apply,hp,u.apply_symm_apply])
  let s (g : H) : SignCode.Bits b := fun j => Perm.sign (τ g j)
  have ht : Signs p s := by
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
  refine ⟨s,ht,?_,?_,?_⟩
  · intro g h he hv
    have heq : τ g = τ h := funext fun j => sign_inj_two (congrFun hv j)
    apply u.permCongr.injective
    change w g = w h
    rw [hτ,hτ,he,heq]
  · rintro ⟨v,f,hf⟩
    let a := u.symm (0,0)
    have hw (g : H) : u (orbitAction H i g a) = (p g 0,τ g 0 0) := by
      exact DFunLike.congr_fun (hτ g) (0,0)
    have hk : f.ker = ⊤ := by
      apply hm.normal_over_stabilizer a.val
      intro g hg
      have he : orbitAction H i g a = a := Subtype.ext (mem_stabilizer_iff.mp hg)
      have h := hw g
      rw [he,show u a = (0,0) from u.apply_symm_apply _] at h
      have h0 : p g 0 = 0 := congrArg Prod.fst h.symm
      have h1 : τ g 0 0 = 0 := congrArg Prod.snd h.symm
      have he' : τ g 0 = 1 := by
        have hne := (τ g 0).injective.ne (by decide : (1:Fin 2) ≠ 0)
        rw [h1] at hne
        apply Perm.ext
        intro z
        fin_cases z
        · exact h1
        change τ g 0 1 = 1
        omega
      apply MonoidHom.mem_ker.mpr
      rw [hf g 0,h0,show s g 0 = 1 by unfold s; rw [he',map_one],mul_one,Int.units_mul_self]
    obtain ⟨⟨_,g,rfl⟩,hg⟩ := orbit_transitive H i a (u.symm (0,1))
    change orbitAction H i g a = _ at hg
    have h := hw g
    rw [hg,u.apply_symm_apply] at h
    have h0 : p g 0 = 0 := congrArg Prod.fst h.symm
    have h1 : τ g 0 0 = 1 := congrArg Prod.snd h.symm
    have he := MonoidHom.mem_ker.mp (show g ∈ f.ker from hk.symm ▸ Subgroup.mem_top g)
    rw [hf g 0,h0,mul_comm (v 0),mul_assoc,Int.units_mul_self,mul_one] at he
    rw [Components.binary_even _ he] at h1
    exact (by decide : (0:Fin 2) ≠ 1) h1
  intro hall
  let e := (Equiv.sumCongr u.symm (Equiv.refl ↥(orbit H i)ᶜ)).trans (Equiv.Set.sumCompl (orbit H i))
  have he (g : H) : e.symm.permCongr g.val = sumCongr (prodShear (p g) (τ g)) (q g) := by
    apply Perm.ext
    intro x
    rw [Equiv.permCongr_apply,Equiv.symm_symm]
    apply e.symm_apply_eq.mpr
    cases x with
    | inl z =>
      rw [← hτ]
      change g.val (u.symm z).val = (u.symm (u (orbitAction H i g (u.symm z)))).val
      rw [u.symm_apply_apply]
      rfl
    | inr z => rfl
  refine hm.no_supported_blocks hs (Or.inl rfl) (by omega) e p q (blocks_transitive hp 0)
    (fun g => ⟨τ g,he g⟩) ?_
  intro σ hσ
  obtain ⟨g,hg,pg,sg⟩ := hall (fun j => Perm.sign (σ j)) hσ
  have hq : q g = 1 := MonoidHom.mem_ker.mp hg
  have heq : τ g = σ := funext fun j => sign_inj_two (congrFun sg j)
  exact ⟨g,by rw [he,pg,heq,hq]⟩

theorem Minimal.no_pair_top (hm : Minimal H) (hs : SignedBlocks) (hb : 5 ≤ b)
    (hp : ∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1)
    (hc : Covers p (outside H i).ker) : False := by
  have : NeZero b := ⟨by omega⟩
  obtain ⟨s,ht,_,hf,he⟩ := hm.pair_obstruction hs hb hp
  by_cases hu : Uniform p s (outside H i).ker
  · exact hf (frame hb ht hc hu)
  exact he (all_even hb ht hc hu)

end Lieb.Reduction
