module

public import LiebMasterReductionLean.InertiaSpace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
open Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype I] [DecidableEq I] in
theorem proper_image {T : Subgroup H} (ht : T ≠ ⊤) :
    (H.subtype.comp T.subtype).range < H := by
  apply lt_of_le_not_ge
  · rintro _ ⟨g,rfl⟩
    exact g.val.property
  intro he
  apply ht
  apply top_unique
  intro g _
  obtain ⟨k,hk⟩ := he g.property
  exact (show k.val = g from Subtype.ext hk) ▸ k.property

theorem subgroup_upper [Nonempty I] (hm : Minimal H) {T : Subgroup H} (ht : T ≠ ⊤)
    (σ : Representation ℂ T V) {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    ∑ g : T, σ.character g * term A g.val.val ≤ (finrank ℂ V : ℂ) * A.permanent := by
  let q := H.subtype.comp T.subtype
  have hi : Function.Injective q := H.subtype_injective.comp T.subtype_injective
  let e := rangeIso hi
  let τ : Representation ℂ q.range V := σ.comp e.symm.toMonoidHom
  have he (N : Subgroup (Perm I)) (r : T ≃* N) :
      ∑ g : T, σ.character g * term A g.val.val =
      ∑ g : N, Representation.character (σ.comp r.symm.toMonoidHom) g *
        term A (r.symm g).val.val := by
    apply Fintype.sum_equiv r.toEquiv
    intro g
    change _ = σ.character (r.symm (r g)) * term A (r.symm (r g)).val.val
    rw [MulEquiv.symm_apply_apply]
  have hb := upper_weighted (hm.order (proper_image ht)) hp τ
  refine le_trans (le_of_eq ?_) hb
  rw [he q.range e]
  apply Finset.sum_congr rfl
  intro g _
  have hx : (e.symm g).val.val = g.val := congrArg Subtype.val (e.apply_symm_apply g)
  rw [hx]

theorem projected [Nonempty I] (hm : Minimal H) {T : Subgroup H} (ht : T ≠ ⊤)
    (ρ : Representation ℂ H V) (P : End ℂ V) (he : P*P = P)
    (hc : ∀ n : T, P * ρ n.val = ρ n.val * P)
    (hz : ∀ g : H, g ∉ T → P * ρ g * P = 0)
    {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    ∑ g : H, LinearMap.trace ℂ V (P * ρ g) * term A g.val ≤
      LinearMap.trace ℂ V P * A.permanent := by
  rw [image_rank ρ P he T.subtype hc]
  have h := subgroup_upper hm ht (onImage ρ P T.subtype hc) hp
  refine le_trans (le_of_eq ?_) h
  rw [← Finset.sum_filter_of_ne (p:=fun g => g ∈ T) (f:=fun g : H => LinearMap.trace ℂ V (P * ρ g) * term A g.val) (by
    intro g _ hg
    exact Classical.byContradiction fun hn => hg (by rw [outside_zero ρ he (hz g hn),zero_mul]))]
  rw [Finset.sum_subtype _ (p:=fun g => g ∈ T) (fun g => by simp)]
  exact Finset.sum_congr rfl fun g _ => congrArg (· * term A g.val.val)
    (image_trace ρ P he T.subtype hc g)

end Inertia
end Lieb
