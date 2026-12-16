module

public import LiebMasterReductionLean.TopExclusion

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {J : Type} [Fintype J] [DecidableEq J] {N : Subgroup (Perm J)}

theorem upper_relabel (e : J ≃ I) (r : H ≃* N)
    (hr : ∀ g, (r g).val = e.symm.permCongr g.val) (hn : Upper N) : Upper H := by
  intro W _ _ _ σ _ A hp
  have he := range_trace σ r (A.submatrix e e)
  simp_rw [hr,term_reindex] at he
  rw [immanant,he,← perm_reindex A e]
  exact upper_all hn (hp.submatrix _) (σ.comp r.symm.toMonoidHom)

theorem Minimal.relabel (h : Minimal H) (e : J ≃ I) (r : H ≃* N)
    (hr : ∀ g, (r g).val = e.symm.permCongr g.val) : Minimal N := by
  refine ⟨fun hn => h.failure (upper_relabel e r hr hn),?_⟩
  intro K _ _ _ M hm
  rw [Fintype.card_congr e,← Fintype.card_congr r.toEquiv] at hm
  exact h.smaller _ _ hm

def relabelMap (H : Subgroup (Perm I)) (e : J ≃ I) : H →* Perm J :=
  e.symm.permCongrHom.toMonoidHom.comp H.subtype

theorem Minimal.on_letters (h : Minimal H) (e : J ≃ I) :
    ∃ N : Subgroup (Perm J), Minimal N ∧ ∃ r : H ≃* N,
      ∀ g, (r g).val = e.symm.permCongr g.val := by
  have hf : Function.Injective (relabelMap H e) :=
    e.symm.permCongr.injective.comp H.subtype_injective
  exact ⟨_,h.relabel e (rangeIso hf) (fun _ => rfl),rangeIso hf,fun _ => rfl⟩

end Reduction
end Lieb
