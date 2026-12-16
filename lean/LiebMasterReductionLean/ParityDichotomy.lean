module

public import LiebMasterReductionLean.ParityDescent

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SignCode
variable {I G : Type} [Group G] {H F : Subgroup (Perm I)} (h : H ≤ F)
  {π : F →* G} {δ : F →* ℤˣ}

theorem dichotomy (hs : Function.Surjective (π.comp (Subgroup.inclusion h)))
    (he : ∀ k : F, π k = 1 → δ k = 1 → k.val ∈ H) :
    H = F ∨ ∃ ε : G →* ℤˣ, H = paritySubgroup (δ * ε.comp π) := by
  by_cases ht : H = F
  · exact Or.inl ht
  right
  obtain ⟨ε,hε⟩ := descend hs (f:=δ.comp (Subgroup.inclusion h)) fun n hn =>
    Classical.byContradiction fun ho => ht (full h hs he n hn ho)
  have hv (m : H) : ε (π (Subgroup.inclusion h m)) = δ (Subgroup.inclusion h m) := hε m
  refine ⟨ε,le_antisymm ?_ ?_⟩
  · intro k hk
    refine Subgroup.mem_map.mpr ⟨Subgroup.inclusion h ⟨k,hk⟩,?_,rfl⟩
    rw [MonoidHom.mem_ker,MonoidHom.mul_apply,MonoidHom.comp_apply,hv,Int.units_mul_self]
  intro k hk
  obtain ⟨u,hu,rfl⟩ := Subgroup.mem_map.mp hk
  rw [MonoidHom.mem_ker,MonoidHom.mul_apply,MonoidHom.comp_apply] at hu
  obtain ⟨m,hm⟩ := hs (π u)
  change π (Subgroup.inclusion h m) = π u at hm
  have hm' := hv m
  rw [hm] at hm'
  have heq := he (u * (Subgroup.inclusion h m)⁻¹)
    (by rw [map_mul,map_inv,hm,mul_inv_cancel])
    (by rw [map_mul,map_inv,← hm',Int.units_inv_eq_self]; exact hu)
  exact (H.mul_mem_cancel_right (H.inv_mem m.property)).mp heq

theorem tied_total {s : F →* ℤˣ} (g : paritySubgroup s) : s (parityInclusion s g) = 1 := by
  obtain ⟨k,hk,he⟩ := Subgroup.mem_map.mp g.property
  have ht : k = parityInclusion s g := Subtype.ext he
  exact ht ▸ (MonoidHom.mem_ker.mp hk)

end SignCode
end Lieb
