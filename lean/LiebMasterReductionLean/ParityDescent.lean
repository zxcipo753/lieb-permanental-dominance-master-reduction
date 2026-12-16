module

public import LiebMasterReductionLean.LiftSigns

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SignCode
variable {I G : Type} [Group G] {H F : Subgroup (Perm I)} (h : H ≤ F)
  {π : F →* G} {δ : F →* ℤˣ}

theorem descend {p : H →* G} (hp : Function.Surjective p) {f : H →* ℤˣ}
    (hk : ∀ n, p n = 1 → f n = 1) : ∃ ε : G →* ℤˣ, ∀ n, ε (p n) = f n := by
  have he (m n : H) (h : p m = p n) : f m = f n := by
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    exact hk _ (by rw [map_mul,map_inv,h,mul_inv_cancel])
  obtain ⟨s,hs⟩ := hp.hasRightInverse
  let ε : G →* ℤˣ := MonoidHom.mk' (fun g => f (s g)) fun g k => by
    rw [← map_mul]
    exact he _ _ (by rw [hs,map_mul,hs,hs])
  exact ⟨ε,fun n => he _ _ (hs _)⟩

theorem full (hs : Function.Surjective (π.comp (Subgroup.inclusion h)))
    (he : ∀ k : F, π k = 1 → δ k = 1 → k.val ∈ H)
    (n : H) (hn : π (Subgroup.inclusion h n) = 1) (ht : δ (Subgroup.inclusion h n) ≠ 1) :
    H = F := by
  have ho := (Int.units_eq_one_or _).resolve_left ht
  have hk (k : F) (hp : π k = 1) : k.val ∈ H := by
    rcases Int.units_eq_one_or (δ k) with h₁|h₁
    · exact he k hp h₁
    have hm := he (k * Subgroup.inclusion h n) (by rw [map_mul,hp,hn,mul_one])
      (by rw [map_mul,ho,h₁,Int.units_mul_self])
    exact (H.mul_mem_cancel_right n.property).mp hm
  refine le_antisymm h ?_
  intro k hk'
  let u : F := ⟨k,hk'⟩
  obtain ⟨m,hm⟩ := hs (π u)
  change π (Subgroup.inclusion h m) = π u at hm
  have hh := hk (u * (Subgroup.inclusion h m)⁻¹) (by rw [map_mul,map_inv,hm,mul_inv_cancel])
  exact (H.mul_mem_cancel_right (H.inv_mem m.property)).mp hh

end SignCode
end Lieb
