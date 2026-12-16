module

public import LiebMasterReductionLean.Homogeneous

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
variable {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem scalar_on_projection {n : G} {c : ℂ} (hc : σ n = c • (1 : End ℂ W)) :
    ρ n * projection σ.character ρ = c • projection σ.character ρ := by
  have ht (t : G) : σ.character t⁻¹ = c * σ.character (n*t)⁻¹ := by
    have hp : σ (n*t)⁻¹ * σ n = σ t⁻¹ := by
      rw [← map_mul,_root_.mul_inv_rev,inv_mul_cancel_right]
    rw [hc,mul_smul_comm,mul_one] at hp
    change LinearMap.trace ℂ W (σ t⁻¹) = _
    rw [← hp,map_smul]
    rfl
  rw [projection,mul_smul_comm,smul_comm c]
  congr 1
  rw [element,Finset.mul_sum,Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft n)
  intro t
  change ρ n * (σ.character t⁻¹ • ρ t) = c • σ.character (n*t)⁻¹ • ρ (n*t)
  rw [mul_smul_comm,← map_mul,ht,smul_smul]

omit [FiniteDimensional ℂ V] in
theorem central_scalar (hj : σ.IsIrreducible) (he : projection σ.character ρ = 1)
    (n : G) (hn : ∀ t : G, n*t = t*n) : ∃ c : ℂ, ρ n = c • (1 : End ℂ V) := by
  obtain ⟨c,hc⟩ := schur σ hj (σ n) fun t => by rw [← map_mul,← map_mul,hn]
  have h := scalar_on_projection ρ σ hc
  rw [he,mul_one] at h
  exact ⟨c,h⟩

end Inertia
end Lieb
