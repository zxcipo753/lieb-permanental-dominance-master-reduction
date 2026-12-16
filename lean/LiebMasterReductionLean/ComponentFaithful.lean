module

public import LiebMasterReductionLean.AbelianNormal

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

theorem component_equal [Nontrivial V] (hi : σ.IsIrreducible)
    (he : projection σ.character ρ = 1) {x y : G} (h : ρ x = ρ y) :
    σ x = σ y := by
  have hx := multiple ρ σ hi he 1
  have ht : 0 < finrank ℂ (σ.IntertwiningMap ρ) := by
    by_contra! hn
    rw [Representation.char_one,Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at hx
    exact (Nat.cast_ne_zero.mpr (finrank_pos_iff.mpr (inferInstance : Nontrivial V)).ne') hx
  have : Nontrivial (σ.IntertwiningMap ρ) := finrank_pos_iff.mp ht
  obtain ⟨f,hf⟩ := exists_ne (0 : σ.IntertwiningMap ρ)
  have hf' := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  apply LinearMap.ext
  intro v
  apply hf'
  rw [Representation.IntertwiningMap.isIntertwining,
    Representation.IntertwiningMap.isIntertwining,h]

theorem image_scalar [Nontrivial V] (hi : σ.IsIrreducible)
    (he : projection σ.character ρ = 1) (n : G)
    (hc : ∀ m : G, ρ (n*m) = ρ (m*n)) :
    ∃ c : ℂ, ρ n = c • (1 : End ℂ V) := by
  obtain ⟨c,h⟩ := schur σ hi (σ n) fun m => by
    rw [← map_mul,← map_mul,component_equal ρ σ hi he (hc m)]
  have ha := scalar_on_projection ρ σ h
  rw [he,mul_one] at ha
  exact ⟨c,ha⟩

end Inertia
end Lieb
