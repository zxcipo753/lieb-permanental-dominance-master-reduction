module

public import LiebMasterReductionLean.SchurAverage

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

variable {L : Type} [Group L]
def onImage (P : End ℂ V) (f : L →* G)
    (hc : ∀ n, P * ρ (f n) = ρ (f n) * P) : Representation ℂ L P.range :=
  (Representation.subrepresentation (ρ.comp f) P.range (by
    intro n y hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨ρ (f n) x,LinearMap.congr_fun (hc n) x⟩))

theorem image_trace (P : End ℂ V) (he : P * P = P) (f : L →* G)
    (hc : ∀ n, P * ρ (f n) = ρ (f n) * P) (n : L) :
    LinearMap.trace ℂ V (P * ρ (f n)) = (onImage ρ P f hc).character n := by
  have ht : P.rangeRestrict ∘ₗ ρ (f n) ∘ₗ P.range.subtype = onImage ρ P f hc n := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change P (ρ (f n) (P x)) = ρ (f n) (P x)
    have hh : P (P x) = P x := LinearMap.congr_fun he x
    rw [show P (ρ (f n) (P x)) = ρ (f n) (P (P x)) from
      LinearMap.congr_fun (hc n) (P x),hh]
  rw [Representation.character,← ht,← LinearMap.trace_comp_comm']
  rw [LinearMap.trace_mul_comm]
  rfl

theorem image_rank (P : End ℂ V) (he : P * P = P) (f : L →* G)
    (hc : ∀ n, P * ρ (f n) = ρ (f n) * P) :
    LinearMap.trace ℂ V P = (finrank ℂ P.range : ℂ) := by
  have hh := image_trace ρ P he f hc 1
  rwa [Representation.char_one,map_one,map_one,mul_one] at hh

omit [FiniteDimensional ℂ V] in
theorem outside_zero {P : End ℂ V} (he : P * P = P) {g : G}
    (hz : P * ρ g * P = 0) : LinearMap.trace ℂ V (P * ρ g) = 0 := by
  have hh := congrArg (LinearMap.trace ℂ V) hz
  rwa [LinearMap.trace_mul_comm,← mul_assoc,he,map_zero] at hh

end Inertia
end Lieb
