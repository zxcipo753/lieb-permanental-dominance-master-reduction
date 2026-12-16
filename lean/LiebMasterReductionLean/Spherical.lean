module

public import LiebMasterReductionLean.CutCosets

/-!
# Averaging over a subgroup and over conjugacy classes
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset Module
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Crossing

variable {G K : Type} [Group G] [Group K] [Fintype G] [Fintype K]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (p : K →* G)

def spherical (g : G) := ∑ k, ρ.character (p k * g)

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem invariant (a b : K) (g : G) :
    spherical ρ p (p a * g * p b) = spherical ρ p g := by
  apply Fintype.sum_equiv ((Equiv.mulRight a).trans (Equiv.mulLeft b))
  intro k
  change ρ.character (p k * (p a * g * p b)) = ρ.character (p (b * (k*a)) * g)
  rw [← mul_assoc,Representation.char_mul_comm,map_mul,map_mul]
  simp only [mul_assoc]

theorem spherical_pos : Positive (spherical ρ p) := by
  have hh := sum_fibres_psd ((character_facts ρ).1.submatrix
    (fun z : G × K => p z.2 * z.1))
  have hc : (Fintype.card K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (i j : G) (u : K) :
      ∑ v : K, ρ.character (p v * j * (p u * i)⁻¹) = spherical ρ p (j*i⁻¹) := by
    apply Fintype.sum_equiv (Equiv.mulLeft u⁻¹)
    intro v
    change _ = ρ.character (p (u⁻¹*v) * (j*i⁻¹))
    rw [_root_.mul_inv_rev,← mul_assoc,Representation.char_mul_comm,map_mul,map_inv]
    simp only [mul_assoc]
  simp only [submatrix_apply,of_apply,he,sum_const,card_univ,nsmul_eq_mul] at hh
  have h := hh.smul (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℂ) (Fintype.card K)))
  unfold Positive
  convert h using 1
  ext i j
  simp only [Matrix.smul_apply,of_apply,smul_eq_mul,inv_mul_cancel_left₀ hc]

theorem spherical_average (hi : ρ.IsIrreducible) (g : G) :
    ∑ u : G, spherical ρ p (u⁻¹ * g * u) =
      (Fintype.card G : ℂ) * spherical ρ p 1 * (ρ.character 1)⁻¹ * ρ.character g := by
  have he := Inertia.average_character ρ hi (∑ k, ρ (p k)) g
  simpa only [spherical,Representation.character,sum_mul,map_sum,mul_one,map_mul ρ] using he

theorem average_bound (hi : ρ.IsIrreducible) (hn : spherical ρ p 1 ≠ 0)
    (t : G → ℂ) (P : ℂ) (hh : ∀ u : G, ∑ g, spherical ρ p (u⁻¹ * g * u) * t g ≤
      spherical ρ p 1 * P) :
    (ρ.character 1)⁻¹ * ∑ g, ρ.character g * t g ≤ P := by
  have h₀ : 0 ≤ spherical ρ p 1 := by
    simpa only [of_apply,mul_inv_cancel] using
      (spherical_pos ρ p).diag_nonneg (i:=1)
  have hp : (0:ℂ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have h := sum_le_sum (s:=univ) fun u _ => hh u
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at h
  simp only [← sum_mul,spherical_average ρ p hi] at h
  apply (mul_le_mul_iff_right₀ (mul_pos hp (lt_of_le_of_ne h₀ (Ne.symm hn)))).mp
  simpa only [mul_assoc,mul_sum] using h

end Lieb.Reduction.Crossing
