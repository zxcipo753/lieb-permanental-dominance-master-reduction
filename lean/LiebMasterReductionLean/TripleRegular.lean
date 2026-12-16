module

public import LiebMasterReductionLean.TripleIdentity
public import LiebMasterReductionLean.Relabel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Three
open Real Reduction

variable {A : Square 3}
local notation "p" => A 0 1
local notation "q" => A 1 2
local notation "r" => A 2 0
local notation "X" => ‖p‖^2
local notation "Y" => ‖q‖^2
local notation "Z" => ‖r‖^2
local notation "U" => (p*q*r)

theorem unit_regular (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    Positive (fun g : Perm (Fin 3) => (if g = 1 then A.permanent else 0)-term A g) := by
  have hh := positive_outcome (lift (cycle_kernel hp hu))
  have hs : (0:ℂ) ≤ ((X+Y+Z : ℝ) : ℂ) := cast_mono (by positivity)
  have he := (Matrix.PosSemidef.smul positive_parity hs).add hh
  have ht := he.smul (inv_nonneg.mpr (by norm_num : (0:ℂ) ≤ 3))
  unfold Positive
  convert ht using 1
  ext g k
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.of_apply,smul_eq_mul]
  rw [← identity hp hu,inv_mul_cancel_left₀ (by norm_num : (3:ℂ) ≠ 0)]

theorem regular (hp : A.PosSemidef) :
    Positive (fun g : Perm (Fin 3) => (if g = 1 then A.permanent else 0)-term A g) := by
  obtain ⟨B,f,hb,hu,_,he⟩ := normalize_all hp
  have ht := Matrix.PosSemidef.smul (unit_regular hb hu)
    (cast_mono (sq_nonneg (∏ i, f i)))
  have hh (g : Perm (Fin 3)) :
      term A g = ((↑((∏ i, f i)^2 : ℝ)) : ℂ) * term B g := by
    rw [term,scaled_term (fun i => (f i:ℂ)) (fun i => (f i:ℂ)) he,
      Complex.ofReal_pow,Complex.ofReal_prod,sq]
    rfl
  unfold Positive
  convert ht using 1
  ext g k
  simp only [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,normalized_permanent he,hh,
    mul_sub,mul_ite,mul_zero]

end Three
end Lieb
