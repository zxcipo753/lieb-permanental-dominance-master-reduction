module

public import LiebMasterReductionLean.FiveCaseOrder5Sym
public import LiebMasterReductionLean.MatrixCharacter
public import LiebMasterReductionLean.OrbitRestrictions

/-!
# Character comparisons for the two giant actions of degree five
-/

@[expose] public section
noncomputable section
open Matrix Equiv
open scoped Classical ComplexOrder
namespace Lieb.Reduction

theorem upper_of_matrix_unit {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (hb : ∀ {d : ℕ} (τ : H →* Square d), LiebSubgroup.IsIrredMatrixRep τ →
      ∀ {A : Square n}, A.PosSemidef → (∀ i, A i i = 1) →
        (LiebSubgroup.immanant H (LiebSubgroup.repChar τ) A).re ≤
          (d : ℝ) * (LiebSubgroup.permanent A).re) : Upper H := by
  intro V _ _ _ ρ hi A hp
  obtain ⟨B,w,hs,hu,_,he⟩ := normalize_all hp
  apply normalized_upper he
  obtain ⟨τ,hτ,ht⟩ := matrix_model hi
  have hh := hb τ ht hs hu
  rw [hτ,show LiebSubgroup.permanent B = B.permanent from (perm_rows B).symm] at hh
  have hd := Inertia.degree_pos ρ hi
  have h₀ := mul_nonneg hd.le (immanant_nonneg ρ hs)
  rw [immanant,mul_inv_cancel_left₀ hd.ne'] at h₀
  rw [immanant,inv_mul_le_iff₀ hd,Complex.le_def]
  refine ⟨?_,(Complex.nonneg_iff.mp h₀).2.symm.trans
    (Complex.nonneg_iff.mp (mul_nonneg hd.le (permanent_nonneg hs))).2⟩
  rw [Representation.char_one,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero]
  exact hh

theorem upper_giant_five {H : Subgroup (Perm (Fin 5))}
    (ha : alternatingGroup (Fin 5) ≤ H) : Upper H := by
  rcases giant_dichotomy ha with rfl|rfl
  · exact upper_of_matrix_unit LiebSubgroup.A5Subgroup (fun τ => LiebSubgroup.A5_irred_corr τ)
  exact upper_of_matrix_unit _ (fun τ => LiebSubgroup.S5_irred_corr τ)

end Lieb.Reduction
