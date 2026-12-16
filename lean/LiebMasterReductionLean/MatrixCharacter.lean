module

public import LiebMasterReductionLean.FiveCaseBasic
public import LiebMasterReductionLean.CharacterProjection

/-!
# Transfer of matrix-character comparisons to abstract representations

In any basis, the matrix trace is the character and the character
orthogonality relation gives the exact norm criterion. The imaginary
parts on both sides vanish by positivity in the complex order.
-/

@[expose] public section
noncomputable section
open Matrix Module Equiv Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {G : Type} [Group G] [Fintype G]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem matrix_model {ρ : Representation ℂ G V} (hi : ρ.IsIrreducible) :
    ∃ τ : G →* Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ,
      LiebSubgroup.repChar τ = ρ.character ∧ LiebSubgroup.IsIrredMatrixRep τ := by
  let b := finBasis ℂ V
  let τ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  have he : LiebSubgroup.repChar τ = ρ.character := by
    funext g
    rw [Representation.character,LinearMap.trace_eq_matrix_trace ℂ b]
    rfl
  refine ⟨τ,he,?_⟩
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hc
  have hh := Representation.char_orthonormal ρ ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩,inv_mul_eq_iff_eq_mul₀ hc,mul_one,
    Nat.card_eq_fintype_card] at hh
  unfold LiebSubgroup.IsIrredMatrixRep
  rw [he,← Complex.ofReal_inj,Complex.ofReal_sum,Complex.ofReal_natCast,← hh]
  refine sum_congr rfl fun g _ => ?_
  have ht := (character_facts ρ).1.isHermitian.apply g 1
  simp only [of_apply,inv_one,mul_one,one_mul,Complex.star_def] at ht
  rw [← Complex.mul_conj,ht]

theorem upper_of_matrix {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (hb : ∀ {d : ℕ} (τ : H →* Square d), LiebSubgroup.IsIrredMatrixRep τ →
      ∀ {A : Square n}, A.PosSemidef →
        (LiebSubgroup.immanant H (LiebSubgroup.repChar τ) A).re ≤
          (d : ℝ) * (LiebSubgroup.permanent A).re) : Upper H := by
  intro W _ _ _ σ hi A hp
  obtain ⟨τ,he,ht⟩ := matrix_model hi
  have hh := hb τ ht hp
  rw [he,show LiebSubgroup.permanent A = A.permanent from (perm_rows A).symm] at hh
  have hd := Inertia.degree_pos σ hi
  have h₀ := mul_nonneg hd.le (immanant_nonneg σ hp)
  rw [immanant,mul_inv_cancel_left₀ hd.ne'] at h₀
  rw [immanant,inv_mul_le_iff₀ hd,Complex.le_def]
  refine ⟨?_,(Complex.nonneg_iff.mp h₀).2.symm.trans
    (Complex.nonneg_iff.mp (mul_nonneg hd.le (permanent_nonneg hp))).2⟩
  rw [Representation.char_one,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero]
  exact hh

end Lieb.Reduction
