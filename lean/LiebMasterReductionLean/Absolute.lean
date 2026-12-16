module

public import LiebMasterReductionLean.Prices

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I V : Type} [Fintype I] [DecidableEq I]
    {H : Subgroup (Perm I)} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem immanant_norm_le (ρ : Representation ℂ H V) (A : Matrix I I ℂ) :
    ‖immanant ρ.character A‖ ≤ ∑ g : H, ‖term A g.val‖ := by
  unfold immanant
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [← mul_assoc, norm_mul, norm_mul, norm_inv, Representation.char_one,
    Complex.norm_natCast, mul_comm (↑(Module.finrank ℂ V) : ℝ)⁻¹]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (mul_inv_le_one_of_le₀ ((character_facts ρ).2 g) (Nat.cast_nonneg _))

theorem absolute_dominance (ρ : Representation ℂ H V)
    {A : Matrix I I ℂ} (hA : A.PosSemidef)
    (hab : ((∑ g : H, ‖term A g.val‖ : ℝ) : ℂ) ≤ A.permanent) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  have hn := immanant_nonneg ρ hA
  exact ⟨hn, (norm_cast hn).ge.trans ((cast_mono (immanant_norm_le ρ A)).trans hab)⟩

theorem subgroup_abs_le (H : Subgroup (Perm I)) (A : Matrix I I ℂ) :
    ∑ g : H, ‖term A g.val‖ ≤ (A.map (‖·‖)).permanent := by
  rw [perm_rows]
  refine Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (Finset.subset_univ _) ?_ ?_
  · intro g _
    exact le_of_eq (norm_prod _ _)
  · exact fun _ _ _ => Finset.prod_nonneg fun i _ => norm_nonneg (A i _)

/-- Nonnegative monomials suffice, even when the individual entries have phases. -/
theorem dominance_of_terms (ρ : Representation ℂ H V)
    {A : Matrix I I ℂ} (hA : A.PosSemidef) (ht : ∀ g, 0 ≤ term A g) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  apply absolute_dominance ρ hA
  refine (cast_mono (subgroup_abs_le H A)).trans (le_of_eq ?_)
  rw [perm_rows, perm_rows, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change ((∏ i, ‖A i (g i)‖ : ℝ) : ℂ) = _
  rw [← norm_prod]
  exact norm_cast (ht g)

theorem dominance_rank_one (ρ : Representation ℂ H V) (x : I → ℂ) :
    let A := vecMulVec (star x) x
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  apply dominance_of_terms ρ (posSemidef_vecMulVec_star_self x)
  intro g
  change 0 ≤ ∏ i, star (x i) * x (g i)
  rw [Finset.prod_mul_distrib, Equiv.prod_comp g x, ← star_prod]
  exact star_mul_self_nonneg _

theorem dominance_nonnegative_entries (ρ : Representation ℂ H V)
    {A : Matrix I I ℂ} (hA : A.PosSemidef) (he : ∀ i j, 0 ≤ A i j) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent :=
  dominance_of_terms ρ hA fun _ => Finset.prod_nonneg fun _ _ => he _ _

theorem dominance_diagonal (ρ : Representation ℂ H V)
    (d : I → ℂ) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ immanant ρ.character (diagonal d) ∧
      immanant ρ.character (diagonal d) ≤ (diagonal d).permanent := by
  refine dominance_nonnegative_entries ρ (PosSemidef.diagonal hd) ?_
  intro i j
  rw [diagonal_apply]
  split
  · exact hd _
  · exact le_rfl

end Lieb
