module

public import LiebMasterReductionLean.TripleRegular

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem vector_three {A : Matrix I I ℂ} (hp : A.PosSemidef) (T : Subgroup (Perm I))
    (hc : Fintype.card I ≤ 3) : VectorAt T A := by
  rcases hc.eq_or_lt with h|h
  · let e := (Fintype.equivFinOfCardEq h).symm
    have ht := Positive.pull (Three.regular (hp.submatrix e)) (relabelMap T e)
    have he (g : T) : relabelMap T e g = 1 ↔ g = 1 := by
      rw [← map_one (relabelMap T e)]
      exact (e.symm.permCongr.injective.comp T.subtype_injective).eq_iff
    have hh (g : T) : term (A.submatrix e e) (relabelMap T e g) = term A g.val :=
      term_reindex _ _ _
    simpa only [he,hh,perm_reindex,VectorAt] using ht
  exact vector_tiny hp T (by omega)

theorem of_vector (ρ : Representation ℂ H V) {A : Matrix I I ℂ}
    (hp : A.PosSemidef) (hv : VectorAt H A) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  have hh : Positive ρ.character := (character_facts ρ).1
  have he := (hh.product hv).total
  simp only [mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,sub_nonneg] at he
  refine ⟨immanant_nonneg ρ hp,?_⟩
  by_cases h : ρ.character 1 = 0
  · rw [immanant,h,_root_.inv_zero,zero_mul]
    exact permanent_nonneg hp
  have hc : 0 ≤ (ρ.character 1)⁻¹ := by
    rw [Representation.char_one]; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left he hc).trans_eq (inv_mul_cancel_left₀ h _)

theorem dominance_three (ρ : Representation ℂ H V) {A : Matrix I I ℂ}
    (hp : A.PosSemidef) (hc : Fintype.card I ≤ 3) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent :=
  of_vector ρ hp (vector_three hp H hc)

theorem Minimal.set_four (h : Minimal H) (s : Set I) (hn : s.Nonempty)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) : 4 ≤ Fintype.card s := by
  by_contra! he
  exact h.no_vector_set s hn hs (fun _ hp => vector_three hp _ (by omega))

end Reduction
end Lieb
