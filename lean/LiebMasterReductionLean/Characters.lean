module

public import LiebMasterReductionLean.SpecGate
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {G : Type} [Group G]

section Unitary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (π₀ : Representation ℂ G E)

theorem character_trace (g : G) :
    π₀.character g = ∑ i, inner ℂ (stdOrthonormalBasis ℂ E i)
      (π₀ g (stdOrthonormalBasis ℂ E i)) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ
    (stdOrthonormalBasis ℂ E).toBasis]
  simp only [Matrix.trace, diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

theorem unitary_character_psd
    (hu : ∀ (g : G) x y, inner ℂ (π₀ g x) (π₀ g y) = inner ℂ x y) :
    (Matrix.of fun g h : G => π₀.character (h * g⁻¹)).PosSemidef := by
  let B := stdOrthonormalBasis ℂ E
  have he : (Matrix.of fun g h : G => π₀.character (h * g⁻¹)) =
      ∑ i, Matrix.gram ℂ (fun g => π₀ g (B i)) := by
    ext g h
    rw [Matrix.of_apply, Matrix.sum_apply, Representation.char_mul_comm, character_trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℂ (B i) (π₀ (g⁻¹ * h) (B i)) =
      inner ℂ (π₀ g (B i)) (π₀ h (B i))
    rw [← hu g (B i), ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  rw [he]
  exact posSemidef_sum _ fun i _ => posSemidef_gram _ _

theorem unitary_character_bound
    (hu : ∀ (g : G) x y, inner ℂ (π₀ g x) (π₀ g y) = inner ℂ x y) (g : G) :
    ‖π₀.character g‖ ≤ (Module.finrank ℂ E : ℝ) := by
  let B := stdOrthonormalBasis ℂ E
  rw [character_trace]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => (norm_inner_le_norm (𝕜 := ℂ) (B i) (π₀ g (B i))).trans ?_
      have he : ‖π₀ g (B i)‖ = ‖B i‖ := by
        rw [@norm_eq_sqrt_re_inner ℂ _ _ _ _ (π₀ g (B i)), hu,
          ← @norm_eq_sqrt_re_inner ℂ _ _ _ _ (B i)]
      rw [he, B.orthonormal.1 i, one_mul]
    _ = _ := by simp

end Unitary

variable [Fintype G] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Sum the translates of a coordinate inner product. The identity term
makes this definite even for a representation with nontrivial kernel. -/
@[instance_reducible] def averagedCore (ρ : Representation ℂ G V) : InnerProductSpace.Core ℂ V :=
  let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    (Module.finBasis ℂ V).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm
  { inner := fun x y => ∑ g, inner ℂ (e (ρ g x)) (e (ρ g y))
    conj_inner_symm := by
      intro x y
      simp only [map_sum, inner_conj_symm]
    re_inner_nonneg := by
      intro x
      rw [RCLike.re_to_complex, Complex.re_sum]
      exact Finset.sum_nonneg fun g _ => inner_self_nonneg (𝕜 := ℂ) (x := e (ρ g x))
    add_left := by
      intro x y z
      simp only [map_add, inner_add_left, Finset.sum_add_distrib]
    smul_left := by
      intro x y r
      simp only [map_smul, inner_smul_left, Finset.mul_sum]
    definite := by
      intro x h
      have h0 := congrArg Complex.re h
      rw [Complex.re_sum, Complex.zero_re] at h0
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun (g : G) _ =>
        inner_self_nonneg (𝕜 := ℂ) (x := e (ρ g x)))).mp h0 (1 : G) (Finset.mem_univ _)
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hz }

/-- Positive definiteness and the degree bound use no irreducibility assumption. -/
theorem character_facts (ρ : Representation ℂ G V) :
    (Matrix.of fun g h : G => ρ.character (h * g⁻¹)).PosSemidef ∧
      ∀ g, ‖ρ.character g‖ ≤ (Module.finrank ℂ V : ℝ) := by
  let c := averagedCore ρ
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  have hu (g : G) (x y : V) : inner ℂ (ρ g x) (ρ g y) = inner ℂ x y := by
    let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
      (Module.finBasis ℂ V).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm
    exact (show (∑ h, inner ℂ (e (ρ h (ρ g x))) (e (ρ h (ρ g y)))) =
        ∑ h, inner ℂ (e (ρ h x)) (e (ρ h y)) from by
      simp_rw [← mul_apply_eq_comp, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulRight g) (fun h => inner ℂ (e (ρ h x)) (e (ρ h y))))
  exact ⟨unitary_character_psd ρ hu, unitary_character_bound ρ hu⟩

end Lieb
