module

public import LiebMasterReductionLean.DiagonalStep

/-!
# Removing all available diagonal mass

If the range of a Gram matrix contains a coordinate vector, one can
subtract a positive multiple of that diagonal unit. The residual Gram
matrix kills a vector with nonzero coordinate there. Its range is contained
in the original range, so no previously removed coordinate can return.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    {H : Subgroup (Perm I)} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ H V}

def NoAxis (A : Matrix I I ℂ) (i : I) : Prop :=
  ∀ x : I → ℂ, A *ᵥ x ≠ Pi.single i 1

theorem bump_vec (i : I) (c : ℂ) (x : I → ℂ) :
    bump i c *ᵥ x = (c * x i) • (Pi.single i 1 : I → ℂ) := by
  funext j
  by_cases h : j = i <;> simp [bump,mulVec_diagonal,h]

theorem remove_axis (hp : A.PosSemidef) (i : I) (x : I → ℂ)
    (hx : A *ᵥ x = Pi.single i 1) :
    ∃ (B : Matrix I I ℂ) (c : ℂ), 0 ≤ c ∧ B.PosSemidef ∧ A = B + bump i c ∧
      NoAxis B i ∧ ∀ j, NoAxis A j → NoAxis B j := by
  have hz : x i ≠ 0 := by
    intro h
    have ht : A *ᵥ x = 0 := hp.dotProduct_mulVec_zero_iff.mp (by
      rw [hx,dotProduct_single_one,Pi.star_apply,h,star_zero])
    have := congrFun (hx.symm.trans ht) i
    simp at this
  have hx₀ : 0 ≤ x i := by
    have ht := hp.dotProduct_mulVec_nonneg x
    rw [hx,dotProduct_single_one,Pi.star_apply] at ht
    simpa [Complex.nonneg_iff,eq_comm] using ht
  let c := (x i)⁻¹
  let B := A - bump i c
  have hc : 0 ≤ c := inv_nonneg.mpr hx₀
  have hb : B.IsHermitian := hp.isHermitian.sub
    (show (bump i c).PosSemidef from posSemidef_diagonal_iff.mpr fun _ =>
      ite_nonneg hc le_rfl).isHermitian
  have he (v : I → ℂ) : B *ᵥ v = A *ᵥ (v - (c * v i) • x) := by
    rw [mulVec_sub,mulVec_smul,hx,show B = A - bump i c from rfl,sub_mulVec,bump_vec]
  have hk : B *ᵥ x = 0 := by rw [he,show c * x i = 1 from inv_mul_cancel₀ hz,one_smul,sub_self,mulVec_zero]
  have ho (v : I → ℂ) : star x ⬝ᵥ B *ᵥ v = 0 := by
    rw [← hb.star_dotProduct_mulVec_comm,hk,dotProduct_zero,star_zero]
  refine ⟨B,c,hc,PosSemidef.of_dotProduct_mulVec_nonneg hb ?_,(sub_add_cancel _ _).symm,?_,?_⟩
  · intro v
    have ht := hp.dotProduct_mulVec_nonneg (v - (c * v i) • x)
    rw [← he,star_sub,sub_dotProduct,star_smul,smul_dotProduct,ho,smul_zero,sub_zero] at ht
    exact ht
  · intro v hv
    have ht := ho v
    rw [hv,dotProduct_single_one,Pi.star_apply,star_eq_zero] at ht
    exact hz ht
  · intro j hj v hv
    rw [he] at hv
    exact hj _ hv

theorem Minimal.remove_axes (h : Minimal H) (hi : ρ.IsIrreducible)
    (hp : A.PosSemidef) (hf : ¬ immanant ρ.character A ≤ A.permanent) :
    ∃ B : Matrix I I ℂ, B.PosSemidef ∧ (∀ i, NoAxis B i) ∧
      (∀ i j, i ≠ j → B i j = A i j) ∧
      ¬ immanant ρ.character B ≤ B.permanent := by
  suffices ∀ s : Finset I, ∃ B : Matrix I I ℂ, B.PosSemidef ∧
      (∀ i ∈ s, NoAxis B i) ∧ (∀ i j, i ≠ j → B i j = A i j) ∧
      ¬ immanant ρ.character B ≤ B.permanent by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨A,hp,by simp,fun _ _ _ => rfl,hf⟩
  | @insert i s _ ih =>
    obtain ⟨B,hb,hs,hoff,hf'⟩ := ih
    by_cases hn : NoAxis B i
    · exact ⟨B,hb,by simpa using And.intro hn hs,hoff,hf'⟩
    unfold NoAxis at hn
    push Not at hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨C,c,hc,hp',he,hn',hm⟩ := remove_axis hb i x hx
    refine ⟨C,hp',?_,?_,fun ht => hf' ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hn'
      exact hm _ (hs _ hj)
    · intro j k hjk
      rw [← hoff j k hjk,he]
      simp [bump,hjk]
    rw [he]
    exact h.bump_upper hi hp' ht i hc

end Lieb.Reduction
