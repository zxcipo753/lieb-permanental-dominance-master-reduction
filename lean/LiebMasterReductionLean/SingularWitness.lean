module

public import LiebMasterReductionLean.DiagonalStep
public import LiebMasterReductionLean.OrbitRestrictions

/-!
# A singular correlation matrix witnesses every least failure
-/

@[expose] public section
noncomputable section
open Equiv Matrix Module
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {n : ℕ} [NeZero n] {H : Subgroup (Perm (Fin n))}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ H V} {A : Square n}

theorem shift_min (hp : A.PosSemidef) :
    ∃ B : Square n, ∃ c : ℂ, 0 ≤ c ∧ B.PosSemidef ∧ B.det = 0 ∧ A = B + c • 1 := by
  let f := hp.isHermitian.eigenvalues
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let d : Fin n → ℂ := fun j => ↑(f j - f i)
  let U := hp.isHermitian.eigenvectorUnitary
  let D := diagonal d
  let c : ℂ := f i
  have hc : 0 ≤ c := Complex.nonneg_iff.mpr ⟨hp.eigenvalues_nonneg i,rfl⟩
  have hd : D.PosSemidef := posSemidef_diagonal_iff.mpr fun j =>
    Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hi j (Finset.mem_univ _)),rfl⟩
  have he : diagonal (RCLike.ofReal ∘ f) = D + c • (1 : Square n) := by
    ext j k
    by_cases h : j = k
    · subst k
      simp [D,d,c]
    simp [D,h]
  refine ⟨Unitary.conjStarAlgAut ℂ (Square n) U D,c,hc,?_,?_,?_⟩
  · rw [Unitary.conjStarAlgAut_apply]
    exact hd.mul_mul_conjTranspose_same _
  · rw [Unitary.conjStarAlgAut_apply,det_mul,det_mul,det_diagonal]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show d i = 0 by simp [d]),mul_zero,zero_mul]
  · have hh := hp.isHermitian.spectral_theorem
    rw [he,map_add,map_smul,map_one] at hh
    exact hh

theorem Minimal.singular_unit (h : Minimal H) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) :
    ∃ B : Square n, B.PosSemidef ∧ (∀ i, B i i = 1) ∧ B.det = 0 ∧
      ¬ immanant ρ.character B ≤ B.permanent := by
  obtain ⟨C,c,hc,hp',hd,he⟩ := shift_min hp
  have hC : ¬ immanant ρ.character C ≤ C.permanent := by
    intro ht
    apply hf
    rw [he]
    exact h.diagonal_upper hi hp' ht hc
  obtain ⟨B,w,hb,hu,_,hw⟩ := normalize_all hp'
  refine ⟨B,hb,hu,?_,fun hB => hC (normalized_upper hw hB)⟩
  have hdet : C.det = (↑((∏ i, w i)^2 : ℝ) : ℂ) * B.det := by
    rw [← det_line,← det_line,sq]
    exact normalized_line _ w w hw
  rw [hdet] at hd
  refine (mul_eq_zero.mp hd).resolve_left ?_
  intro hz
  apply hC
  have he (g : H) : term C g.val = 0 := by
    rw [term,scaled_term (fun i => (w i:ℂ)) (fun i => (w i:ℂ)) hw,
      ← sq,← Complex.ofReal_prod,← Complex.ofReal_pow,hz,zero_mul]
  simp [immanant,he,normalized_permanent hw,hz]

end Lieb.Reduction
