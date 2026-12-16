module

public import LiebMasterReductionLean.QuartetPrice
public import LiebMasterReductionLean.Triangular

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

variable {b : ℕ} {A B : Pack 4 b} {χ : A4 →* ℂ}

theorem price_rescale {w : Fin b × Fin 4 → ℝ}
    (he : Rescaling A B w) (hw : ∀ r, 0 ≤ w r) (χ : A4 →* ℂ) (i j : Fin b) :
    price A χ i j = packetWeight w i * price B χ i j * packetWeight w j := by
  have hh : lineSum χ (block A i j) =
      (↑(packetWeight w i * packetWeight w j) : ℂ) * lineSum χ (block B i j) :=
    normalized_line χ (fun k => w (i,k)) (fun l => w (j,l)) (fun k l => he (i,k) (j,l))
  by_cases h : i = j
  · subst j
    rw [diag,diag,packetQ_scale he,hh,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,← sq,← mul_max_of_nonneg _ _ (sq_nonneg _)]
    ring
  rw [off A χ h,off B χ h,hh,norm_mul,Complex.norm_of_nonneg
    (mul_nonneg (packetWeight_nonneg hw i) (packetWeight_nonneg hw j))]
  ring

theorem gram_lists (hp : A.PosSemidef) :
    ∃ d : ℕ, ∃ X : Lists d 4 b, Xᴴ * X = A := by
  obtain ⟨Y,hY⟩ := gram_factor hp
  let e := (Fintype.equivFin (Fin b × Fin 4)).symm
  refine ⟨_, Y.submatrix e id, ?_⟩
  rw [← hY]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  exact Equiv.sum_comp e (fun k => star (Y k i) * Y k j)

theorem alternating_of_unit
    (h : ∀ b : ℕ, 2 ≤ b → ∀ A : Pack 4 b, A.PosSemidef → (∀ i, A i i = 1) →
      ∀ χ : A4 →* ℂ, χ ≠ 1 → (∀ g : V4, χ g.val = 1) →
        ((price A χ).permanent : ℂ) ≤ A.permanent) :
    AlternatingQuartic := by
  intro b hb A hp χ hn hv
  by_cases he : b = 1
  · subst b; exact single hp hn
  obtain ⟨B,w,hB,hu,hw,heq⟩ := normalize_all hp
  obtain ⟨h₁,h₂,h₃⟩ := alternating_comparisons hp χ
  refine ⟨h₁,h₂,h₃,?_⟩
  have hl := (Complex.le_def.mp (h b (by omega) B hB hu χ hn hv)).1
  have hh := packet_price_transfer heq (price_rescale heq hw χ) hl
  exact (cast_mono hh).trans (real_cast (permanent_nonneg hp)).le

def ShapeBound : Prop :=
  ∀ G : Square 4, G.PosSemidef → (∀ i, G i i = 1) → ∀ χ : A4 →* ℂ, χ ≠ 1 →
    let x := (max 1 (lineSum χ G).re)^(-1/4:ℝ)
    0.7825 ≤ x ∧ x ≤ 1 ∧
      threshold x ≤ x^2 * (∏ r, rowEnergy G r)^(1/4:ℝ)

theorem alternating_of_shape (h : NestedCuts) (hs : ShapeBound) : AlternatingQuartic := by
  apply alternating_of_unit
  intro b hb A hp hu χ hn _
  obtain ⟨d,X,hX⟩ := gram_lists hp
  subst A
  refine h d b (by omega) X hu (price _ χ) (symm hp χ)
    (price_nonneg hp χ) (price_upper hp hn) ?_ (Or.inl ⟨?_,?_⟩)
  · intro i j hij
    rw [off _ χ hij]
    exact reciprocal_bound X hn i j
  · intro i
    have hq : packetQ (Xᴴ * X) i = 1 := by simp [packetQ,block,hu]
    rw [diag,hq]
    exact ⟨le_max_left _ _,hs _ (block_psd hp i) (fun k => hu (i,k)) χ hn⟩
  intro i j hij
  rw [off _ χ hij]
  exact ⟨Real.le_sqrt_of_sq_le (cross_bound hp χ i j),alternating_line_rows _ _⟩

end Quartet
end Lieb
