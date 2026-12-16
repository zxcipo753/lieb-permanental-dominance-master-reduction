module

public import LiebMasterReductionLean.QuartetRay
public import LiebMasterReductionLean.ScalePackets
public import LiebMasterReductionLean.Reciprocal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

variable {χ : A4 →* ℂ} {b d : ℕ} {A : Pack 4 b}

theorem ordinary {G : Square 4} (hp : G.PosSemidef) (hn : χ ≠ 1) :
    (lineSum χ G).re ≤ G.permanent.re := by
  obtain ⟨B,w,hB,hu,_,he⟩ := normalize_all hp
  rw [normalized_line χ w w he,normalized_permanent he,Complex.mul_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_im,
    zero_mul,zero_mul,sub_zero,sub_zero,← sq]
  exact mul_le_mul_of_nonneg_left (ordinary_unit hB hu hn) (sq_nonneg _)

def price (A : Pack 4 b) (χ : A4 →* ℂ) := alternatingPrice A (prices A (lineSum χ))

theorem diag (A : Pack 4 b) (χ : A4 →* ℂ) (i : Fin b) :
    price A χ i i = max (packetQ A i) (lineSum χ (block A i i)).re := by
  simp [price,alternatingPrice,replaceDiag,prices]

theorem off (A : Pack 4 b) (χ : A4 →* ℂ) {i j : Fin b} (h : i ≠ j) :
    price A χ i j = ‖lineSum χ (block A i j)‖ := by
  simp [price,alternatingPrice,replaceDiag,h,prices,modulus]

theorem symm (hA : A.PosSemidef) (χ : A4 →* ℂ) : (price A χ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases h : i = j
  · subst j; rfl
  rw [off A χ (Ne.symm h),off A χ h]
  exact (congrArg norm ((line_kernel_psd χ hA).isHermitian.apply j i).symm).trans (norm_star _)

theorem price_nonneg (hA : A.PosSemidef) (χ : A4 →* ℂ) (i j : Fin b) : 0 ≤ price A χ i j := by
  by_cases h : i = j
  · subst j; rw [diag]; exact (packetQ_nonneg hA _).trans (le_max_left _ _)
  rw [off A χ h]
  exact norm_nonneg _

theorem price_upper (hA : A.PosSemidef) (hn : χ ≠ 1) (i : Fin b) :
    price A χ i i ≤ packetP A i := by
  rw [diag]
  exact max_le (packet_sandwich hA i).2 (ordinary (block_psd hA i) hn)

theorem cross_bound (hA : A.PosSemidef) (χ : A4 →* ℂ) (i j : Fin b) :
    ‖lineSum χ (block A i j)‖ ^ 2 ≤ price A χ i i * price A χ j j := by
  rw [diag,diag]
  have hm := line_kernel_psd χ hA
  exact (psd_edge hm i j).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
    (Complex.nonneg_iff.mp hm.diag_nonneg).1
    ((packetQ_nonneg hA _).trans (le_max_left _ _)))

theorem reciprocal_bound (X : Lists d 4 b) (hn : χ ≠ 1) (i j : Fin b) :
    ‖lineSum χ (block (Xᴴ * X) i j)‖ ≤ reciprocal X i j := by
  refine price_reciprocal X i j (fun M => ‖lineSum χ M‖) (fun B hB => ?_)
  exact (cross_bound hB χ 0 1).trans (mul_le_mul (price_upper hB hn 0) (price_upper hB hn 1)
    (price_nonneg hB χ 1 1) (packetP_nonneg hB 0))

theorem single {G : Pack 4 1} (h : G.PosSemidef) (hn : χ ≠ 1) :
    quarticChain G (prices G (lineSum χ)) (price G χ) := by
  obtain ⟨h₁,h₂,h₃⟩ := alternating_comparisons h χ
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [permanent_eq_elem_of_subsingleton _ 0,← single_packet G]
  exact (cast_mono (price_upper h hn 0)).trans
    (real_cast (permanent_nonneg (block_psd h 0))).le

end Quartet
end Lieb
