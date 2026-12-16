module

public import LiebMasterReductionLean.EdgeReduction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Binary
open Real
variable {b : ℕ} {A : Pack 2 b}

theorem framed (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    TwoEnds.Framed A (edge A) 1 := by
  have hm := determinant_kernel_psd hp
  refine ⟨budget hp hu,hu,rfl,Balance.moving_symm ?_,?_,?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    exact (congrArg norm (hm.isHermitian.apply j i).symm).trans (norm_star _)
  · intro i j
    by_cases h : i = j
    · subst j
      rw [(budget hp hu).diag]
      exact zero_le_one
    rw [edge_value _ h]
    have hh (k : Fin b) : (prices A det k k).re ≤ 1 :=
      (packet_sandwich hp k).1.trans_eq (by simp [packetQ,block,hu])
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,← one_mul (1:ℝ)]
    exact (psd_edge hm i j).trans (mul_le_mul (hh i) (hh j)
      (Complex.nonneg_iff.mp hm.diag_nonneg).1 zero_le_one)
  intro i j h
  rw [edge_value _ h]
  exact determinant_rows _

theorem determinant_of_entropy (hc : TwoEnds.EdgeEntropy) (hp : A.PosSemidef) :
    ((modulus (prices A det)).permanent : ℂ) ≤ A.permanent := by
  obtain ⟨B,w,hb,hu,hw,he⟩ := normalize_all hp
  apply determinant_normalize hp he hw
  have ht := TwoEnds.of_entropy hc (framed hb hu)
  rw [pow_one] at ht
  exact (cast_mono ((tighten hb hu).trans ht)).trans (real_cast (permanent_nonneg hb)).le

end Binary

namespace SquareTerms
variable {b : ℕ} {C : Square b}

theorem framed (hp : C.PosSemidef) (hu : ∀ r, C r r = 1) :
    TwoEnds.Framed (single C) (links C) 2 := by
  refine ⟨budget hp hu,fun _ => hu _,rfl,?_,?_,?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    simp [links,← hp.isHermitian.apply j i,eq_comm (a:=j) (b:=i)]
  · intro i j
    have he := psd_edge hp i j
    simp only [hu,Complex.one_re,one_mul] at he
    rw [links,of_apply]
    split
    · exact zero_le_one
    exact he
  intro i j h
  simp [links,h,rowEnergy,block,single]

theorem unit_of_entropy (hc : TwoEnds.EdgeEntropy) (hp : C.PosSemidef) (hu : ∀ r, C r r = 1) :
    (C ⊙ Cᵀ).permanent ≤ C.permanent^2 := by
  have hh := TwoEnds.of_entropy hc (framed hp hu)
  rw [single_perm,exact_price hu] at hh
  rw [← Reduction.squared_terms hp]
  exact (cast_mono hh).trans_eq (by rw [Complex.ofReal_pow,real_cast (permanent_nonneg hp)])

end SquareTerms
end Lieb
