module

public import LiebMasterReductionLean.ShortOperator

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {μ : ℝ}

theorem spectral_norm (h : N.IsHermitian) : ‖N‖ = ‖h.eigenvalues‖ := by
  calc
    ‖N‖ = ‖Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ h.eigenvalues))‖ := congrArg norm h.spectral_theorem
    _ = _ := by
      rw [Unitary.conjStarAlgAut_apply]
      rw [RCLike.ofReal_real_eq_id,Function.id_comp]
      let A : Matrix ι ι ℝ := diagonal h.eigenvalues
      let U : unitary (Matrix ι ι ℝ) := h.eigenvectorUnitary
      exact (CStarRing.norm_mul_coe_unitary ((U : Matrix ι ι ℝ)*A) (star U)).trans
        ((CStarRing.norm_coe_unitary_mul U A).trans (l2_opNorm_diagonal _))

/-- Absolute values of a maximizing eigenvector give a nonzero seed
even without irreducibility or any assumption on the sign of its eigenvalue. -/
theorem seed (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j)
    (hp : 0 ≤ μ) (he : μ < ‖N‖) :
    ∃ v : ι → ℝ, (∃ i, 0 < v i) ∧ (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      ∀ i, μ*v i ≤ (N *ᵥ v) i := by
  have hh := Matrix.isHermitian_iff_isSymm.mpr hs
  rw [spectral_norm hh] at he
  have ht := not_le.mpr he
  rw [pi_norm_le_iff_of_nonneg hp] at ht
  push Not at ht
  obtain ⟨j,hj⟩ := ht
  let x := hh.eigenvectorBasis j
  refine ⟨fun i => |x.ofLp i|,?_,?_,?_⟩
  · by_contra! h
    have hv : x.ofLp = 0 := funext fun i => abs_eq_zero.mp (le_antisymm (h i) (abs_nonneg _))
    have hz : x = 0 := (WithLp.ofLp_eq_zero _).mp hv
    have hui : ‖x‖ = 1 := hh.eigenvectorBasis.norm_eq_one j
    simp [hz] at hui
  · intro i
    exact ⟨abs_nonneg _,(PiLp.norm_apply_le x i).trans_eq (hh.eigenvectorBasis.norm_eq_one j)⟩
  intro i
  have eq : (N *ᵥ x.ofLp) i = hh.eigenvalues j * x.ofLp i :=
    congrFun (hh.mulVec_eigenvectorBasis j) i
  rw [Real.norm_eq_abs] at hj
  refine (mul_le_mul_of_nonneg_right hj.le (abs_nonneg (x.ofLp i))).trans ?_
  rw [← abs_mul,← eq,mulVec,dotProduct,mulVec,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun k _ => by rw [abs_mul,abs_of_nonneg (hn i k)]

end Levels
end Lieb
