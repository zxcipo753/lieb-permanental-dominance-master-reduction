module

public import LiebMasterReductionLean.UnitPrice
public import LiebMasterReductionLean.LinkedBounds

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


variable {a b : ℕ} {A : Pack a b}

theorem determinant_unit (ha : 3 ≤ a) (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    ((modulus (prices A det)).permanent : ℂ) ≤ A.permanent := by
  have hm := determinant_kernel_psd hp
  have hd (i : Fin b) : (prices A det i i).re ≤ 1 :=
    (packet_sandwich hp i).1.trans_eq (by simp [packetQ,block,hu])
  refine Balance.unit_price ha hp hu ?_ (fun i j => norm_nonneg (prices A det i j)) ?_ ?_
    (fun i j _ => determinant_rows (block A i j))
  · apply Matrix.IsSymm.ext
    intro i j
    exact (congrArg norm (hm.isHermitian.apply j i).symm).trans (norm_star _)
  · intro i
    exact (norm_eq_re hm.diag_nonneg).trans_le (hd i)
  · intro i j _
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,← one_mul (1:ℝ)]
    exact (psd_edge hm i j).trans (mul_le_mul (hd i) (hd j)
      (Complex.nonneg_iff.mp hm.diag_nonneg).1 zero_le_one)

/-- Absolute determinant packet comparison. The number of packets and
rank of the Gram matrix are unrestricted. -/
theorem determinant_packets (ha : 3 ≤ a) (hp : A.PosSemidef) :
    ((modulus (prices A det)).permanent : ℂ) ≤ A.permanent := by
  obtain ⟨B,w,hB,hu,hw,he⟩ := normalize_all hp
  have hl := Complex.re_le_re (determinant_unit ha hB hu)
  refine (cast_mono (packet_price_transfer he ?_ hl)).trans (real_cast (permanent_nonneg hp)).le
  intro i j
  change ‖(block A i j).det‖ = _ * ‖(block B i j).det‖ * _
  rw [packet_det_scale he,norm_mul,Complex.norm_of_nonneg (mul_nonneg
    (packetWeight_nonneg hw i) (packetWeight_nonneg hw j))]
  ring

namespace Components
variable {J : Type} [Fintype J] [DecidableEq J]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (Perm (Fin b ⊕ J))} [NeZero a] (c : Components G) {M : Joint a b J}

theorem exterior_large (ha : 3 ≤ a) (hb : 1 ≤ b)
    (ih : UpperBelow (b*a + Fintype.card J))
    (ρ : Representation ℂ (c.liftGroup a) V) (hρ : ρ.IsIrreducible)
    (hk : ∀ g, c.project a g = 1 → ρ g = signCast (c.total a g) • 1)
    (hM : M.PosSemidef) :
    0 ≤ immanant ρ.character M ∧ immanant ρ.character M ≤ M.permanent :=
  c.exterior_bound (by omega) hb ih ρ hρ hk hM
    (determinant_packets ha (show (orbitGram M).PosSemidef from hM.submatrix _))

end Components
end Lieb
