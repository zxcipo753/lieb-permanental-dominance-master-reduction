module

public import LiebMasterReductionLean.SmallRadii

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Binary
open Real
variable {b : ℕ} {A : Pack 2 b}

theorem budget (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    TwoEnds.Budget A (edge A) 1 := by
  refine ⟨hp,fun i => le_trans ?_ (packet_sandwich hp i).2,
    fun i j => ite_nonneg le_rfl (norm_nonneg (prices A det i j)),fun _ => ite_eq_left rfl,?_⟩
  · simp [packetQ,block,hu]
  intro i j hij
  rw [pow_one]
  exact pair_budget hp hu hij

theorem tighten (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    (modulus (prices A det)).permanent ≤ (1+edge A).permanent := by
  refine perm_mono (fun i j => norm_nonneg (prices A det i j)) ?_
  intro i j
  rw [Matrix.add_apply]
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq,(budget hp hu).diag,add_zero]
    change ‖(block A i i).det‖ ≤ 1
    rw [norm_eq_re (block_psd hp i).det_nonneg]
    exact (packet_sandwich hp i).1.trans_eq (by simp [packetQ,block,hu])
  rw [Matrix.one_apply_ne h,zero_add,edge_value _ h]
  exact le_rfl

theorem determinant_small (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hr : ∀ i, Route.radius (edge A) i ≤ 1/2) :
    ((modulus (prices A det)).permanent : ℂ) ≤ A.permanent := by
  have h := TwoEnds.small (budget hp hu) hr
  rw [pow_one] at h
  exact (cast_mono ((tighten hp hu).trans h)).trans (real_cast (permanent_nonneg hp)).le

theorem determinant_normalize {B : Pack 2 b} {w : Fin b × Fin 2 → ℝ}
    (hp : A.PosSemidef) (he : Rescaling A B w) (hw : ∀ r, 0 ≤ w r)
    (hb : ((modulus (prices B det)).permanent : ℂ) ≤ B.permanent) :
    ((modulus (prices A det)).permanent : ℂ) ≤ A.permanent := by
  refine (cast_mono (packet_price_transfer he ?_ (Complex.re_le_re hb))).trans
    (real_cast (permanent_nonneg hp)).le
  intro i j
  change ‖(block A i j).det‖ = _ * ‖(block B i j).det‖ * _
  rw [packet_det_scale he,norm_mul,Complex.norm_of_nonneg (mul_nonneg
    (packetWeight_nonneg hw i) (packetWeight_nonneg hw j))]
  ring

end Binary
end Lieb
