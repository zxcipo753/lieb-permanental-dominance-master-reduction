module

public import LiebMasterReductionLean.PairGrid

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs
variable {b : ℕ} {A : Pack 2 b}

theorem omitted_corr {C : Square 2} (hu : ∀ i, C i i = 1) : omitted C = Cᵀ := by
  ext i j
  rw [omitted,of_apply,permanent_eq_elem_of_subsingleton _ 0,submatrix_apply,transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.succAbove,hu]

theorem energy_nonnegative (C : Square 2) : 0 ≤ energy C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_trace (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) (i j : Fin b) :
    energy (block A i j)^2 ≤
      2 * (firstPrice (block A i i) (block A i j) (block A j j)).re := by
  let f := Sum.elim (Prod.mk i : Fin 2 → _) (Prod.mk j : Fin 2 → _)
  let G := A.submatrix f f
  let C := block A i j
  let v := fun p : Fin 2 × Fin 2 => star (C p.1 p.2)
  have he : ∑ p : Fin 2 × Fin 2, G (.inl p.1) (.inr p.2) * v p = (energy C : ℂ) := by
    simp only [energy,Fintype.sum_prod_type,Complex.ofReal_sum,norm_sq_complex]
    rfl
  have ht : star v ⬝ᵥ jointKernel G *ᵥ v =
      firstPrice (block A i i) C (block A j j) := by
    rw [first_trace,omitted_corr (fun k => hu (i,k)),omitted_corr (fun k => hu (j,k))]
    simp only [dotProduct,mulVec,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Pi.star_apply,v,star_star,Fintype.sum_prod_type,jointKernel,of_apply,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    change C r s * (block A i i p r * block A j j s q * star (C p q)) = _
    ring
  have hh := joint_bound (show G.PosSemidef from hp.submatrix _) v
  rw [he,ht,Fintype.card_fin,Complex.norm_of_nonneg (energy_nonnegative C)] at hh
  have hm := Complex.re_le_re hh
  rw [Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at hm
  norm_num only [Nat.cast_ofNat] at hm
  exact hm

theorem energy_gain {B : Pack 2 2} (hp : B.PosSemidef) (hu : ∀ i, B i i = 1) :
    packetP B 0 * packetP B 1 + 2 * (energy (block B 0 1)/2)^2 ≤ B.permanent.re := by
  have he := Complex.re_le_re (packets_with_first hp)
  have hi := (Complex.nonneg_iff.mp (permanent_nonneg (block_psd hp 0))).2
  rw [Complex.add_re,Complex.mul_re, ← hi,zero_mul,sub_zero] at he
  unfold packetP
  linarith only [energy_trace hp hu 0 1,he]

end Pairs
end Lieb
