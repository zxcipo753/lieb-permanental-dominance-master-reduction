module

public import LiebMasterReductionLean.LowAggregate

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}
variable {I : Type} [DecidableEq I] {S : Finset I} {F : I → Weight d}

theorem trace_dirs (P : Trial d) (u : Fin d → ℝ) (M : Square d) :
    (P.mat u * M).trace.re = ∑ i, u i * quad M (vector P i) := by
  rw [Trial.mat,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm P.U.val]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_apply,diagReal,diagonal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rfl

/-- Simultaneous projection at every marked affine site. An unmarked
site has B i = 0 and can be any finite positive combination of roots. -/
theorem projection {B : I → Square d} (hc : Coherent F B S)
    (hu : 0 < partition F S) (hp : M.PosSemidef) :
    ∑ i ∈ S, (M * adjusted (B i)).trace.re * partition F (S.erase i) ^ 2 / partition F S ≤
      price M (∏ i ∈ S, F i) := by
  obtain ⟨P,rfl⟩ := Trial.of_psd hp
  rw [price_sum P (Cone.prod _ _ fun i hi => (hc i hi).1)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (direction hc hu (vector P i)) (P.nn i))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Trial.T,trace_dirs,Finset.sum_mul,Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => le_of_eq (by ring)

end Low
end Lieb
