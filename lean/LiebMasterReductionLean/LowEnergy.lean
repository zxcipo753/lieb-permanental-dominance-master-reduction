module

public import LiebMasterReductionLean.LowJetCone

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

variable {n : ℕ}

def ker (M : Square d) (z : Fin d → ℂ) := quad M z - M.trace.re
def price (M : Square d) (H : Weight d) := expected (ker M * H)

theorem kernel_mean (hp : M.PosSemidef) (h : Cone d H) : Mean (ker M * H) (price M H) := by
  have ha := ((affine_cone (le_refl 0) hp).mul h).mean
  refine ⟨?_,rfl⟩
  have he : ker M * H = (fun z => affine 0 M z * H z - M.trace.re * H z) := by
    funext z
    simp only [ker,affine,Pi.mul_apply,zero_add,sub_mul]
  rw [he]
  exact (ha.sub (h.mean.mul _)).integrable

theorem atom_price (hp : M.PosSemidef) (Y : ArrayM d n) :
    price M (roots Y) = (M * Marginal.density Y).trace.re := by
  obtain ⟨P,rfl⟩ := Trial.of_psd hp
  let U := P.U.val
  let a := P.t
  have hn (i) : square (fun k => U k i) = 1 :=
    gram_unit (Y:=U) (fun j => by rw [show Uᴴ * U = 1 from P.U.property.1,one_apply_eq]) i
  have hi (i) := (((proj_integral (fun k => U k i) Y).sub (roots_mean Y)).mul (a i))
  have hs (z) : ker P.T z * roots Y z =
      ∑ i, a i * (‖proj (fun k => U k i) z‖^2 * roots Y z - roots Y z) := by
    rw [ker,real_trace,Trial.T,quad_mat,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (a i * ‖proj (fun k => U k i) z‖^2 - a i) * _ = _
    ring
  have hv := Mean.sum hi
  rw [price,show ker P.T * roots Y = _ from funext hs]
  refine hv.value.trans ?_
  simp_rw [hn,one_mul,add_sub_cancel_left]
  rw [Trial.T,Trial.mat,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm P.U.val]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_apply,diagReal,diagonal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rfl

end Low
end Lieb
