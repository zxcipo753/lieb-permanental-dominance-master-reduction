module

public import LiebMasterReductionLean.LowMixed

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d n : ℕ} {K : Type} [Fintype K] [DecidableEq K]

def grad (Y : Matrix (Fin d) K ℂ) (v z : Fin d → ℂ) : ℂ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, proj (fun k => Y k j) z) * proj (fun k => Y k i) v

theorem gradient (Y : Matrix (Fin d) K ℂ) (v z : Fin d → ℂ) :
    HasDerivAt (fun t : ℂ => poly Y (z + t • v)) (grad Y v z) 0 := by
  have h (i : K) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t : ℂ => proj (fun k => Y k i) (z + t • v))
        (proj (fun k => Y k i) v) 0 := by
    simp only [proj,dotProduct_add,dotProduct_smul,smul_eq_mul]
    simpa only [one_mul,proj] using ((hasDerivAt_id' (0:ℂ)).mul_const
      (proj (fun k => Y k i) v)).const_add (proj (fun k => Y k i) z)
  simpa only [zero_smul,add_zero,smul_eq_mul,poly,grad] using HasDerivAt.fun_finsetProd h

omit [DecidableEq K] in
theorem roots_eq (Y : Matrix (Fin d) K ℂ) (z : Fin d → ℂ) :
    roots Y z = ‖poly Y z‖^2 := by
  rw [poly,norm_prod,roots,Finset.prod_pow]

theorem gradient_cut (Y : ArrayM d n) (v z : Fin d → ℂ) :
    grad Y v z = ∑ i : Fin (n+1), (Yᴴ *ᵥ v) i *
      poly (Y.submatrix id i.succAbove) z := by
  unfold grad
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.univ_succAbove n i,Finset.erase_cons,Finset.prod_map,Fin.coe_succAboveEmb,mul_comm]
  rfl

theorem mixed_minor (Y : ArrayM d n) (i j : Fin (n+1)) :
    (∫ z, mixed (Y.submatrix id i.succAbove) (Y.submatrix id j.succAbove) z) =
      omitted (Yᴴ * Y) i j := by
  rw [(mixed_wick _ _).2,conjTranspose_submatrix,omitted,of_apply,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]

end Low
end Lieb
