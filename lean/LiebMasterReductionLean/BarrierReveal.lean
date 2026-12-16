module

public import LiebMasterReductionLean.BarrierFactor
public import LiebMasterReductionLean.Reveal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} {H : Finset I}

def norm (d t : ℝ) := Real.sqrt (d^2+(t-d)^2)
def value (V : Matrix I I ℝ) (H : Finset I) (i : I) := norm (V i i) (∑ j ∈ H, V i j)

theorem reveal (hn : ∀ i j, 0 ≤ M i j) :
    M.permanent ≤ ∏ i, norm (M i i) (∑ j, M i j) := by
  let e := (Fintype.equivFin I).symm
  rw [← perm_reindex M e,← Equiv.prod_comp e (fun i => norm (M i i) (∑ j, M i j))]
  refine (Reveal.product_bound (V:=M.submatrix e e) (fun _ _ => hn _ _)).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Reveal.moving,Finset.sum_erase_eq_sub (Finset.mem_univ i),← Equiv.sum_comp e (M (e i))]
  rfl

omit [Fintype I] in
theorem interior (hn : ∀ i j, 0 ≤ M i j) (H : Finset I) :
    part M H ≤ ∏ i ∈ H, value M H i := by
  rw [part,Finset.prod_subtype H (p:=fun i => i ∈ H) (fun _ => Iff.rfl)]
  refine (reveal (M:=M.submatrix (Subtype.val : ↥H → I) Subtype.val) (fun _ _ => hn _ _)).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [value,Finset.sum_subtype H (p:=fun i => i ∈ H) (fun _ => Iff.rfl)]
  rfl

theorem row_perturb {h e d : ℝ} (he : 0 ≤ e) (hd : 1 ≤ d) (hu : d ≤ 1+e) :
    norm d (1+h+e) ≤ Real.sqrt (1+h^2)+e := by
  have h₁ : 1 ≤ Real.sqrt (1+h^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h₂ : h ≤ Real.sqrt (1+h^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ 1+h^2),
    mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hu),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hd)]

end Barrier
end Lieb
