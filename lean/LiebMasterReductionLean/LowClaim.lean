module

public import LiebMasterReductionLean.LowReward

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

def adjusted (M : Square d) := ((0.94 : ℝ) : ℂ) • M - M*M

theorem quad_adjusted (hp : M.PosSemidef) (v) :
    quad (adjusted M) v = 0.94*quad M v - square (M *ᵥ v) := by
  rw [square_mul hp,adjusted,quad,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul]; rfl

theorem claim_bound (h : Capped M) (hh : Cone d H)
    (hu : 0 < expected (site M * H)) (v : Fin d → ℂ) :
    ∃ m, Mean (claim M v (expected H/expected (site M*H)) * H) m ∧
      quad (adjusted M) v * expected H ^ 2 / expected (site M*H) ≤ m := by
  rw [quad_adjusted h.psd,claim]
  split
  next ha =>
    have hx := removed_cone h ha
    refine ⟨_,payment_mean hh hx (site_cone h) _ _ _ _,?_⟩
    exact payment_lower ha hu (expected_nn hh)
      (root_comparison hh hx (removed_compare h ha hh))
      (by rw [sub_sub_cancel,loss,mul_div_cancel₀ _ ha.ne'])
  next ha =>
    have he := le_antisymm (le_of_not_gt ha) (quad_nn h.psd v)
    refine ⟨0,?_,?_⟩
    · rw [zero_mul];exact Mean.const _
    rw [he,mul_zero,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)) hu.le

theorem price_nonneg (hp : M.PosSemidef) (hh : Cone d H) : 0 ≤ price M H := by
  obtain ⟨P,rfl⟩ := Trial.of_psd hp
  rw [price_sum P hh]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (P.nn i) (price_axis_nonneg _ hh)

theorem site_expected (hp : M.PosSemidef) (hh : Cone d H) :
    expected (site M * H) = expected H + price M H := by
  have hm := hh.mean.add (kernel_mean hp hh)
  refine (hm.change (fun z => ?_) rfl).value
  simp only [site,affine,ker,Pi.mul_apply]
  ring

end Low
end Lieb
