module

public import LiebMasterReductionLean.PairScaleOrder

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairScale
open Real
variable {s t : ℝ}

theorem lower (hs : 1 ≤ s) : s/3 ≤ product s := by
  have hp : 0 < s := by linarith
  have hd : (1 + 2 * (1:ℝ)^2) ^ (1/3:ℝ) ≤ 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1/3:ℝ) ≤ 1 by norm_num)).trans ?_
    norm_num
  rw [product,k_large (by linarith),phi,min_eq_right hs,mul_one]
  exact (div_le_div_of_nonneg_left hp.le (by positivity) hd).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem solve (hs : 0 ≤ s) : ∃ t, 0 ≤ t ∧ product t = s := by
  have hc : Continuous product := continuous_k.mul continuous_phi
  have hn : (0:ℝ) ≤ 1+3*s := by linarith
  have hm : s ∈ Set.Icc (product 0) (product (1+3*s)) := by
    constructor
    · simpa [product,phi] using hs
    exact le_trans (by linarith : s ≤ (1+3*s)/3) (lower (by linarith))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hn hc.continuousOn hm
  exact ⟨t,ht.1,he⟩

def inverse (s : ℝ) := (solve (le_max_left 0 s)).choose

theorem inverse_nn (s : ℝ) : 0 ≤ inverse s :=
  (solve (le_max_left 0 s)).choose_spec.1

theorem inverse_val (hs : 0 ≤ s) : product (inverse s) = s :=
  (solve (le_max_left 0 s)).choose_spec.2.trans (max_eq_right hs)

theorem inverse_mono (hs : 0 ≤ s) (he : s ≤ t) : inverse s ≤ inverse t :=
  product_reflect (inverse_nn t) (by rwa [inverse_val hs,inverse_val (hs.trans he)])

end PairScale
end Lieb
