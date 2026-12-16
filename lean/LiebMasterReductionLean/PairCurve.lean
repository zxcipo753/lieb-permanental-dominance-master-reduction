module

public import LiebMasterReductionLean.PairCriterion

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairScale
open Real
variable {s t : ℝ}

def k (s : ℝ) : ℝ :=
  min 1.7 (max (5*s-2.55) (s * min 1.6 (max 0.6 (0.35+2.5*s))))

def phi (s : ℝ) := s * min s 1 / (1+2*(min s 1)^2)^(1/3 : ℝ)

def B (s : ℝ) := log (1+phi s ^ 2)/2

theorem k_nonneg (hs : 0 ≤ s) : 0 ≤ k s :=
  le_min (by norm_num) (le_max_of_le_right
    (mul_nonneg hs (le_min (by norm_num) (le_max_of_le_left (by norm_num)))))

theorem k_pos (hs : 0 < s) : 0 < k s :=
  lt_min (by norm_num) (lt_max_of_lt_right
    (mul_pos hs (lt_min (by norm_num) (lt_max_of_lt_left (by norm_num)))))

theorem k_le (s : ℝ) : k s ≤ 1.7 := min_le_left _ _

theorem k_mono (hs : 0 ≤ s) (hst : s ≤ t) : k s ≤ k t := by
  unfold k
  apply min_le_min le_rfl
  apply max_le_max (by linarith)
  refine mul_le_mul hst ?_ (by positivity) (hs.trans hst)
  exact min_le_min le_rfl (max_le_max le_rfl (by linarith))

theorem k_small (ht : s ≤ 0.1) : k s = 0.6*s := by
  rw [k,max_eq_left (show 0.35+2.5*s ≤ 0.6 by linarith),min_eq_right (show (0.6:ℝ) ≤ 1.6 by norm_num),
    max_eq_right (by linarith),min_eq_right (by linarith),mul_comm]

theorem k_second (hs : 0.1 ≤ s) (ht : s ≤ 0.5) : k s = s * (0.35+2.5*s) := by
  rw [k,max_eq_right (show 0.6 ≤ 0.35+2.5*s by linarith),
    min_eq_right (show 0.35+2.5*s ≤ 1.6 by linarith),max_eq_right (by nlinarith),min_eq_right (by nlinarith)]

theorem k_third (hs : 0.5 ≤ s) (ht : s ≤ 0.75) : k s = 1.6*s := by
  rw [k,max_eq_right (show 0.6 ≤ 0.35+2.5*s by linarith),
    min_eq_left (show 1.6 ≤ 0.35+2.5*s by linarith),max_eq_right (by linarith),min_eq_right (by linarith),mul_comm]

theorem k_fourth (hs : 0.75 ≤ s) (ht : s ≤ 0.85) : k s = 5*s-2.55 := by
  rw [k,max_eq_right (show 0.6 ≤ 0.35+2.5*s by linarith),
    min_eq_left (show 1.6 ≤ 0.35+2.5*s by linarith),max_eq_left (by linarith),min_eq_right (by linarith)]

theorem k_large (hs : 0.85 ≤ s) : k s = 1.7 :=
  min_eq_left (le_max_of_le_left (by linarith))

theorem continuous_k : Continuous k := by unfold k; fun_prop

theorem continuous_phi : Continuous phi := by
  unfold phi
  refine Continuous.div (by fun_prop) (Continuous.rpow_const (by fun_prop) (fun _ => ?_))
    (fun _ => by positivity)
  exact Or.inr (by norm_num)

end PairScale
end Lieb
