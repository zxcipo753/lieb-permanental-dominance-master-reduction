module

public import LiebMasterReductionLean.SmallNet

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

theorem slope_cap {x : ℝ} (hx : 0 ≤ x) : rate x ≤ 1/2 := by
  rcases hx.eq_or_lt with h|h
  · rw [rate,← h,ite_eq_left rfl]
  rw [rate,ite_eq_right h.ne']
  exact (div_le_self (jSlope_nonneg h) (by linarith)).trans (jSlope_le h)

theorem J_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ J x :=
  div_nonneg (by linarith only [log_le_sub_one_of_pos (show 0 < 1+x by positivity)]) hx

theorem J_cap {x : ℝ} (hx : 0 ≤ x) : J x ≤ 1 := by
  rcases hx.eq_or_lt with h|h
  · simp [J,← h]
  rw [J,div_le_one h]
  exact sub_le_self _ (log_nonneg (by linarith))

theorem increment {w t : Fin d → ℝ} {x : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 ≤ t i) (hu : ∑ i, w i = 1)
    (hx : 0 ≤ x) (he : x ≤ ∑ i, w i*t i) :
    (∑ i, w i * J (t i)) - J x ≤ min (((∑ i, w i*t i)-x)/2) 1 := by
  have hn := hx.trans he
  apply le_min
  · have h := (J_average w t hw ht hu).trans (J_le_tangent hx hn)
    linarith only [h,mul_le_mul_of_nonneg_right (slope_cap hx) (sub_nonneg.mpr he)]
  apply sub_le_self _ (J_nn hx) |>.trans
  exact (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (J_cap (ht i)))).trans_eq hu

end PairCov
end Lieb
