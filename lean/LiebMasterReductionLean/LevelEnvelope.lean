module

public import LiebMasterReductionLean.LevelCorrection

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real Panels
/-- A scalar lower bound has to hold even when the geometric mean
of the variances exceeds its prescribed lower bound. -/
def Schedule.Fits (s : Schedule) : Prop :=
  ∀ x, validShape x → ∀ n t Y, 0 ≤ t → 1 < Y →
    x+s.k n * threshold x+t ≤ x*Y → s.F x n t ≤ gain x (s.k n) Y

variable {x k t Y : ℝ} {u : Fin 4 → ℝ}

theorem validShape.pos (hx : validShape x) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
theorem validShape.floor (hx : validShape x) : 1 ≤ threshold x := by
  rw [threshold,le_min_iff]
  constructor <;> linarith only [hx.1,hx.2]

def middle (u : Fin 4 → ℝ) := exp ((∑ i, log (1+u i))/4)

theorem middle_log (u : Fin 4 → ℝ) : 4 * log (middle u) = ∑ i, log (1+u i) := by
  rw [middle,Real.log_exp]; ring

theorem middle_lower (hx : validShape x) (hk : 0 < k) (ht : 0 ≤ t)
    (hu : ∀ i, 0 < u i) (he : (x+k*threshold x+t)^4 ≤ ∏ i, x*(1+u i)) :
    1 < middle u ∧ x+k*threshold x+t ≤ x * middle u := by
  have hp := hx.pos
  have hl := hx.floor
  have hh := zero_lt_one.trans_le hl
  have hv := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_prod (fun i _ => by have := hu i; positivity)] at hv
  simp_rw [Real.log_mul hp.ne' ((show ∀ i, 1+u i ≠ 0 from fun i => by have := hu i; positivity) _)] at hv
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  norm_num only [Nat.cast_ofNat] at hv
  have hm : 0 < middle u := exp_pos _
  have hb : x+k*threshold x+t ≤ x*middle u := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul hp.ne' hm.ne']
    linarith only [hv,middle_log u]
  exact ⟨lt_of_mul_lt_mul_left (by linarith only [hb,ht,mul_pos hk hh] :
    x*1 < x*middle u) hp.le,hb⟩

theorem single_gain {v : ℝ} (hx : 0 < x) (hk : 0 ≤ k) (hy : 1 < Y) (hv : 0 < v) :
    gain x k Y + tilt x k Y*(log (1+v)-log Y) ≤ 4*(phi v - k*x*J v + log x) := by
  refine (gain_support hx hk hy (by linarith : 1 < 1+v)).trans ?_
  rw [gain,add_sub_cancel_left,Real.log_mul hx.ne' (by positivity)]
  have hh := phi_large hv.le
  unfold floorLarge at hh
  linarith only [hh]

end Levels
end Lieb
