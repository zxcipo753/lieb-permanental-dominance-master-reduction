module

public import LiebMasterReductionLean.FifthScale

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five

open Reveal
variable {b : ℕ} {A : Pack 5 b} {u : Fin b → ℝ}

theorem packet_unit (hu : ∀ r, A r r = 1) (i : Fin b) : packetQ A i = 1 := by
  simp [packetQ, block, hu]

theorem packet_lower (hA : A.PosSemidef) (hu : ∀ r, A r r = 1) (i : Fin b) :
    1 ≤ packetP A i := (packet_unit hu i).ge.trans (packet_sandwich hA i).2

theorem allowance_case (hA : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (i : Fin b) : ratio A i * packetP A i ^ (2/5 : ℝ) ≤ 1 ∨ ratio A i ≤ 5/8 := by
  have hp := lt_of_lt_of_le zero_lt_one (packet_lower hA hu i)
  unfold ratio allowance
  rw [packet_unit hu, Real.one_rpow, mul_one]
  rcases le_total (5 * packetP A i / 8) (packetP A i ^ (3/5 : ℝ)) with h|h
  · left
    rw [max_eq_left h, div_mul_eq_mul_div, ← Real.rpow_add hp,
      show (3/5:ℝ) + 2/5 = 1 by norm_num, Real.rpow_one, div_self hp.ne']
  right
  rw [max_eq_right h, div_le_iff₀ hp]
  linarith

/-- The specific analytic estimate still required by this proof.
B is the excess internal load. The off-diagonal loads and all constants
are fixed functions of the Gram entries. -/
def HasScales (A : Pack 5 b) : Prop :=
    ∃ B u : Fin b → ℝ, (∀ i, 0 < u i) ∧
      (∀ i, 0 ≤ B i ∧ 73/100 * packetP A i ^ (2/5 : ℝ) ≤ 1 + B i) ∧
      (∑ i, Real.log (1 + (B i + externalLoad A u i)^2 / 2)) ≤ 4/5 * Real.log A.permanent.re

def BalancedBound : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ A : Pack 5 b, A.PosSemidef → (∀ r, A r r = 1) → HasScales A

theorem row_cost {p : Perm (Fin b) → ℝ} (h : Law p (quinticPrice A))
    (hA : A.PosSemidef) (hu : ∀ r, A r r = 1) (hv : ∀ i, 0 < u i)
    (i : Fin b) (hf : home p i ≤ ratio A i) {B : ℝ}
    (hb : 0 ≤ B ∧ 73/100 * packetP A i ^ (2/5 : ℝ) ≤ 1 + B) :
    cost (scaled A u i i) (moving (scaled A u) i) (home p i) ≤
      Real.log (1+(B + externalLoad A u i)^2/2) / 2 := by
  have hp := fun k => lt_of_lt_of_le zero_lt_one (packet_lower hA hu k)
  have hl := scaled_law h hp hv
  have hr : 0 < ratio A i := div_pos
    ((show 0 < 5*packetP A i/8 by have := hp i; positivity).trans_le (le_max_right _ _)) (hp i)
  have hy := Real.rpow_pos_of_pos (hp i) (2/5 : ℝ)
  have he : ratio A i ≤ 1 := (div_le_one (hp i)).mpr (allowance_le_p hA i)
  have hs : 0 ≤ externalLoad A u i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (edgeLoad_nonneg _) (div_pos (hv j) (hv i)).le
  have hm := pow_le_pow_left₀ (moving_nonneg hl.entries i) (scaled_sum hA hp hv i) 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hm
  rw [scaled_diagonal hp hv i]
  exact fixed_point (home_nonneg h i) hf he hy (mul_pos hr hy) hb.1 hs hb.2 hm
    (home_dichotomy hl i).2 (allowance_case hA hu i)

theorem unit_step {A : Pack 5 (b+1)} (hbal : HasScales A) (hA : A.PosSemidef)
    (hu : ∀ r, A r r = 1)
    (ih : ∀ i, (quinticPrice (deletePacket A i)).permanent ≤ (deletePacket A i).permanent.re) :
    (quinticPrice A).permanent ≤ A.permanent.re := by
  by_contra! hf
  have hp := packets_positive_of_failure hA hf
  have hpos := value_positive hA hp Finset.univ
  rw [value_univ] at hpos
  have hz := hpos.trans hf
  have h := gibbs_law (price_nonneg hA) hz
  obtain ⟨B,v,hv,hB,he⟩ := hbal
  have ht := (reveal_first (scaled_law h hp hv)).trans (Finset.sum_le_sum fun i _ =>
    row_cost h hA hu hv i (fixed_probability hA hf i (ih i)).le (hB i))
  rw [← Finset.sum_div] at ht
  have hs := objective_shift h hA hp hv
  rw [log_permanent (price_nonneg hA) hz] at hs
  linarith only [he, ht, hs, Real.log_lt_log hpos hf]

theorem unit_upper (hbal : BalancedBound) (hA : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    (quinticPrice A).permanent ≤ A.permanent.re := by
  induction b with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ b ih =>
    apply unit_step (hbal _ (by omega) A hA hu) hA hu
    exact fun i => ih (delete_psd hA i) (fun _ => hu _)

end Five
end Lieb
