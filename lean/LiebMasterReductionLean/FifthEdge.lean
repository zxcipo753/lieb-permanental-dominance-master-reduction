module

public import LiebMasterReductionLean.DeleteStep

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five

variable {b : ℕ}

/-- Square of the row-bound constant. -/
def rowConstant (C : Square 5) : ℝ := if ‖C.det‖ ≤ ‖C.permanent‖ then 576/125 else 1

theorem rowConstant_pos (C : Square 5) : 0 < rowConstant C := by
  unfold rowConstant
  split <;> norm_num

theorem rowConstant_ineq (C : Square 5) :
    32 * rowConstant C ^ 2 ≤ (1 + edgeRate C)^2 := by
  unfold rowConstant edgeRate
  split <;> norm_num

def edgeLoad (C : Square 5) : ℝ := (maxPD C ^ 2 / rowConstant C) ^ (1/5 : ℝ)

theorem edgeLoad_nonneg (C : Square 5) : 0 ≤ edgeLoad C :=
  Real.rpow_nonneg (div_nonneg (sq_nonneg _) (rowConstant_pos _).le) _

theorem edgeLoad_pow (C : Square 5) : edgeLoad C ^ 5 = maxPD C ^ 2 / rowConstant C := by
  rw [edgeLoad, one_div, show (5 : ℝ) = ↑(5 : ℕ) by norm_num]
  exact Real.rpow_inv_natCast_pow (div_nonneg (sq_nonneg _) (rowConstant_pos _).le) (by decide)

theorem edge_polynomial (C : Square 5) {m : ℝ} (hm : 0 < m) (he : maxPD C^2 ≤ m) :
    32 * rowConstant C^2 * (maxPD C ^ 2)^3 ≤
      m^3 * (1 + edgeRate C * (maxPD C / Real.sqrt m)^2)^2 := by
  let t := maxPD C ^ 2 / m
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) hm.le
  have hu : t ≤ 1 := (div_le_one hm).mpr he
  have hc : 0 ≤ edgeRate C := le_trans (by norm_num) (edgeRate_lower C)
  have hx : (1 + edgeRate C) * t ≤ 1 + edgeRate C * t := by linarith only [hu]
  have h : 32 * rowConstant C ^ 2 * t ^ 3 ≤ (1 + edgeRate C * t)^2 := by
    calc
      _ ≤ (1 + edgeRate C)^2 * t^2 :=
        mul_le_mul (rowConstant_ineq C) (pow_le_pow_of_le_one ht hu (by decide))
          (pow_nonneg ht _) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hx _
  rw [div_pow, Real.sq_sqrt hm.le]
  have heq : maxPD C^2 = t*m := (div_mul_cancel₀ _ hm.ne').symm
  calc
    _ = m^3 * (32 * rowConstant C^2 * t^3) := by rw [heq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

def base (p : ℝ) := p ^ (3/10 : ℝ)

theorem base_ten {p : ℝ} (hp : 0 < p) : base p ^ 10 = p ^ 3 := by
  rw [base, ← Real.rpow_mul_natCast hp.le]
  norm_num

theorem edge_estimate (C : Square 5) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : maxPD C ^ 2 ≤ p*q) :
    maxPD C / (base p * base q * Real.exp (Real.log
      (1 + edgeRate C * (maxPD C / Real.sqrt (p*q)) ^ 2) / 5)) ≤ edgeLoad C / Real.sqrt 2 := by
  let d := 1 + edgeRate C * (maxPD C / Real.sqrt (p*q))^2
  have hc : 0 ≤ edgeRate C := le_trans (by norm_num) (edgeRate_lower C)
  have hd : 0 < d := by unfold d; positivity
  have hb := rowConstant_pos C
  have h₁ : Real.exp (Real.log d / 5)^10 = d^2 := by
    rw [← Real.exp_natCast_mul, show (↑(10 : ℕ) : ℝ) * (Real.log d / 5) =
      ↑(2 : ℕ) * Real.log d by norm_num; ring, Real.exp_natCast_mul, Real.exp_log hd]
  have h₂ : edgeLoad C ^ 10 = (maxPD C^2 / rowConstant C)^2 := by
    rw [show 10 = 5*2 by decide, pow_mul, edgeLoad_pow]
  have h₃ : Real.sqrt 2 ^ 10 = 32 := by
    rw [show 10 = 2*5 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb₁ : 0 < base p := Real.rpow_pos_of_pos hp _
  have hb₂ : 0 < base q := Real.rpow_pos_of_pos hq _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0)
    (mul_nonneg (edgeLoad_nonneg _) (by positivity))
  change (maxPD C * Real.sqrt 2)^10 ≤ (edgeLoad C * (base p * base q * Real.exp (Real.log d / 5)))^10
  rw [mul_pow, h₃, mul_pow, h₂, mul_pow, h₁, mul_pow, base_ten hp, base_ten hq, ← mul_pow,
    div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hx : 32 * rowConstant C^2 * (maxPD C ^ 2)^3 ≤ (p*q)^3 * d^2 :=
    edge_polynomial C (mul_pos hp hq) he
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (maxPD C ^ 2))]

end Five
end Lieb
