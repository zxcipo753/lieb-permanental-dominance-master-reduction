module

public import LiebMasterReductionLean.LevelSchedule

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
namespace Net
variable {ι : Type} [Fintype ι] (G : Net ι) {i j k : ι}
def signal (i j : ι) := √(G.N i j) / G.p i j
def amount (i j : ι) := survive (G.level i) * G.p i j
def factor (j : ι) := max 1 (G.r j / 0.7)

theorem signal_nn (i j : ι) : 0 ≤ G.signal i j :=
  div_nonneg (Real.sqrt_nonneg _) (G.p_nonneg _ _)
theorem amount_nn (i j : ι) : 0 ≤ G.amount i j :=
  mul_nonneg (survive_pos _).le (G.p_nonneg _ _)
theorem factor_one (j : ι) : 1 ≤ G.factor j := le_max_left _ _
theorem factor_pos (j : ι) : 0 < G.factor j := zero_lt_one.trans_le (G.factor_one j)
theorem factor_lower (j : ι) : 0.7*0.988*G.factor j ≤ G.r j := by
  rw [factor,mul_max_of_nonneg _ _ (by norm_num : 0 ≤ (0.7:ℝ)*0.988),max_le_iff]
  constructor
  · rw [mul_one]; exact G.r_floor _
  have hp := G.r_pos j
  rw [show (0.7:ℝ) = 7/10 by norm_num]
  linarith
theorem signal_eq (i j : ι) : G.p i j * G.signal i j = √(G.N i j) := by
  by_cases he : G.p i j = 0
  · rw [he,zero_mul,(G.p_zero _ _).mp he,Real.sqrt_zero]
  exact mul_div_cancel₀ _ he
theorem p_pos (he : G.N i j ≠ 0) : 0 < G.p i j :=
  (G.p_nonneg _ _).lt_of_ne fun e => he ((G.p_zero _ _).mp e.symm)
theorem signal_sq (i j : ι) :
    (G.signal i j)^2 * G.p i j^2 = G.N i j := by
  rw [← mul_pow,mul_comm,G.signal_eq,Real.sq_sqrt (G.nn _ _)]
theorem signal_product (he : G.N i j ≠ 0) :
    G.signal i j * √(G.N i j) * G.v j = G.r i * G.v i := by
  apply mul_left_cancel₀ (G.p_pos he).ne'
  rw [G.p_eq,← mul_assoc,← mul_assoc,G.signal_eq,← sq,Real.sq_sqrt (G.nn _ _)]
theorem signal_strong (hi : G.level i = 0) (hj : G.level j = 0) (he : G.N i j ≠ 0) :
    max (√(G.r i)) (G.r i) ≤ G.signal i j := by
  have hh := G.signal_product he
  rw [G.v_one hi,G.v_one hj,mul_one,mul_one] at hh
  apply max_le
  · refine Real.sqrt_le_iff.mpr ⟨G.signal_nn _ _,?_⟩
    rw [← hh,← G.signal_eq,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (G.signal_nn _ _) (G.p_le _ _))
      (G.signal_nn _ _)
  rw [← hh]
  exact mul_le_of_le_one_right (G.signal_nn _ _)
    (Real.sqrt_le_one.mpr (G.cap _ _))

end Net

end Levels
end Lieb
