module

public import LiebMasterReductionLean.LevelDistance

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
variable {m : ℕ}

theorem balance (hl : G.level i = G.level j + m) :
    G.amount i j * G.r i * scale m^3 = G.amount j i * G.r j := by
  rw [amount,amount,hl,survive_add,show survive m = scale m^5 by rfl]
  calc
    _ = survive (G.level j)*(G.p i j*G.r i*scale m^4)*scale m^4 := by ring
    _ = _ := by rw [G.forward hl,mul_assoc (survive _) (G.p j i),G.reverse hl]; ring

theorem weighted (hi : G.level i ≠ 0) (hl : G.level i = G.level j + m)
    {W : ℝ} (hw : 0 ≤ W) :
    G.amount j i * (G.factor j * (0.988*W/scale m^3)) ≤ G.amount i j * W := by
  have h₁ := mul_le_mul_of_nonneg_left (G.factor_lower j) (G.amount_nn j i)
  have h₂ := mul_le_mul_of_nonneg_left (G.r_cap hi)
    (mul_nonneg (G.amount_nn i j) (pow_nonneg (scale_pos m).le 3))
  have hh : G.amount j i*G.factor j*0.988 ≤ G.amount i j*scale m^3 :=
    by linarith only [G.balance hl,h₁,h₂]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (pow_pos (scale_pos m) 3)]
  linarith only [mul_le_mul_of_nonneg_right hh hw]

theorem recovery (he : G.N i j ≠ 0) :
    0.092 * (1-G.p i j) ≤ 0.19*log (√(G.p i j))⁻¹ := by
  have hp := G.p_pos he
  rw [Real.log_inv,Real.log_sqrt hp.le]
  linarith only [Real.log_le_sub_one_of_pos hp,G.p_le i j]

theorem at_least_one (i j : ι) (he : G.N i j ≠ 0) : 1 ≤ (√(G.p i j))⁻¹ :=
  one_le_inv₀ (Real.sqrt_pos.mpr (G.p_pos he)) |>.mpr
    (Real.sqrt_le_one.mpr (G.p_le i j))

end Net

end Levels
end Lieb
