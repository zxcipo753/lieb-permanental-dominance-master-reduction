module

public import LiebMasterReductionLean.LevelSignal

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

theorem v_shift (hl : G.level i = G.level j + m) :
    G.v i = G.v j * scale m^4 := by
  simp only [v,Function.comp_apply,weight,hl,scale_add,mul_pow]

theorem forward (hl : G.level i = G.level j + m) :
    G.p i j * G.r i * scale m^4 = G.N i j := by
  have hh := G.p_eq i j
  rw [G.v_shift hl] at hh
  exact mul_right_cancel₀ (G.v_pos j).ne' (by linarith only [hh])

theorem reverse (hl : G.level i = G.level j + m) :
    G.p j i * G.r j = G.N i j * scale m^4 := by
  have hh := G.p_eq j i
  rw [G.v_shift hl,G.sym.apply i j] at hh
  exact mul_right_cancel₀ (G.v_pos j).ne' (by linarith only [hh])

theorem light (hi : G.level i ≠ 0) (hl : G.level i = G.level j + m) :
    √(G.N i j) ≤ 0.837*scale m^2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [← G.forward hl]
  have hr : G.p i j * G.r i ≤ 0.837^2 :=
    (mul_le_of_le_one_left (G.r_pos i).le (G.p_le i j)).trans ((G.r_cap hi).trans (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg (scale_pos m).le 4)]

theorem weak_signal (hl : G.level i = G.level j + m) (he : G.N i j ≠ 0) :
    0.831*scale m^2*(√(G.p i j))⁻¹ ≤ G.signal i j := by
  have hp := G.p_pos he
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  apply le_of_sq_le_sq _ (mul_nonneg (G.signal_nn _ _) (Real.sqrt_nonneg _))
  rw [mul_pow (G.signal i j),Real.sq_sqrt hp.le]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← sq,G.signal_sq,← G.forward hl]
  linarith only [mul_le_mul_of_nonneg_right (G.r_sqrt i) (mul_nonneg hp.le (sq_nonneg (scale m^2)))]

theorem strong_signal (hi : G.level i ≠ 0) (hl : G.level i = G.level j + m)
    (he : G.N i j ≠ 0) : 0.826*G.factor j/scale m^6 ≤ G.signal j i := by
  have ht := G.signal_product (i:=j) (j:=i) (by rw [G.sym.apply i j]; exact he)
  rw [G.v_shift hl,G.sym.apply i j] at ht
  have hh : G.signal j i * √(G.N i j) * scale m^4 = G.r j :=
    mul_right_cancel₀ (G.v_pos j).ne' (by linarith only [ht])
  rw [div_le_iff₀ (pow_pos (scale_pos _) _)]
  linarith only [G.factor_lower j, G.factor_pos j, hh,
    mul_le_mul_of_nonneg_left (G.light hi hl) (mul_nonneg (G.signal_nn j i)
      (pow_nonneg (scale_pos m).le 4))]

end Net

end Levels
end Lieb
