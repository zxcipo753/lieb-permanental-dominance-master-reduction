module

public import LiebMasterReductionLean.PairLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount

set_option maxHeartbeats 1600000 in
theorem first {x : ℝ} (hl : 0.59 ≤ x) (hu : x ≤ 1) : 0.175 ≤ gain x 0.8 := by
  have hx : 0 < x := by linarith
  refine le_trans ?_ (bound_le hx hu (by norm_num) (by norm_num))
  let y := (x+1.2*(1+0.8))/4
  have hy : 0 < y := by unfold y; positivity
  have ht : (bound x 0.8 - 0.175) * (x*(x+1)*y*(y+1)) =
      (5273791649877/5931837491200)*(x-0.59)^0*(1-x)^6 +
      (7107467040436859/444887811840000)*(x-0.59)^1*(1-x)^5 +
      (18381086226441681/231712402000000)*(x-0.59)^2*(1-x)^4 +
      (31560286083783457/173784301500000)*(x-0.59)^3*(1-x)^3 +
      (248939461124503/1158562010000)*(x-0.59)^4*(1-x)^2 +
      (591493072511/4634248040)*(x-0.59)^5*(1-x)^1 +
      (3492156169/115856201)*(x-0.59)^6*(1-x)^0 := by
    unfold bound lower y
    field_simp
    ring
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < x*(x+1)*y*(y+1))
  rw [ht]
  have := sub_nonneg.mpr hl
  have := sub_nonneg.mpr hu
  positivity

set_option maxHeartbeats 1600000 in
theorem second {x : ℝ} (hl : 0.59 ≤ x) (hu : x ≤ 1) : 0.36 ≤ gain x 1 := by
  have hx : 0 < x := by linarith
  refine le_trans ?_ (bound_le hx hu (by norm_num) (by norm_num))
  let y := (x+1.2*(1+1))/4
  have hy : 0 < y := by unfold y; positivity
  have ht : (bound x 1 - 0.36) * (x*(x+1)*y*(y+1)) =
      (499809681488371169/30400667142400000)*(x-0.59)^0*(1-x)^6 +
      (9780161740135567439/91202001427200000)*(x-0.59)^1*(1-x)^5 +
      (219183668508506889/760016678560000)*(x-0.59)^2*(1-x)^4 +
      (47053922252729783/114002501784000)*(x-0.59)^3*(1-x)^3 +
      (63252484617333/190004169640)*(x-0.59)^4*(1-x)^2 +
      (5455573148525/38000833928)*(x-0.59)^5*(1-x)^1 +
      (122655232875/4750104241)*(x-0.59)^6*(1-x)^0 := by
    unfold bound lower y
    field_simp
    ring
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < x*(x+1)*y*(y+1))
  rw [ht]
  have := sub_nonneg.mpr hl
  have := sub_nonneg.mpr hu
  positivity

set_option maxHeartbeats 1600000 in
theorem third {x : ℝ} (hl : 0.59 ≤ x) (hu : x ≤ 1) : 0.55 ≤ gain x 1.2 := by
  have hx : 0 < x := by linarith
  refine le_trans ?_ (bound_le hx hu (by norm_num) (by norm_num))
  let y := (x+1.2*(1+1.2))/4
  have hy : 0 < y := by unfold y; positivity
  have ht : (bound x 1.2 - 0.55) * (x*(x+1)*y*(y+1)) =
      (4363401492892638461/152003335712000000)*(x-0.59)^0*(1-x)^6 +
      (78596054475611459611/456010007136000000)*(x-0.59)^1*(1-x)^5 +
      (6122447481133136/14844075753125)*(x-0.59)^2*(1-x)^4 +
      (888942633380944817/1781289090375000)*(x-0.59)^3*(1-x)^3 +
      (14932382887537397/47501042410000)*(x-0.59)^4*(1-x)^2 +
      (17445089492899/190004169640)*(x-0.59)^5*(1-x)^1 +
      (36622425581/4750104241)*(x-0.59)^6*(1-x)^0 := by
    unfold bound lower y
    field_simp
    ring
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < x*(x+1)*y*(y+1))
  rw [ht]
  have := sub_nonneg.mpr hl
  have := sub_nonneg.mpr hu
  positivity


end Discount
end Lieb
