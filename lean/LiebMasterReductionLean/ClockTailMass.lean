module

public import LiebMasterReductionLean.ClockTailBands

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Far
open Panels
def tail (x : ℝ) (n : ℕ) := mix x (low.atAge n) (high.atAge n)

theorem tail_le {x Y : ℝ} (hx : validShape x) (hY : 1 < Y) (n : ℕ) :
    tail x n ≤ gain x (coefficient n) Y := by
  have ht := normalized hx
  have hh := blend_le ht (Limits.good low_valid n Y hY) (Limits.good high_valid n Y hY)
  refine hh.trans ?_
  change blend (shape x) (gain left _ _) (gain 1 _ _) ≤ _
  have hp : 0 < left := by norm_num [left]
  have hy := zero_lt_one.trans hY
  have hl := log_blend ht hp zero_lt_one
  rw [show blend (shape x) left 1 = x from reconstruct x,Real.log_one] at hl
  unfold gain
  rw [Real.log_mul hp.ne' hy.ne',one_mul,Real.log_mul hx.pos.ne' hy.ne']
  have he : blend (shape x) left 1 = x := reconstruct x
  unfold blend at hl he ⊢
  linarith only [hl,congrArg (fun t => coefficient n*t*J (Y-1)) he]

def cost (n : ℕ) := (1-ρ^5) * 4 * scale n^3 / (1-ρ^3)
def Ramp.total (r : Ramp) (n : ℕ) := r.c * survive n + r.m * cost n

theorem cost_sum (l : ℕ) :
    HasSum (fun n => mass (n+l)*coefficient (n+l)) (cost l) := by
  have he := (hasSum_geometric_of_lt_one (pow_nonneg rho_pos.le 3)
    (by norm_num [ρ] : ρ^3 < 1)).mul_left ((1-ρ^5)*4*scale l^3)
  rw [← div_eq_mul_inv] at he
  refine he.congr_fun fun n => ?_
  have hp := scale_pos l
  have hh := scale_pos n
  rw [mass,coefficient,survive,scale_add,show (ρ^3)^n = scale n^3 by
    rw [scale,← pow_mul,← pow_mul,mul_comm]]
  field_simp

theorem mass_shift (l : ℕ) : HasSum (fun n => mass (n+l)) (survive l) := by
  have hh := mass_sum.mul_left (survive l)
  rw [mul_one] at hh
  exact hh.congr_fun fun n => by rw [add_comm n,mass_add]

theorem Ramp.sum (r : Ramp) (l : ℕ) :
    HasSum (fun n => mass (n+l)*r.eval (coefficient (n+l))) (r.total l) := by
  refine (((mass_shift l).mul_left r.c).add ((cost_sum l).mul_left r.m)).congr_fun fun n => ?_
  unfold eval
  ring

end Far

end Clock
end Lieb
