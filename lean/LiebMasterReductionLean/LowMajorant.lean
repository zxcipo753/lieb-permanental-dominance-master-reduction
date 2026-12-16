module

public import LiebMasterReductionLean.LowWeighted
public import LiebMasterReductionLean.QuadraticLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal

variable {s b : ℝ} {u : Fin d → ℝ}
theorem log_chord {x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hh : x ≤ 1/4) :
    4*x * log (1+s/4) ≤ log (1+s*x) := by
  have he := WeakAxis.log_mix (show 0 < 1+s/4 by positivity) zero_lt_one
    (show 0 ≤ 4*x by positivity) (show 0 ≤ 1-4*x by linarith) (by ring)
  rw [log_one,mul_zero,add_zero,show 4*x*(1+s/4)+(1-4*x)*1 = 1+s*x by ring] at he
  exact he

theorem majorization (hs : 0 ≤ s) (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, u i ≤ 1/4)
    (hb : 0 ≤ b) (he : b+∑ i, u i = 3/4) :
    exp (-(b*s))*(∏ i, (1+s*u i))⁻¹ ≤ ((1+s/4)^3)⁻¹ := by
  have hp (i) : 0 < 1 + s*u i := by have := hu i; positivity
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => log_chord hs (hu i) (hc i)
  rw [← Finset.sum_mul,← Finset.mul_sum] at hh
  have hl : 4*b*log (1+s/4) ≤ b*s := by
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < 1+s/4 by positivity)) hb]
  rw [Real.exp_neg,← mul_inv]
  have hP := Finset.prod_pos (s:=Finset.univ) fun i _ => hp i
  refine inv_anti₀ (by positivity) ((Real.log_le_log_iff (by positivity) (by positivity)).mp ?_)
  rw [Real.log_mul (exp_pos _).ne' hP.ne',Real.log_exp,Real.log_prod
    (fun i _ => (hp i).ne'),Real.log_pow]
  push_cast
  linarith only [hl,hh,congrArg (· * log (1+s/4)) he]

def affine (b : ℝ) (M : Square d) : Weight d := fun z => b + quad M z

theorem diagonal_compare (h : Cone d H) (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, u i ≤ 1/4)
    (hb : 0 ≤ b) (he : b+∑ i, u i = 3/4) : Compare H (affine b (diagReal u)) := by
  intro s hs
  obtain ⟨m,hm,hl⟩ := weighted_diag (fun i => mul_nonneg hs (hu i)) h
  refine ⟨exp (-(b*s))*m,(hm.mul _).change ?_ rfl,?_⟩
  · intro z
    have ht : quad (diagReal (fun i => s*u i)) z = quad (diagReal u) z * s := by
      rw [diag_quad,diag_quad,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [affine,add_mul,neg_add,exp_add,ht]
    ring
  refine (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (majorization hs hu hc hb he) (expected_nn h)

end Low
end Lieb
