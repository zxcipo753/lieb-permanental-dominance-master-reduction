module

public import LiebMasterReductionLean.GainFloor

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Panels

open Real

/-- The first six exponential terms after clearing denominators. -/
def denom (x : ℝ) :=
  let t := x*(1+x)
  120*t^5 + 120*t^4 + 60*t^3 + 20*t^2 + 5*t + 1

def beta (x : ℝ) := 1/(x*(1+x))
def density (x : ℝ) := exp (-beta x)

def extra (w : ℝ) := w^4 * (1-w)^2 *
  (35 + 191*w - 780*w^2 + 1737*w^3 - 1025*w^4) / 100

def primitive (w : ℝ) :=
  (194040*w^5 + 559020*w^6 - 4462920*w^7 + 12085920*w^8 -
    16259320*w^9 + 10497564*w^10 - 2583000*w^11) / 2772000

def derivative (w : ℝ) := w + w^2/2 - w^4/2 + extra w

theorem primitive_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ primitive (1/(1+x)) := by
  have h : primitive (1/(1+x)) =
      (31304 + 344344*x + 1721720*x^2 + 3705240*x^3 + 1242780*x^4 +
      1723260*x^5 + 194040*x^6) / (2772000*(1+x)^11) := by
    unfold primitive
    field_simp
    ring
  rw [h]
  positivity

theorem denom_pos {x : ℝ} (hx : 0 ≤ x) : 0 < denom x := by
  unfold denom
  dsimp only
  positivity

theorem density_upper {x : ℝ} (hx : 0 < x) :
    density x * denom x ≤ 120 * (x*(1+x))^5 := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ beta x by unfold beta; positivity) 6
  rw [density,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  unfold denom beta
  norm_num [Finset.sum_range_succ,Nat.factorial]
  field_simp
  exact le_of_eq (by ring)

theorem low_terms {x : ℝ} (hx : 0 ≤ x) :
    497*x^4 + 454*x^5 ≤ 130*x^3 + 3825*x^6 + 30240*x^7 + 105375*x^8 := by
  rcases le_total x (21/100) with h|h
  · have h1 := mul_le_mul_of_nonneg_left h (pow_nonneg hx 3)
    have h2 := mul_le_mul_of_nonneg_left h (pow_nonneg hx 4)
    linarith only [h1,h2,pow_nonneg hx 3,pow_nonneg hx 6,pow_nonneg hx 7,pow_nonneg hx 8]
  · have h1 := mul_le_mul_of_nonneg_left h (pow_nonneg hx 4)
    have h2 := mul_le_mul_of_nonneg_left h (pow_nonneg hx 5)
    have h3 := mul_le_mul_of_nonneg_left h (pow_nonneg hx 6)
    have h4 := mul_le_mul_of_nonneg_left h (pow_nonneg hx 7)
    linarith only [h1,h2,h3,h4,pow_nonneg hx 3,pow_nonneg hx 4]

set_option maxHeartbeats 1800000 in
theorem derivative_polynomial {x : ℝ} (hx : 0 ≤ x) :
    x^2 * (120 * (x*(1+x))^5) ≤ (x^2-1+derivative (1/(1+x))) * denom x := by
  have he : 100*(1+x)^10*((x^2-1+derivative (1/(1+x))) * denom x -
      x^2 * (120 * (x*(1+x))^5)) =
      8*x^2 + 130*x^3 - 497*x^4 - 454*x^5 + 3825*x^6 + 30240*x^7 +
      105375*x^8 + 203750*x^9 + 206430*x^10 + 77220*x^11 - 18600*x^12 +
      10820*x^13 + 42660*x^14 + 18720*x^15 + 200*x^16 := by
    unfold derivative extra denom
    dsimp only
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 100*(1+x)^10)
  rw [he]
  linarith only [low_terms hx, mul_nonneg (pow_nonneg hx 10) (sq_nonneg (1-x^2)),
    sq_nonneg x, pow_nonneg hx 9, pow_nonneg hx 10, pow_nonneg hx 11,
    pow_nonneg hx 13, pow_nonneg hx 14, pow_nonneg hx 15, pow_nonneg hx 16]

theorem derivative_bound {x : ℝ} (hx : 0 < x) :
    x^2 * density x ≤ x^2-1+derivative (1/(1+x)) := by
  apply le_of_mul_le_mul_right _ (denom_pos hx.le)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (density_upper hx) (sq_nonneg x)).trans
    (derivative_polynomial hx.le)

end Panels
end Lieb
