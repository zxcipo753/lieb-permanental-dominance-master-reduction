module

public import LiebMasterReductionLean.GeometricLoad

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Panels

open Real

def shape (w : ℝ) := 1-w+w^2
def target (w : ℝ) := w^2+(1-w)^4/2
def correction (w : ℝ) := w^2/2 + w^3/6 - w^5/10

def lower (w : ℝ) :=
  (2*shape w+4*w)*(-log w) + shape w*(-log (target w)) - 4*(1-w)
    + 4*shape w*(correction w-578/1000)

def tangent (c m n w : ℝ) :=
  (2*shape w+4*w)*(m+1-w/c) + shape w*(n+1-target w/target c) - 4*(1-w)
    + 4*shape w*(correction w-578/1000)

theorem target_pos {w : ℝ} (hw : 0 < w) : 0 < target w := by
  unfold target
  positivity

theorem shape_pos (w : ℝ) : 0 < shape w := by
  unfold shape
  linarith only [sq_nonneg (w-1/2)]

theorem log_cut {x l : ℝ} (t : ℝ) (ht : 0 ≤ t) (hu : t < 1)
    (hx : 0 < x) (he : x ≤ (1-t)^32)
    (hl : l ≤ 32 * (∑ k ∈ Finset.range 6, t^(k+1) / (k+1 : ℝ)) - 32 * t^7 / (1-t)) : l ≤ -log x := by
  have hs := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by rwa [abs_of_nonneg ht] : |t| < 1) 6)).2
  rw [abs_of_nonneg ht] at hs
  have hz := Real.log_le_log hx he
  rw [Real.log_pow] at hz
  norm_num only [Nat.cast_ofNat] at hz
  rw [mul_div_assoc] at hl
  linarith only [hs,hz,hl]

theorem lower_tangent {w c m n : ℝ} (hw : 0 < w) (hc : 0 < c)
    (hm : m ≤ -log c) (hn : n ≤ -log (target c)) : tangent c m n w ≤ lower w := by
  have hs := shape_pos w
  have h₁ : m+1-w/c ≤ -log w := by linarith only [hm,Reveal.log_tangent hw hc]
  have h₂ : n+1-target w/target c ≤ -log (target w) := by
    linarith only [hn,Reveal.log_tangent (target_pos hw) (target_pos hc)]
  unfold tangent lower
  exact add_le_add (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ hs.le)) le_rfl) le_rfl

end Panels
end Lieb
