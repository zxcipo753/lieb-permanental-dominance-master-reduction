module

public import LiebMasterReductionLean.WeakCriterion
public import LiebMasterReductionLean.WeakShiftTail

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
variable {s L c d r u v : ℝ}

theorem tail_signal (h : Data s L c d r u v) (hr : 3 ≤ r) :
    (L+k s*(1+s)+1.45)^2 ≤ signal s L d r := by
  have hs := h.pos
  have hk := k_pos hs
  have hl := h.hl
  have hL : 0 < L := by linarith
  have h₁ : L+k s*(1+s) ≤ L+k s+base s d := by
    unfold base
    linarith only [mul_le_mul_of_nonneg_left h.H_lower hk.le]
  have h₂ := mul_le_mul_of_nonneg_left hr (show 0 ≤ L+k s by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h.hi hk.le
  unfold signal
  linarith only [hl,hk,h₂,h₃,pow_le_pow_left₀ (by positivity) h₁ 2]

theorem tail (h : Data s L c d r u v) (hr : 3 ≤ r) :
    radialOK s L d r := by
  have hs := h.pos
  have hk := k_pos hs
  refine ⟨L+k s*(1+s)+1.45,?_,tail_signal h hr,?_⟩
  · linarith only [h.hh,show 0 < k s*(1+s) by positivity]
  rcases le_total s 0.4 with h'|h'
  · exact Transition.shift0 h.hl h.hh h.lo h'
  · exact Transition.shift1 h.hl h.hh h' h.hi

end WeakAxis
end Lieb
