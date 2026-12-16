module

public import LiebMasterReductionLean.WeakPolynomials

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
variable {s d L : ℝ}

theorem g_pos (s : ℝ) : 0 < g s := by unfold g; positivity
theorem f_pos (s : ℝ) : 0 < f s := by unfold f; positivity

theorem phi_bound (hs : s ≤ 0.86) : s^2 ≤ phi s*g s := by
  have h := g_lower s
  rw [phi,min_eq_left (by linarith : s ≤ 1),← sq,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg s)

namespace Params
variable (h : Params s d)
include h

theorem budget_cap :
    (H s d-beta s d*d)*(1+s+d) ≤ 40/3*phi s := by
  have hs := h.pos
  have hd := h.dp
  have hf := f_pos s
  have hg := g_pos s
  have h₀ : H s d-beta s d*d ≤ s*f s :=
    (sub_le_self _ (mul_nonneg h.beta_pos.le hd.le)).trans h.H_upper
  have h₁ : 1+s+d ≤ 1+1.6*s := by linarith [h.ratio]
  refine (mul_le_mul h₀ h₁ (by positivity) (by positivity)).trans ?_
  apply le_of_mul_le_mul_right _ hg
  have hc := clip_poly h.lo h.hi
  change 0 ≤ 40/3*s-f s*g s*(1+1.6*s) at hc
  linarith only [phi_bound h.hi,mul_nonneg hs.le hc]

theorem ratio_base :
    2*s*H s d * H s d ≤ 0.09*(1+2*s)*(85/6*phi s-H s d) := by
  have hs := h.pos
  have hf := f_pos s
  have hg := g_pos s
  have hp := h.H_pos
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul h.H_upper h.H_upper hp.le (by positivity)) (by positivity : 0 ≤ 2*s)
  rw [← mul_assoc] at h₁
  refine h₁.trans ?_
  apply le_of_mul_le_mul_right _ hg
  have hc := ratio_poly h.lo h.hi
  change 0 ≤ 0.09*(1+2*s)*(85/6*s-g s*f s)-2*s^2*f s^2*g s at hc
  linarith only [mul_nonneg hs.le hc,
    mul_le_mul_of_nonneg_left (phi_bound h.hi) (by positivity : 0 ≤ 1+2*s),
    mul_le_mul_of_nonneg_left h.H_upper (by positivity : 0 ≤ (1+2*s)*g s)]

theorem multiplier_ratio (hl : 1 ≤ L) :
    k s*H s d ≤ 0.09*(L+k s)*(85/6*phi s/H s d-1) := by
  have hs := h.pos
  have hk := k_pos hs
  have h₁ : k s*(1+2*s) ≤ 2*s*(L+k s) := by
    linarith only [k_twice h.lo h.hi,mul_le_mul_of_nonneg_left hl hs.le]
  have h₂ := mul_le_mul_of_nonneg_left h.ratio_base (show 0 ≤ L+k s by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (H s d))
  apply le_of_mul_le_mul_right _ h.H_pos
  rw [mul_assoc (0.09*_ : ℝ),sub_mul,div_mul_cancel₀ _ h.H_pos.ne']
  apply le_of_mul_le_mul_left _ (show 0 < 1+2*s by positivity)
  linarith only [h₂,h₃]

theorem rate_pos (hl : 1 ≤ L) :
    0 < 85/6*phi s/H s d-1 := by
  have hk := k_pos h.pos
  exact pos_of_mul_pos_right ((mul_pos hk h.H_pos).trans_le (h.multiplier_ratio hl)) (by linarith)

theorem combined {a b z : ℝ} (hl : 1 ≤ L)
    (htot : k s*H s d+(85/6*phi s/H s d-1)*z ≤ (a+b)/2)
    (hz : 0 ≤ z) (hg : (k s*H s d-z)^2 ≤ a*b) :
    k s*H s d ≤ (a+b)/2 ∧
    (L+k s+k s*H s d)^2 + 1.82*(L+k s)*((a+b)/2-k s*H s d) ≤
      (L+k s+a)*(L+k s+b) := by
  have hn : 0 ≤ L+k s := by linarith [k_pos h.pos]
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (h.rate_pos hl).le hz)).trans htot,by
    linarith only [mul_le_mul_of_nonneg_right (h.multiplier_ratio hl) hz,
      mul_le_mul_of_nonneg_left htot hn,hg,sq_nonneg z]⟩

end Params

end WeakAxis
end Lieb
