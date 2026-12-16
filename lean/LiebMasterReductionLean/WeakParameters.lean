module

public import LiebMasterReductionLean.DiscountSupport

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
/-- Scalars on the corrected branch. The vanishing minor eigenvalue
already satisfies the unmodified replacement. -/
structure Params (s d : ℝ) : Prop where
  lo : 0.1 ≤ s
  hi : s ≤ 0.86
  dp : 0 < d
  ratio : d ≤ 0.6*s
  cap : d ≤ 0.35

def f (s : ℝ) := 1+s^2/10
def g (s : ℝ) := 1+0.67*s^2
def H (s d : ℝ) := s*f (max (s-2*d) 0)
def eta (s d : ℝ) := g s*d/s^2
def beta (s d : ℝ) := (1-eta s d*H s d)/(1-eta s d*d)

theorem g_lower (s : ℝ) : (1+2*s^2)^(1/3:ℝ) ≤ g s := by
  unfold g
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [root_cube (by positivity)]
  linarith only [sq_nonneg s,pow_nonneg (sq_nonneg s) 2,pow_nonneg (sq_nonneg s) 3]

namespace Params
variable {s d : ℝ} (h : Params s d)
include h

theorem pos : 0 < s := by linarith [h.lo]
theorem ss : s^2 ≤ 0.74 := by nlinarith [h.hi,h.lo]

theorem H_lower : s ≤ H s d := by
  unfold H f
  linarith only [mul_nonneg h.pos.le (sq_nonneg (max (s-2*d) 0))]

theorem H_upper : H s d ≤ s*f s := by
  unfold H f
  have he : max (s-2*d) 0 ≤ s := max_le (by linarith [h.dp]) h.pos.le
  have := h.pos
  gcongr

theorem H_pos : 0 < H s d := h.pos.trans_le h.H_lower

theorem H_small : H s d ≤ 0.93 := by
  refine h.H_upper.trans ?_
  unfold f
  nlinarith [h.hi,h.ss,h.pos]

theorem dH : d < H s d := lt_of_lt_of_le (by linarith [h.ratio,h.pos]) h.H_lower

theorem eta_pos : 0 < eta s d := by
  have := h.pos
  have := h.dp
  unfold eta g
  positivity

theorem eta_cap : eta s d * H s d < 1 := by
  have hs := h.pos
  have hd := h.dp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.H_upper h.eta_pos.le) ?_
  have hu : g s ≤ 1+0.67*0.74 := by unfold g; linarith [h.ss]
  have hv : f s ≤ 1+0.74/10 := by unfold f; linarith [h.ss]
  have hf : 0 ≤ f s := by unfold f; positivity
  have he := mul_le_mul (mul_le_mul hu h.ratio hd.le (by norm_num)) hv hf (by positivity)
  unfold eta
  field_simp
  linarith only [he,hs]

theorem eta_lower : d ≤ eta s d * phi s := by
  have hs := h.pos
  have he := mul_le_mul_of_nonneg_left (g_lower s) h.dp.le
  rw [eta,phi,min_eq_left (by linarith [h.hi] : s ≤ 1)]
  field_simp
  rw [mul_comm (s^2) 2]
  exact he

theorem denom : 0 < 1-eta s d*d :=
  sub_pos.mpr ((mul_lt_mul_of_pos_left h.dH h.eta_pos).trans h.eta_cap)

theorem beta_pos : 0 < beta s d := div_pos (sub_pos.mpr h.eta_cap) h.denom

theorem beta_le : beta s d < 1 := by
  rw [beta,div_lt_one h.denom]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left h.dH h.eta_pos) _

theorem identity : 1-beta s d = eta s d*(H s d-beta s d*d) := by
  have he := div_mul_cancel₀ (1-eta s d*H s d) h.denom.ne'
  unfold beta
  linarith only [he]

theorem budget_pos : 0 < H s d - beta s d*d :=
  sub_pos.mpr ((mul_lt_of_lt_one_left h.dp h.beta_le).trans h.dH)

theorem charge_cap : d ≤ (s+d)*(1-beta s d) := by
  have hs := h.pos
  have hd := h.dp
  have he : d ≤ eta s d*s^2 := by
    rw [eta,div_mul_cancel₀ _ (by positivity),g]
    nlinarith [mul_nonneg hd.le (sq_nonneg s)]
  have := h.eta_pos
  have hc := mul_le_mul_of_nonneg_left h.H_lower (by positivity : 0 ≤ eta s d*(s+d))
  rw [beta,show 1-(1-eta s d*H s d)/(1-eta s d*d) = ((1-eta s d*d)-(1-eta s d*H s d))/(1-eta s d*d) by
    rw [sub_div (1-eta s d*d),div_self h.denom.ne'],← mul_div_assoc,le_div_iff₀ h.denom]
  linarith only [hc,he]

end Params

end WeakAxis
end Lieb
