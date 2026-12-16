module

public import LiebMasterReductionLean.ClockSupport

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Supported
variable {f : ℝ → ℝ} {x y a : ℝ} (h : Supported f)
include h

theorem increase (hx : 0 < x) (he : x ≤ y) :
    f x + bonus x*(log y-log x) ≤ f y := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (y/x) (by norm_num : (1:ℝ) < 1.04)
  have hl := ((div_lt_iff₀ hx).mp hn).le
  clear hn
  induction n generalizing y with
  | zero =>
    rw [pow_zero,one_mul] at hl
    rw [le_antisymm he hl,sub_self,mul_zero,add_zero]
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hl
    rcases le_total y ((1.04:ℝ)^n*x) with hu|hu
    · exact ih he hu
    have hg : x ≤ 1.04^n*x := le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num))
    have hp := hx.trans_le hg
    have hm := mul_le_mul_of_nonneg_right (bonus_mono hg)
      (sub_nonneg.mpr (Real.log_le_log hp hu))
    linarith only [ih hg le_rfl,h.step hp hu hl,hm]

theorem dilate (hx : 0 ≤ x) (ha : 1 ≤ a) : f x + bonus x * log a ≤ f (a*x) := by
  rcases hx.eq_or_lt with e|e
  · rw [← e]; norm_num [bonus]
  have hh := h.increase e (le_mul_of_one_le_left hx ha)
  rwa [Real.log_mul (zero_lt_one.trans_le ha).ne' e.ne',add_sub_cancel_right] at hh

theorem scale (c : ℝ) (hc : 0 < c) : ConcaveOn ℝ (Set.Ici 0) (fun q => f (q/c)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv he
  have hh := h.concave.2 (div_nonneg hx hc.le) (div_nonneg hy hc.le) hu hv he
  simpa only [smul_eq_mul,add_div,mul_div_assoc] using hh
end Supported

theorem supported_mix {f g : ℝ → ℝ} (hf : Supported f) (hg : Supported g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    Supported (fun q => a*f q+b*g q) := by
  intro y hy
  obtain ⟨m,hm,h₁,h₂⟩ := hf y hy
  obtain ⟨n,hn,h₃,h₄⟩ := hg y hy
  refine ⟨a*m+b*n,by positivity,?_,fun x hx => ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₃ hb,
      congrArg (fun t => t*target y) he]
  linarith only [mul_le_mul_of_nonneg_left (h₂ x hx) ha,mul_le_mul_of_nonneg_left (h₄ x hx) hb]

end Clock
end Lieb
