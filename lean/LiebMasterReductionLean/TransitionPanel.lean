module

public import LiebMasterReductionLean.TransitionSite

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {L s k a b c e f m o p q r u v w l h : ℝ}

def margin (m b c w e r o f L s k : ℝ) :=
  2*(m+b*(L+k*(1+s)))-c-w*L-k*(e*L+r*k*(1+s))-o-f*s^4

theorem across_k (hp : 0 ≤ s) (hr : 0 ≤ r) (hu : u ≤ k) (hv : k ≤ v)
    (h₁ : 0 ≤ margin m b c w e r o f L s u) (h₂ : 0 ≤ margin m b c w e r o f L s v) :
    0 ≤ margin m b c w e r o f L s k := by
  rcases (hu.trans hv).eq_or_lt with h|h
  · rwa [le_antisymm (hv.trans_eq h.symm) hu]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  unfold margin at *
  linarith only [mul_nonneg (sub_nonneg.mpr hv) h₁,mul_nonneg (sub_nonneg.mpr hu) h₂,
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu))
      (sub_nonneg.mpr h.le)) (mul_nonneg hr (by linarith : 0 ≤ 1+s))]

theorem across_s (hp : 0 ≤ p) (hf : 0 ≤ f) (hu : p ≤ s) (hv : s ≤ q)
    (h₁ : 0 ≤ margin m b c w e r o f L p k) (h₂ : 0 ≤ margin m b c w e r o f L q k) :
    0 ≤ margin m b c w e r o f L s k := by
  rcases (hu.trans hv).eq_or_lt with h|h
  · rwa [le_antisymm (hv.trans_eq h.symm) hu]
  have hs := hp.trans hu
  have hq := hs.trans hv
  have hh : 0 ≤ f*(s^2+s*(p+q)+p^2+p*q+q^2) := by positivity
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  unfold margin at *
  linarith only [mul_nonneg (sub_nonneg.mpr hv) h₁,mul_nonneg (sub_nonneg.mpr hu) h₂,
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu))
      (sub_nonneg.mpr h.le)) hh]

theorem across_range (hl : l ≤ L) (hh : L ≤ h)
    (h₁ : 0 ≤ margin m b c w e r o f l s k) (h₂ : 0 ≤ margin m b c w e r o f h s k) :
    0 ≤ margin m b c w e r o f L s k := by
  rcases (hl.trans hh).eq_or_lt with t|t
  · rwa [le_antisymm (hh.trans_eq t.symm) hl]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr t)
  unfold margin at *
  linarith only [mul_nonneg (sub_nonneg.mpr hh) h₁,mul_nonneg (sub_nonneg.mpr hl) h₂]

theorem range_box (hp : 0 ≤ p) (hr : 0 ≤ r) (hf : 0 ≤ f)
    (hl : l ≤ L) (hh : L ≤ h) (hs : p ≤ s) (ht : s ≤ q) (hu : u ≤ k) (hv : k ≤ v)
    (h₁ : 0 ≤ margin m b c w e r o f l p u) (h₂ : 0 ≤ margin m b c w e r o f h p u)
    (h₃ : 0 ≤ margin m b c w e r o f l q u) (h₄ : 0 ≤ margin m b c w e r o f h q u)
    (h₅ : 0 ≤ margin m b c w e r o f l p v) (h₆ : 0 ≤ margin m b c w e r o f h p v)
    (h₇ : 0 ≤ margin m b c w e r o f l q v) (h₈ : 0 ≤ margin m b c w e r o f h q v) :
    0 ≤ margin m b c w e r o f L s k :=
  across_k (hp.trans hs) hr hu hv
    (across_s hp hf hs ht (across_range hl hh h₁ h₂) (across_range hl hh h₃ h₄))
    (across_s hp hf hs ht (across_range hl hh h₅ h₆) (across_range hl hh h₇ h₈))

end Transition
end Lieb
