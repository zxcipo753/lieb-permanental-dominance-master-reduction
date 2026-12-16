module

public import LiebMasterReductionLean.Entropy

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Reveal

theorem log_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x - Real.log a ≤ x / a - 1 := by
  rw [← Real.log_div hx.ne' ha.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx ha)

theorem fixed_weights {U s H : ℝ} (hu : 0 < U) (hs : 0 < s) (hH : 0 < H)
    (hc : 146/125 * U + s ≤ H) :
    5 * Real.log U + 3 * Real.log s + 4 * Real.log (3/2) ≤ 4 * Real.log (H^2/3) := by
  let a : ℝ := 625/1168 * H
  let b : ℝ := 3/8 * H
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have e : 5 * (U/a) + 3 * (s/b) = 8 * (146/125 * U + s) / H := by
    unfold a b
    field_simp
    ring
  have he : 5 * (U/a) + 3 * (s/b) ≤ 8 := by
    rw [e, div_le_iff₀ hH]
    linarith only [hc]
  have hpow : a^5 * b^3 * (3/2)^4 ≤ (H^2/3)^4 := by
    unfold a b
    linarith only [pow_nonneg hH.le 8]
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog,he,log_tangent hu ha,log_tangent hs hb]

theorem fixed_large {U B s : ℝ} (hu : 0 < U) (hb : 0 ≤ B) (hs : U ≤ s)
    (hc : 146/125 * U ≤ 1+B) :
    U^2 + s^2/2 ≤ 1+(B+s)^2/2 := by
  have h₁ := mul_le_mul_of_nonneg_left hs hb
  have h₂ := mul_le_mul_of_nonneg_right hc hu.le
  by_cases h : 146/125 * U ≤ 1
  · nlinarith only [h₁,mul_nonneg hb hu.le,sq_nonneg B,pow_le_pow_left₀ (by positivity) h 2,sq_nonneg U]
  have h₅ := pow_le_pow_left₀ (by linarith : 0 ≤ 146/125*U - 1)
    (show 146/125*U - 1 ≤ B by linarith) 2
  linarith only [h₁,h₂,h₅,sq_nonneg (U-5/4), sq_nonneg (U-3/2), sq_nonneg U]

theorem fixed_cost {h U z B s : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hu : 0 < U) (hb : 0 ≤ B) (hs : 0 ≤ s)
    (hz : z^2 ≤ s^2/2) (hm : 0 < 1-h → 0 < z)
    (he : U ≤ 1 ∨ (h ≤ 5/8 ∧ 146/125 * U ≤ 1+B)) :
    cost U z h ≤ Real.log (1+(B+s)^2/2) / 2 := by
  have bound (h0 : U^2 + s^2/2 ≤ 1+(B+s)^2/2) :
      cost U z h ≤ Real.log (1+(B+s)^2/2) / 2 := by
    refine (cost_le hh hh' (fun _ => hu) hm).trans ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (by linarith only [h0,hz])) (by norm_num)
  rcases he with he|⟨h5,hc⟩
  · apply bound
    nlinarith only [pow_le_pow_left₀ hu.le he 2, mul_nonneg hb hs,sq_nonneg B]
  by_cases hl : U ≤ s
  · exact bound (fixed_large hu hb hl hc)
  have hz' := hm (by linarith)
  have hs' : 0 < s := lt_of_le_of_ne hs (by rintro he; nlinarith [sq_pos_of_pos hz'])
  have h₀ := cost_le hh hh' (fun _ => hs') hm
  have h₁ := Real.log_le_log (by positivity : 0 < s^2+z^2)
    (show s^2+z^2 ≤ (3/2)*s^2 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h5
    (sub_nonneg.mpr (Real.log_le_log hs' (le_of_not_ge hl)))
  have h₃ := fixed_weights hu hs' (show 0 < 1+B+s by positivity) (by linarith)
  have h₄ := Real.log_le_log (by positivity : 0 < (1+B+s)^2/3)
    (show (1+B+s)^2/3 ≤ 1+(B+s)^2/2 by linarith only [sq_nonneg (B+s-2)])
  unfold cost at h₀ ⊢
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem fixed_point {h η y z B s : ℝ} (hh : 0 ≤ h) (he : h ≤ η) (he' : η ≤ 1)
    (hy : 0 < y) (hu : 0 < η*y) (hb : 0 ≤ B) (hs : 0 ≤ s)
    (hc : 73/100*y ≤ 1+B) (hz : z^2 ≤ s^2/2) (hm : 0 < 1-h → 0 < z)
    (hd : η*y ≤ 1 ∨ η ≤ 5/8) :
    cost (η*y) z h ≤ Real.log (1+(B+s)^2/2) / 2 := by
  refine fixed_cost hh (he.trans he') hu hb hs hz hm (hd.imp_right fun h5 => ⟨he.trans h5,?_⟩)
  linarith only [mul_le_mul_of_nonneg_right h5 hy.le,hc]

end Reveal
end Lieb
