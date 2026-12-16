module

public import LiebMasterReductionLean.PairLog
public import LiebMasterReductionLean.QuadraticLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Toll
open Real
def A (r : ℝ) := log (√(1+r^2))
def B (r : ℝ) := if r ≤ 2.8 then log (1+0.7*r) else A r
def V (L : ℝ) := 0.399+0.5*log L + 0.2*(L-1-log L)

theorem upper_log {x : ℝ} (hx : 1 ≤ x) :
    log x ≤ 2*(x-1)/(x+1)+(x-1)^3/(6*x*(x+1)) := by
  have hp := zero_lt_one.trans_le hx
  have he := Discount.lower_log (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hx)
  rw [Real.log_inv] at he
  refine (show log x ≤ -Discount.lower x⁻¹ by linarith only [he]).trans_eq ?_
  rw [Discount.lower]
  field_simp
  ring

theorem single {b : ℝ} (hb : 0 ≤ b) (hc : b ≤ 1) :
    log (1+0.49*b) ≤ 0.399*b+0.092*b*(1-b) := by
  refine (upper_log (show 1 ≤ 1+0.49*b by linarith)).trans ?_
  field_simp
  linarith only [hb,mul_le_of_le_one_right hb hc,
    show b^3 ≤ b^2 from pow_le_pow_of_le_one hb hc (by decide),
    show b^4 ≤ b^2 from pow_le_pow_of_le_one hb hc (by decide)]

theorem harmonic {w a b z : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) (he : z*(w*b+(1-w)*a) ≤ a*b) :
    log z ≤ w*log a+(1-w)*log b := by
  have hc := WeakAxis.log_mix (inv_pos.mpr ha) (inv_pos.mpr hb) hw (sub_nonneg.mpr hu)
    (by ring)
  have hl : w*a⁻¹+(1-w)*b⁻¹ ≤ z⁻¹ := by
    field_simp
    linarith only [he]
  have hp : 0 < w*a⁻¹+(1-w)*b⁻¹ := by
    rcases hw.eq_or_lt with e|e
    · rw [← e]; simpa using inv_pos.mpr hb
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))
  have hh := hc.trans (Real.log_le_log hp hl)
  rw [Real.log_inv,Real.log_inv,Real.log_inv] at hh
  linarith only [hh]

end Toll
end Lieb
