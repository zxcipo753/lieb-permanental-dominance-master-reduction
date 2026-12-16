module

public import LiebMasterReductionLean.LowResidual

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}

def c₀ : ℝ := 15 * √π / 32

def claim (M : Square d) (v : Fin d → ℂ) (t : ℝ) : Weight d :=
  if 0 < quad M v then
    fun z => payment (quad M v) t c₀ (site M z) (removed M v z) (1/4-loss M v)
  else 0

theorem claim_valid (h : Capped M) (v z) (t : ℝ) :
    (beam (1-M.trace.re) M v z).Valid (claim M v t z) := by
  rw [claim]
  split
  next ha =>
    exact payment_valid ((site_cone h).nn z) ha ((removed_cone h ha).nn z)
      (sub_nonneg.mpr (h.upper v ha)) (removed_value ha z)
  exact (beam_from h.psd (sub_nonneg.mpr h.trace) v).valid z

theorem payment_mean (hh : Cone d H) (hx : Cone d X) {W : Weight d} (hw : Cone d W)
    (a t c y : ℝ) :
    Mean ((fun z => payment a t c (W z) (X z) y) * H)
      (a * (2*t*(c*expected (fun z => H z * √(X z)) + y*expected H) -
        t^2*(c^2+y)*expected (W*H))) := by
  have hm := (((((root_integrable hh hx).mul c).add (hh.mean.mul y)).mul
    (2*t)).sub ((hw.mul hh).mean.mul (t^2*(c^2+y)))).mul a
  refine hm.change (fun z => ?_) rfl
  simp only [Pi.mul_apply,payment]
  ring

theorem payment_lower {a u x m y l : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hm : 0 ≤ m) (hx : m*c₀ ≤ x) (hl : a*(1/4-y) = l) :
    (0.94*a-l)*m^2/u ≤
      a*(2*(m/u)*(c₀*x+y*m) - (m/u)^2*(c₀^2+y)*u) := by
  have hc : 0 ≤ c₀ := by unfold c₀; positivity
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*m*a*c₀ by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show 0.69 ≤ c₀^2 from sharp_constant)
    (show 0 ≤ a*m^2 by positivity)
  field_simp
  linear_combination h₁ + h₂ + m^2 * hl

end Low
end Lieb
