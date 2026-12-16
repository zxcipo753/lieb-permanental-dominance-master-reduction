module

public import LiebMasterReductionLean.UnsignedFour

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Pairs Nested Route
variable {b : ℕ} {A : Pack 4 b}

theorem exchange_sqrt {p q u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (√(p*q)+2*u*v)^2 ≤ (p+2*u^2)*(q+2*v^2) := by
  rw [Real.sqrt_mul hp]
  have h := sq_nonneg (√p*v-√q*u)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hp,sq_sqrt hq] at h
  rw [add_sq,mul_pow,sq_sqrt hp,sq_sqrt hq]
  linarith only [h]

def base (M : Square 4) := half M 0 0 * half M 1 1
theorem base_nn (M : Square 4) : 0 ≤ base M :=
  mul_nonneg (half_nonneg _ _ _) (half_nonneg _ _ _)

theorem base_value {M : Square 4} (hp : M.PosSemidef) (hu : ∀ r, M r r = 1) :
    base M = packetP (paired M) 0 * packetP (paired M) 1 := by
  have hb : (paired M).PosSemidef := hp.submatrix _
  have he (i : Fin 2) := Pairs.unit_energy (block_psd hb i) (fun _ => hu _)
  unfold base half packetP
  rw [he,he]
  ring

theorem internal_gain {M : Square 4} (hp : M.PosSemidef) (hu : ∀ r, M r r = 1) :
    2 * envelope M - base M ≤ M.permanent.re := by
  have he := energy_gain (show (paired M).PosSemidef from hp.submatrix _) (fun r => hu _)
  rw [show (paired M).permanent = M.permanent from perm_reindex _ _,← base_value hp hu] at he
  rw [envelope_value hp]
  change base M + 2 * half M 0 1 ^ 2 ≤ _ at he
  unfold base at *
  linarith only [he]

theorem combined {x y t z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ha : 2*x^2-y^2 ≤ z) (hb : (y+t)^2 ≤ z) (hc : x^2+4*t^2 ≤ z) :
    (x+0.46*t)^2 ≤ z := by
  by_cases h : x ≤ 4*t
  · linarith only [hc,mul_le_mul_of_nonneg_right h ht,sq_nonneg t]
  by_cases hh : x-0.54*t ≤ y
  · exact (pow_le_pow_left₀ (by positivity) (by linarith only [hh] : x+0.46*t ≤ y+t) 2).trans hb
  linarith only [ha,pow_le_pow_left₀ hy (le_of_not_ge hh) 2,
    mul_le_mul_of_nonneg_right (le_of_not_ge h) ht,sq_nonneg t]

end Discount
end Lieb
