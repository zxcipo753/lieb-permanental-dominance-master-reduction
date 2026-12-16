module

public import LiebMasterReductionLean.ClockTailLimits

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Far
open Panels
def coefficient (n : ℕ) := 4 / scale n^2

theorem coeff_pos (n : ℕ) : 0 < coefficient n :=
  div_pos (by norm_num) (pow_pos (scale_pos _) _)

theorem coeff_mono : Monotone coefficient := fun _ _ h =>
  div_le_div_of_nonneg_left (by norm_num) (pow_pos (scale_pos _) _)
    (pow_le_pow_left₀ (scale_pos _).le (scale_le h) _)

theorem coeff_bound :
    coefficient 79 ≤ 6.44 ∧ 6.44 ≤ coefficient 80 ∧
    coefficient 184 ≤ 12.08 ∧ 12.08 ≤ coefficient 185 ∧
    coefficient 319 ≤ 27.1 ∧ 27.1 ≤ coefficient 320 := by
  unfold coefficient scale
  rw [show (319:ℕ) = 159+160 by decide,show (320:ℕ) = 160+160 by decide,
    pow_add ρ 159,pow_add ρ 160]
  norm_num [ρ]

theorem coeff_floor (n : ℕ) : 4 ≤ coefficient n := by
  simpa [coefficient,scale] using coeff_mono (Nat.zero_le n)

structure Ramp where
  c : ℝ
  m : ℝ

def Ramp.eval (r : Ramp) (k : ℝ) := r.c + r.m*k

def secant (a b u v : ℝ) : Ramp :=
  let m := (v-u)/(b-a)
  ⟨u-m*a,m⟩

theorem secant_le {x a b u v Y k : ℝ} (hab : a < b) (hl : a ≤ k) (hr : k ≤ b)
    (hu : u ≤ gain x a Y) (hv : v ≤ gain x b Y) :
    (secant a b u v).eval k ≤ gain x k Y := by
  have hp := sub_pos.mpr hab
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr)
  have h₂ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hl)
  apply le_of_mul_le_mul_left _ hp
  have he : (b-a)*(secant a b u v).eval k = (b-k)*u+(k-a)*v := by
    unfold Ramp.eval secant
    dsimp only
    field_simp
    ring
  rw [he]
  unfold gain at h₁ h₂ ⊢
  linarith only [h₁,h₂]

def Limits.band (p : Limits) (n : ℕ) : Ramp :=
  if n < 80 then secant 4 6.44 p.a p.b
  else if n < 185 then secant 6.44 12.08 p.b p.c
  else if n < 320 then secant 12.08 27.1 p.c p.d
  else ⟨p.d+4*p.x*27.1,-4*p.x⟩

def Limits.atAge (p : Limits) (n : ℕ) := (p.band n).eval (coefficient n)

theorem Limits.good {p : Limits} (h : p.Valid) (n : ℕ) (Y : ℝ) (hY : 1 < Y) :
    p.atAge n ≤ gain p.x (coefficient n) Y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2 Y hY
  obtain ⟨l,r,u,v,s,t⟩ := coeff_bound
  unfold atAge band
  split
  · exact secant_le (by norm_num) (coeff_floor _) ((coeff_mono (by omega)).trans l) h₁ h₂
  split
  · exact secant_le (by norm_num) (r.trans (coeff_mono (by omega))) ((coeff_mono (by omega)).trans u) h₂ h₃
  split
  · exact secant_le (by norm_num) (v.trans (coeff_mono (by omega))) ((coeff_mono (by omega)).trans s) h₃ h₄
  have hh := t.trans (coeff_mono (show 320 ≤ n by omega))
  have hj := PairCov.J_cap (sub_nonneg.mpr hY.le)
  have hb := mul_le_mul_of_nonneg_right hj (mul_nonneg (sub_nonneg.mpr hh) h.1.le)
  unfold Ramp.eval
  unfold gain at h₄ ⊢
  linarith only [h₄,hb]

end Far

end Clock
end Lieb
