module

public import LiebMasterReductionLean.LevelsMaximum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
namespace Maximal
variable {ι : Type} [Fintype ι] {N : Matrix ι ι ℝ} {μ q : ℝ} {v : ι → ℝ}
variable (h : Maximal N q μ v)
include h
theorem nonneg (i : ι) : 0 ≤ v i := ((h.valid i).1.bounds h.pos h.lt).1
theorem cap (i : ι) : v i ≤ 1 := ((h.valid i).1.bounds h.pos h.lt).2
theorem lower (i : ι) : μ*q*v i ≤ (N *ᵥ v) i := (h.valid i).2

theorem top : ∃ i, v i = 1 := by
  by_contra hh
  push Not at hh
  have he : feasible N q μ (q⁻¹ • v) := by
    intro i
    rw [Pi.smul_apply,smul_eq_mul,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    refine ⟨(h.valid i).1.up ((h.cap i).lt_of_ne (hh i)) h.pos,?_⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.lower i) (inv_nonneg.mpr h.pos.le)
  obtain ⟨i,hi⟩ := h.live
  have ht : q⁻¹*v i ≤ v i := h.maximal _ he i
  exact (lt_mul_of_one_lt_left hi ((one_lt_inv₀ h.pos).mpr h.lt)).not_ge ht

theorem prohibit (i : ι) (a : ℝ) (ha : grid q a) (hv : v i < a)
    (hu : μ*q*a ≤ (N *ᵥ v) i) : False := by
  let w := Function.update v i a
  have he : v ≤ w := by
    intro j
    by_cases hji : j = i
    · simpa [w,hji] using hv.le
    simp [w,hji]
  have hw : feasible N q μ w := by
    intro j
    have hh : grid q (w j) ∧ μ*q*w j ≤ (N *ᵥ v) j := by
      by_cases hji : j = i
      · simpa [w,hji] using And.intro ha hu
      simpa [w,hji] using h.valid j
    exact ⟨hh.1,hh.2.trans (monotone_row h.nn he j)⟩
  have hk := h.maximal w hw i
  exact hv.not_ge (by simpa [w] using hk)

theorem upper (hp : 0 < μ) {i : ι} (hi : v i < 1) : (N *ᵥ v) i ≤ μ*v i := by
  by_contra! hu
  rcases (h.nonneg i).eq_or_lt with he|he
  · rw [← he,mul_zero] at hu
    have hz := mul_pos hp h.pos
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hu hz) h.lt
    rw [lt_div_iff₀ hz,mul_comm] at hn
    exact h.prohibit i (q^n) (Or.inr ⟨n,rfl⟩) (he ▸ pow_pos h.pos n) hn.le
  have hv := (h.valid i).1.up hi h.pos
  have hl := lt_mul_of_one_lt_left he ((one_lt_inv₀ h.pos).mpr h.lt)
  exact h.prohibit i _ hv hl (by rw [mul_assoc,mul_inv_cancel_left₀ h.pos.ne']; exact hu.le)

end Maximal

end Levels
end Lieb
