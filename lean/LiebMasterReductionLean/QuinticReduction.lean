module

public import LiebMasterReductionLean.FourPackets

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {b : ℕ}

theorem fifth_small {A : Pack 5 b} (hA : A.PosSemidef) (hb : b ≤ 4) :
    (quinticPrice A).permanent ≤ A.permanent.re := by
  interval_cases b
  · simp [Matrix.permanent_isEmpty]
  · exact Complex.re_le_re ((quintic_single hA).2 (allowance A) (fun _ => le_rfl))
  · exact Complex.re_le_re (fifth_two hA).2.1.2
  · exact (fifth_max_price hA).trans (maxPD_three hA)
  · exact (fifth_max_price hA).trans (maxPD_four hA)

/-- Exact residual statement after the small cases and homogeneity. -/
theorem quintic_residual : QuinticFifthNorm ↔
    ∀ b : ℕ, 5 ≤ b → ∀ A : Pack 5 b, A.PosSemidef → (∀ r, A r r = 1) →
      (quinticPrice A).permanent ≤ A.permanent.re := by
  rw [fifth_upper_iff]
  constructor
  · intro h b hb A hA _
    exact Complex.re_le_re (h b (by omega) A hA)
  intro h b _ A hA
  obtain ⟨B,w,hB,hu,hw,he⟩ := normalize_all hA
  have hbound : (quinticPrice B).permanent ≤ B.permanent.re := by
    by_cases hb : 5 ≤ b
    · exact h b hb B hB hu
    · exact fifth_small hB (by omega)
  have ht := packet_price_transfer he (quintic_scale hB he hw) hbound
  exact (cast_mono ht).trans (real_cast (permanent_nonneg hA)).le

theorem quintic_of_large_scales (h :
    ∀ b : ℕ, 5 ≤ b → ∀ A : Pack 5 b, A.PosSemidef → (∀ r, A r r = 1) → Five.HasScales A) :
    QuinticFifthNorm := by
  rw [quintic_residual]
  intro b hb A hA hu
  induction b with
  | zero => omega
  | succ b ih =>
    apply Five.unit_step (h _ hb A hA hu) hA hu
    intro i
    by_cases he : 5 ≤ b
    · exact ih he (deletePacket A i) (delete_psd hA i) (fun _ => hu _)
    · exact fifth_small (delete_psd hA i) (by omega)

end Lieb
