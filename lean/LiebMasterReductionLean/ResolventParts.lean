module

public import LiebMasterReductionLean.ResolventMoments

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Resolvent
open Real Set Filter MeasureTheory Topology
variable {x t : ℝ}

theorem z_deriv (hx : 0 < x) (ht : 0 ≤ t) :
    HasDerivAt (z x) (1 / (1 + x*t)^2) t := by
  have h := hasDerivAt_id' t
  convert h.div ((h.const_mul x).const_add 1) (by dsimp; positivity) using 1
  congr 1
  ring

theorem m_deriv (n : ℕ) (hx : 0 < x) (ht : 0 ≤ t) :
    HasDerivAt (m x (n+1)) (((n:ℝ)+1) * (v x n t - x*v x (n+1) t) - m x (n+1) t) t := by
  convert ((z_deriv hx ht).pow (n+1)).mul (hasDerivAt_id' t).neg.exp using 1
  · funext y; simp only [m,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
  simp only [Pi.pow_apply,Pi.neg_apply,Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, v,m,pow_succ]
  unfold z
  field_simp
  ring

theorem recurrence (n : ℕ) (hx : 0 < x) :
    M x (n+1) = ((n:ℝ)+1) * (V x n - x * V x (n+1)) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := m x (n+1))
    (f' := fun t => ((n:ℝ)+1) * (v x n t - x*v x (n+1) t) - m x (n+1) t)
    (fun _ ht => m_deriv n hx ht)
    ((((v_int n hx).sub ((v_int (n+1) hx).const_mul x)).const_mul _).sub (m_int (n+1) hx))
    (m_lim (n+1) hx)
  have hi : IntegrableOn (fun t => ((n:ℝ)+1) * (v x n t - x*v x (n+1) t)) (Ioi 0) :=
    ((v_int n hx).sub ((v_int (n+1) hx).const_mul x)).const_mul _
  rw [integral_sub hi
      (m_int (n+1) hx),integral_const_mul,integral_sub (v_int n hx) ((v_int (n+1) hx).const_mul x),
      integral_const_mul, show m x (n+1) 0 = 0 by simp [m,z],sub_zero,sub_eq_zero] at h
  exact h.symm

theorem M_nn (n : ℕ) (hx : 0 < x) : 0 ≤ M x n :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => (m_pos n hx ht).le

theorem V_le (n : ℕ) (hx : 0 < x) : V x n ≤ M x n := by
  rw [split n hx]
  exact le_add_of_nonneg_right (mul_nonneg hx.le (M_nn _ hx))

theorem I_range (hx : 0 < x) : 0 ≤ I x ∧ I x ≤ 1 := by
  exact ⟨V_nn 0 hx,(V_le 0 hx).trans_eq (initial x)⟩

theorem I_def (x : ℝ) : I x = ∫ t in Ioi 0, exp (-t)/(1+x*t) := by
  simp only [I,V,v,m,pow_zero,one_mul]

theorem I_int (hx : 0 < x) :
    IntegrableOn (fun t => exp (-t)/(1+x*t)) (Ioi 0) := by
  have h := v_int 0 hx
  unfold v m at h
  simpa only [pow_zero,one_mul] using h

end Resolvent
end Lieb
