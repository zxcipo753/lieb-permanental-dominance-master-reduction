module

public import LiebMasterReductionLean.ExpectedLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Resolvent
open Real Set Filter MeasureTheory Topology
/-- A bounded coordinate for the diagonal moments of the exponential resolvent. -/
def z (x t : ℝ) := t / (1 + x*t)
def m (x : ℝ) (n : ℕ) (t : ℝ) := z x t ^ n * exp (-t)
def v (x : ℝ) (n : ℕ) (t : ℝ) := m x n t / (1+x*t)
def M (x : ℝ) (n : ℕ) := ∫ t in Ioi 0, m x n t
def V (x : ℝ) (n : ℕ) := ∫ t in Ioi 0, v x n t
def I (x : ℝ) := V x 0
def C (x : ℝ) := x * I x

variable {x t : ℝ} (n : ℕ)

theorem m_pos (hx : 0 < x) (ht : 0 < t) : 0 < m x n t := by
  unfold m z
  positivity

theorem m_bound (hx : 0 < x) (ht : 0 < t) :
    m x n t ≤ (1/x)^n * exp (-t) := by
  have hz : z x t ≤ 1/x := by
    rw [z,div_le_div_iff₀ (by positivity) hx]
    linarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold z; positivity) hz n)
    (exp_pos _).le

theorem m_int (hx : 0 < x) : IntegrableOn (m x n) (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).const_mul ((1/x)^n)).mono' ?_ ?_
  · exact (show ContinuousOn (m x n) (Ioi 0) by
      unfold m z
      fun_prop (disch := intro t ht; have : 0 < t := ht; positivity)).aestronglyMeasurable
        measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (m_pos n hx ht).le]
  exact m_bound n hx ht

theorem v_int (hx : 0 < x) : IntegrableOn (v x n) (Ioi 0) := by
  refine (m_int n hx).mono' ?_ ?_
  · exact (show ContinuousOn (v x n) (Ioi 0) by
      unfold v m z
      fun_prop (disch := intro t ht; have : 0 < t := ht; positivity)).aestronglyMeasurable
        measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have h : 0 < t := ht
  have hm := m_pos n hx h
  rw [v, Real.norm_of_nonneg (by positivity)]
  exact div_le_self hm.le (by nlinarith)

theorem m_lim (hx : 0 < x) : Tendsto (m x n) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.const_mul ((1/x)^n)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (m_pos n hx ht).le
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact m_bound n hx ht

theorem initial (x : ℝ) : M x 0 = 1 := by simp only [M,m,pow_zero,one_mul,integral_exp_neg_Ioi_zero]

theorem V_nn (hx : 0 < x) : 0 ≤ V x n := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have h : 0 < t := ht
  have hm := m_pos n hx h
  unfold v
  positivity

theorem split (hx : 0 < x) : M x n = V x n + x * M x (n+1) := by
  rw [M,V,M,← integral_const_mul,← integral_add (v_int n hx) ((m_int (n+1) hx).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h : 0 < t := ht
  simp only [v,m,pow_succ]
  unfold z
  field_simp

end Resolvent
end Lieb
