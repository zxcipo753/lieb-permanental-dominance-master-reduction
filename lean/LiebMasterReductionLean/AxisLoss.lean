module

public import LiebMasterReductionLean.AxisClip

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairAxes
open Real
variable {d : ℕ}

namespace Spectrum
variable (a c : Spectrum d)

variable {s t : ℝ}

theorem E_excess (hs : 0 ≤ s) (ht : s ≤ 0.1) :
    ∃ j, ∀ i, a.E s i ≤ a.f i + (if i = j then s/2 else 0) := by
  obtain ⟨j,hj⟩ := a.single_minor
  refine ⟨j,fun i => ?_⟩
  by_cases hz : a.f i = 0
  · simp only [E,hz,↓reduceIte,zero_add]
    split <;> positivity
  have h := (a.nn i).lt_of_ne (Ne.symm hz)
  rw [E,ite_eq_right hz]
  by_cases he : i = j
  · rw [ite_eq_left he]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left h.le)
  have hm : 0.5 ≤ a.f i := le_of_not_gt fun e => he (hj _ h e)
  rw [ite_eq_right he,add_zero,max_eq_left (by linarith)]

theorem G_loss (hs : 0 ≤ s) (ht : s ≤ 0.1) :
    ∃ j, ∀ i, a.f i ≤ a.G s i + (if i = j then s/8 else 0) := by
  obtain ⟨j,hj⟩ := a.single_minor
  refine ⟨j,fun i => ?_⟩
  have hh : (0:ℝ) ≤ if i = j then s/8 else 0 := by split <;> positivity
  rw [G]
  split
  · exact le_add_of_nonneg_right hh
  next hn =>
    rw [← sub_le_iff_le_add,le_min_iff]
    refine ⟨sub_le_self _ hh,(le_div_iff₀ (lt_of_not_ge hn)).mpr ?_⟩
    by_cases he : i = j
    · rw [ite_eq_left he]
      linarith only [sq_nonneg (4*a.f i-s)]
    rw [ite_eq_right he,sub_zero]
    rcases (a.nn i).eq_or_lt with hx|hx
    · simp [← hx]
    have hm : 0.5 ≤ a.f i := le_of_not_gt fun e => he (hj _ hx e)
    nlinarith

theorem dot_swap (u v : Fin d → ℝ) : a.dot c u v = c.dot a v u := by
  rw [dot,dot,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [symmetric a c i j,mul_comm (u i)]

theorem dot_loss {u v w : Fin d → ℝ} {δ : ℝ} (hn : 0 ≤ δ)
    (he : ∃ j, ∀ i, u i ≤ v i + if i = j then δ else 0)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, w i ≤ 1) :
    a.dot c u w ≤ a.dot c v w + δ := by
  obtain ⟨k,hk⟩ := he
  have hz : δ = ∑ i, if i = k then δ else 0 := by simp
  rw [dot,dot,hz,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hk i) (hw j)) (a.entries_nonneg c i j)) ?_
  simp only [add_mul,Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  have hp : (0:ℝ) ≤ if i = k then δ else 0 := by split <;> positivity
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hp (ht j)) (a.entries_nonneg c i j)).trans_eq ?_
  rw [← Finset.mul_sum,rows,mul_one]

end Spectrum
end PairAxes
end Lieb
