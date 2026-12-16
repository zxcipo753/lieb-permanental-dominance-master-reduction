module

public import LiebMasterReductionLean.BarrierRows

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
namespace Data
variable {I : Type} [Fintype I] {V N : Matrix I I ℝ}
variable {H : Finset I} {w u : I → ℝ} {μ m : ℝ} (h : Data N H w μ)
include h
theorem vanished {i j : I} (hi : w i = 0) (hj : 0 < w j) : N i j = 0 := by
  have ho : i ∉ H := fun hx => zero_ne_one (hi.symm.trans (h.boundary i hx))
  have ht : N i j*w j ≤ (N *ᵥ w) i := Finset.single_le_sum (f:=fun k => N i k*w k)
    (fun k _ => mul_nonneg (h.nn i k) (h.wn k)) (Finset.mem_univ j)
  exact le_antisymm (le_of_mul_le_mul_right (by rw [zero_mul]; simpa [hi] using
    (ht.trans (h.sub i ho))) hj) (h.nn _ _)

theorem active_bound (hm : 0 ≤ m) (hu : ∀ k, 0 < w k → u k ≤ m*w k)
    {j : I} (hj : j ∉ H) (hp : 0 < w j) :
    (N *ᵥ u) j ≤ m*(μ*w j) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sub j hj) hm)
  simp only [mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases (h.wn k).eq_or_lt with he|he
  · rw [show N j k = 0 by rw [h.sym.apply k j]; exact h.vanished he.symm hp]
    simp
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu k he) (h.nn j k)

theorem control (hm : 0 ≤ m) (hu : ∀ k, 0 ≤ u k)
    (hb : ∀ k ∈ H, u k ≤ m) (he : ∀ j ∉ H, u j ≤ (N *ᵥ u) j)
    (k : I) (hk : 0 < w k) : u k ≤ m*w k := by
  let s := Finset.univ.filter (fun r => 0 < w r)
  obtain ⟨r,hr,ht⟩ := Finset.exists_max_image s (fun r => u r / w r)
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩⟩
  have hr' := (Finset.mem_filter.mp hr).2
  let y := u r/w r
  have hy : 0 ≤ y := div_nonneg (hu r) hr'.le
  have hh (j : I) (hj : 0 < w j) : u j ≤ y*w j :=
    (div_le_iff₀ hj).mp (ht j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩))
  refine (hh k hk).trans (mul_le_mul_of_nonneg_right ?_ hk.le)
  by_cases hj : r ∈ H
  · simpa [y,h.boundary r hj] using hb r hj
  have hc := (he r hj).trans (h.active_bound hy hh hj hr')
  have hz : y*w r = u r := div_mul_cancel₀ _ hr'.ne'
  apply le_trans _ hm
  apply nonpos_of_mul_nonpos_left _ hr'
  apply nonpos_of_mul_nonpos_left _ (sub_pos.mpr h.lt)
  linarith only [hc,hz]

theorem exterior (hm : 0 ≤ m) (hu : ∀ k, 0 ≤ u k)
    (hb : ∀ k ∈ H, u k ≤ m) (he : ∀ j ∉ H, u j ≤ (N *ᵥ u) j)
    {j : I} (hj : j ∉ H) (hp : 0 < w j) : u j ≤ m*(μ*w j) :=
  (he j hj).trans (h.active_bound hm (h.control hm hu hb he) hj hp)

end Data

end Barrier
end Lieb
