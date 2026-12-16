module

public import LiebMasterReductionLean.RowPair

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Rows
variable {n : ℕ} {A : Table n} {i j : Fin n}

theorem energy_nonneg (x : Vec n) : 0 ≤ energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero {x : Vec n} (h : energy x = 0) : x = 0 := by
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x k))).mp h
    i (Finset.mem_univ _))

theorem mass_pos {x : Vec n} (hx : 0 ≤ x) (he : 0 < energy x) : 0 < mass x := by
  by_contra! hm
  have hz : mass x = 0 := hm.antisymm (Finset.sum_nonneg fun i _ => hx i)
  have h0 : x = 0 := funext fun i => (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => hx k)).mp hz i (Finset.mem_univ _)
  simp [h0,energy] at he

theorem norm_id {x y : Vec n} (hx : good x) (hy : good y) :
    energy (x+y) + energy (x-y) = 4 := by
  have he : energy (x+y) + energy (x-y) = 2*energy x + 2*energy y := by
    simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [he,hx.2,hy.2]
  norm_num

theorem normalize_plus {x y : Vec n} (hx : good x) (hy : good y) :
    0 < energy (x+y) := by
  have h : energy x ≤ energy (x+y) := by
    apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (hx.1 i) (le_add_of_nonneg_right (hy.1 i)) _
  exact (show 0 < energy x by rw [hx.2]; norm_num).trans_le h

theorem normalize_increase {x y : Vec n} (hx : good x) (hy : good y)
    (hd : 0 < energy (x-y)) : mass x + mass y < 2 * mass (unit (x+y)) := by
  have hp := normalize_plus hx hy
  have he : Real.sqrt (energy (x+y)) < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hd,norm_id hx hy])
  have hn : 0 ≤ x+y := add_nonneg hx.1 hy.1
  have ht := mul_lt_mul_of_pos_left he (mass_pos hn hp)
  have hu : mass (unit (x+y)) = mass (x+y) / Real.sqrt (energy (x+y)) := by
    rw [mass,mass,Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by unfold unit; rw [abs_of_nonneg (hn k)]
  rw [hu,← mul_div_assoc,lt_div_iff₀ (Real.sqrt_pos.mpr hp)]
  have h0 : mass (x+y) = mass x + mass y := by simp [mass,Finset.sum_add_distrib]
  rw [h0] at ht
  rw [h0]
  linarith only [ht]

theorem best_rows (ha : Best A) (i j : Fin n) : A i = A j := by
  by_contra he
  have hij : i ≠ j := fun e => he (congrArg A e)
  let v := A i + A j
  let w := A i - A j
  have hi := ha.goodRows i
  have hj := ha.goodRows j
  have hv : 0 < energy v := normalize_plus hi hj
  have hw : 0 < energy w := lt_of_le_of_ne (energy_nonneg w)
    (fun h => he (sub_eq_zero.mp (energy_zero h.symm)))
  have hn : 0 ≤ v := add_nonneg hi.1 hj.1
  have hab : (fun k => |v k|) = v := funext fun k => abs_of_nonneg (hn k)
  have h₁ := put_unit A hij v hv
  rw [hab] at h₁
  have h₂ := (neg_le_abs (per (put A i j w w))).trans (put_bound ha hij hw)
  have h₃ := polarization A hij (A i) (A j)
  rw [put_same] at h₃
  change per (put A i j v v) - per (put A i j w w) = 4*per A at h₃
  have h₄ : energy v + energy w = 4 := norm_id hi hj
  have h₅ : per A ≤ per (put A i j (unit v) (unit v)) := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [h₁,h₂,h₃,congrArg (· * per A) h₄]
  have hg := put_good (i := i) (j := j) ha.goodRows (unit_good hv) (unit_good hv)
  have hm := ha.tie _ hg (h₅.antisymm' (ha.maximum _ hg))
  rw [put_weight A hij] at hm
  have hh : mass (A i) + mass (A j) < 2 * mass (unit v) := normalize_increase hi hj hw
  linarith only [hh,hm]

end Rows
end Lieb
