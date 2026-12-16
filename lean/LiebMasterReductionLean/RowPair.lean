module

public import LiebMasterReductionLean.RowPoint

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Rows

variable {n : ℕ} {A : Table n} {i j : Fin n}

def rest (A : Table n) (i j : Fin n) (g : Perm (Fin n)) :=
  ∏ k ∈ (Finset.univ.erase i).erase j, A k (g k)

theorem put_per (A : Table n) (hij : i ≠ j) (v w : Vec n) :
    per (put A i j v w) =
      ∑ g : Perm (Fin n), v (g i) * (w (g j) * rest A i j g) := by
  rw [per, perm_rows]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)]
  simp only [Matrix.of_apply,put,Function.update_of_ne hij,Function.update_self]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_erase.mp hk
  rw [Function.update_of_ne h₁,Function.update_of_ne (Finset.mem_erase.mp h₂).1]

theorem put_symm (A : Table n) (hij : i ≠ j) (v w : Vec n) :
    per (put A i j v w) = per (put A i j w v) := by
  rw [put_per A hij, put_per A hij]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun g => ?_
  change _ = w ((g * Equiv.swap i j) i) * (v ((g * Equiv.swap i j) j) * _)
  rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_left_comm]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hk
  change A k (g k) = A k ((g * Equiv.swap i j) k)
  rw [Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp h₂).1 h₁]

theorem polarization (A : Table n) (hij : i ≠ j) (v w : Vec n) :
    per (put A i j (v+w) (v+w)) - per (put A i j (v-w) (v-w)) =
      4 * per (put A i j v w) := by
  have he : 4 * per (put A i j v w) =
      2 * per (put A i j v w) + 2 * per (put A i j w v) := by
    rw [put_symm A hij w v]
    ring
  rw [he]
  simp only [put_per A hij, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

def unit (v : Vec n) : Vec n := fun k => |v k| / Real.sqrt (energy v)

theorem unit_good {v : Vec n} (h : 0 < energy v) : good (unit v) := by
  refine ⟨fun k => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  change ∑ k, (|v k| / Real.sqrt (energy v)) ^ 2 = 1
  simp_rw [div_pow, sq_abs, Real.sq_sqrt h.le]
  rw [← Finset.sum_div]
  exact div_self h.ne'

theorem put_unit (A : Table n) (hij : i ≠ j) (v : Vec n) (h : 0 < energy v) :
    per (put A i j (fun k => |v k|) (fun k => |v k|)) =
      energy v * per (put A i j (unit v) (unit v)) := by
  rw [put_per A hij, put_per A hij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold unit
  have hs := Real.sqrt_pos.mpr h
  conv_rhs => lhs; rw [← Real.sq_sqrt h.le]
  field_simp

theorem put_abs (hA : admissible A) (hij : i ≠ j) (v : Vec n) :
    |per (put A i j v v)| ≤ per (put A i j (fun k => |v k|) (fun k => |v k|)) := by
  rw [put_per A hij, put_per A hij]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : 0 ≤ rest A i j g := Finset.prod_nonneg fun k _ => (hA k).1 (g k)
  rw [abs_mul, abs_mul, abs_of_nonneg h]

theorem put_bound (ha : Best A) (hij : i ≠ j) {v : Vec n} (hv : 0 < energy v) :
    |per (put A i j v v)| ≤ energy v * per A := by
  refine (put_abs ha.goodRows hij v).trans ?_
  rw [put_unit A hij _ hv]
  exact mul_le_mul_of_nonneg_left
    (ha.maximum _ (put_good ha.goodRows (unit_good hv) (unit_good hv))) hv.le

end Rows
end Lieb
