module

public import LiebMasterReductionLean.FifthEdge

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five

open Reveal

variable {b : ℕ} {A : Pack 5 b} {u : Fin b → ℝ}

def externalLoad (A : Pack 5 b) (u : Fin b → ℝ) (i : Fin b) :=
  ∑ j ∈ Finset.univ.erase i, edgeLoad (block A i j) * (u j / u i)

def edgeLog (A : Pack 5 b) (i j : Fin b) := if i ≠ j then movingLog A i j / 5 else 0

def divisor (A : Pack 5 b) (i j : Fin b) :=
  base (packetP A i) * base (packetP A j) * Real.exp (edgeLog A i j)

def scaled (A : Pack 5 b) (u : Fin b → ℝ) :=
  Matrix.of fun i j => quinticPrice A i j / divisor A i j * (u j / u i)

theorem divisor_pos (hp : ∀ i, 0 < packetP A i) (i j : Fin b) : 0 < divisor A i j :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (hp i) _) (Real.rpow_pos_of_pos (hp j) _))
    (Real.exp_pos _)

theorem scaled_law {p : Perm (Fin b) → ℝ} (h : Law p (quinticPrice A))
    (hp : ∀ i, 0 < packetP A i) (hu : ∀ i, 0 < u i) : Law p (scaled A u) :=
  ⟨fun i j => mul_nonneg (div_nonneg (h.entries i j) (divisor_pos hp i j).le)
    (div_pos (hu j) (hu i)).le, h.nonneg, h.total,
    fun g hg i => mul_pos (div_pos (h.supported g hg i) (divisor_pos hp _ _))
      (div_pos (hu _) (hu i))⟩

theorem scaled_sum (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i)
    (hu : ∀ i, 0 < u i) (i : Fin b) :
    moving (scaled A u) i ≤ externalLoad A u i / Real.sqrt 2 := by
  rw [externalLoad, Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  have he : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [scaled, of_apply, price_off A he, divisor, edgeLog, ite_eq_left he, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (edge_estimate _ (hp i) (hp j) (pd_edge hA i j)) (div_pos (hu j) (hu i)).le

theorem scaled_diagonal (hp : ∀ i, 0 < packetP A i) (hu : ∀ i, 0 < u i) (i : Fin b) :
    scaled A u i i = ratio A i * packetP A i ^ (2/5 : ℝ) := by
  have hx : (2/5 : ℝ) = 1 - (3/10+3/10) := by norm_num
  rw [scaled, of_apply, price_diagonal, div_self (hu i).ne', mul_one, divisor, edgeLog,
    ite_eq_right (not_not.mpr rfl), Real.exp_zero, mul_one, base, ← Real.rpow_add (hp i),
    ratio, hx, Real.rpow_sub (hp i), Real.rpow_one]
  field_simp [(hp i).ne']

theorem log_scaled {p : Perm (Fin b) → ℝ} (h : Law p (quinticPrice A))
    (hp : ∀ i, 0 < packetP A i) (hu : ∀ i, 0 < u i)
    (g : Perm (Fin b)) (hg : 0 < p g) (i : Fin b) :
    Real.log (scaled A u i (g i)) = Real.log (quinticPrice A i (g i)) -
      (3/10 * Real.log (packetP A i) + 3/10 * Real.log (packetP A (g i)) + edgeLog A i (g i)) +
      (Real.log (u (g i)) - Real.log (u i)) := by
  have hd := divisor_pos hp i (g i)
  have hi : 0 < base (packetP A i) := Real.rpow_pos_of_pos (hp i) _
  have hj : 0 < base (packetP A (g i)) := Real.rpow_pos_of_pos (hp _) _
  rw [scaled, of_apply, Real.log_mul (div_pos (h.supported g hg i) hd).ne'
      (div_pos (hu _) (hu _)).ne', Real.log_div (h.supported g hg i).ne' hd.ne',
    Real.log_div (hu _).ne' (hu _).ne', divisor, Real.log_mul (mul_pos hi hj).ne'
      (Real.exp_pos _).ne', Real.log_mul hi.ne' hj.ne', Real.log_exp, base, base,
    Real.log_rpow (hp i), Real.log_rpow (hp (g i))]

theorem log_permutation {p : Perm (Fin b) → ℝ} (h : Law p (quinticPrice A))
    (hp : ∀ i, 0 < packetP A i) (hu : ∀ i, 0 < u i)
    (g : Perm (Fin b)) (hg : 0 < p g) :
    (∑ i, Real.log (quinticPrice A i (g i))) =
      (∑ i, Real.log (scaled A u i (g i))) + 3/5 * (∑ i, Real.log (packetP A i)) +
      (∑ i with i ≠ g i, movingLog A i (g i))/5 := by
  have ht : ∑ i, edgeLog A i (g i) = (∑ i with i ≠ g i, movingLog A i (g i))/5 := by
    rw [Finset.sum_div, Finset.sum_filter]
    rfl
  simp_rw [log_scaled h hp hu g hg]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ht,
    Equiv.sum_comp g (fun i => Real.log (packetP A i)), Equiv.sum_comp g (fun i => Real.log (u i))]
  ring

theorem objective_shift {p : Perm (Fin b) → ℝ} (h : Law p (quinticPrice A))
    (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i) (hu : ∀ i, 0 < u i) :
    objective p (quinticPrice A) ≤ objective p (scaled A u) + 3/5 * Real.log A.permanent.re := by
  have he (g : Perm (Fin b)) :
      p g * (∑ i, Real.log (quinticPrice A i (g i))) ≤
        p g * ((∑ i, Real.log (scaled A u i (g i))) + 3/5 * Real.log A.permanent.re) := by
    rcases (h.nonneg g).eq_or_lt with hz|hg
    · simp [← hz]
    apply mul_le_mul_of_nonneg_left _ hg.le
    rw [log_permutation h hp hu g hg]
    linarith only [quintic_cycle hA hp g]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun g _ => he g
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h.total, one_mul] at ht
  unfold objective
  linarith only [ht]

end Five
end Lieb
