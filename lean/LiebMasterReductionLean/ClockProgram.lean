module

public import LiebMasterReductionLean.ClockTailCost
public import LiebMasterReductionLean.ClockTable0
public import LiebMasterReductionLean.ClockTable1
public import LiebMasterReductionLean.ClockTable2
public import LiebMasterReductionLean.ClockTable3
public import LiebMasterReductionLean.ClockTable4
public import LiebMasterReductionLean.ClockTable5
public import LiebMasterReductionLean.ClockTable6
public import LiebMasterReductionLean.ClockTable7
public import LiebMasterReductionLean.ClockTable8

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def table (n : ℕ) : Panel :=
  if n < 92 then table0 else if n < 121 then table1 else if n < 150 then table2
  else if n < 179 then table3 else if n < 208 then table4 else if n < 237 then table5
  else if n < 266 then table6 else if n < 320 then table7 else table8

theorem table_ok (n : ℕ) : (table n).Proved := by
  unfold table
  split
  · exact proved0
  split
  · exact proved1
  split
  · exact proved2
  split
  · exact proved3
  split
  · exact proved4
  split
  · exact proved5
  split
  · exact proved6
  split
  · exact proved7
  exact proved8

def coeff (n : ℕ) :=
  if n < 360 then val (table n).coeff else Far.coefficient (n-360)

def minor (x : ℝ) (n : ℕ) (s : ℝ) :=
  if n < 360 then (table n).eval x (s / coeff n) else Far.tail x (n-360)

theorem coeff_pos (n : ℕ) : 0 < coeff n := by
  unfold coeff
  split
  · exact Panel.positive (table_ok n).1
  exact Far.coeff_pos _

theorem coefficient_hit {n : ℕ} (hn : n < 360) : coeff n = val (table n).coeff := ite_eq_left hn

theorem minor_mono (x : ℝ) (hx : validShape x) (n : ℕ) :
    MonotoneOn (minor x n) (Set.Ici 0) := by
  intro a ha b hb he
  unfold minor
  split
  · have hp := (coeff_pos n).le
    exact (Panel.supported (table_ok n).1 hx).mono (div_nonneg ha hp) (div_nonneg hb hp)
      (div_le_div_of_nonneg_right he hp)
  exact le_rfl

theorem minor_concave (x : ℝ) (hx : validShape x) (n : ℕ) :
    ConcaveOn ℝ (Set.Ici 0) (minor x n) := by
  unfold minor
  by_cases h : n < 360
  · simp only [ite_eq_left h]
    exact (Panel.supported (table_ok n).1 hx).scale _ (coeff_pos _)
  simp only [ite_eq_right h]
  refine ⟨convex_Ici _,?_⟩
  intro a ha b hb u v hu hv he
  simp only [smul_eq_mul,← add_mul,he,one_mul,le_refl]

def continuation (x : ℝ) := survive 360 * mix x Far.low.total Far.high.total

theorem sum_minor (x : ℝ) (g : ℕ → ℝ) :
    HasSum (fun n => mass n * minor x n (g n))
      ((∑ n ∈ Finset.range 360, mass n * minor x n (g n)) + continuation x) := by
  rw [add_comm]
  apply (hasSum_nat_add_iff 360).mp
  refine ((Far.tail_sum x).mul_left (survive 360)).congr_fun fun n => ?_
  rw [minor,ite_eq_right (by omega : ¬ n+360 < 360),Nat.add_sub_cancel,
    add_comm n,mass_add,mul_assoc]

def plan : Schedule where
  k := coeff
  F := minor
  pos := coeff_pos
  mono := minor_mono
  concave := minor_concave
  finite x _ a _ i j :=
    (sum_minor x (fun n => a * atTime coeff j (i+n))).summable

end Clock
end Lieb
