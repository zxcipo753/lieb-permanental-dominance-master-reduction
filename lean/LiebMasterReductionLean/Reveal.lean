module

public import LiebMasterReductionLean.RevealSparse

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Reveal
variable {b : ℕ}

def moving (V : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) :=
  ∑ j ∈ Finset.univ.erase i, V i j

def probability (V : Matrix (Fin b) (Fin b) ℝ) (i k : Fin b) :=
  if moving V i = 0 then if i = k then (1 : ℝ) else 0
  else if i = k then 0 else V i k / moving V i

theorem moving_nonneg {V : Matrix (Fin b) (Fin b) ℝ} (hn : ∀ i j, 0 ≤ V i j) (i : Fin b) :
    0 ≤ moving V i := Finset.sum_nonneg fun j _ => hn i j

theorem probability_nonneg {V : Matrix (Fin b) (Fin b) ℝ} (hn : ∀ i j, 0 ≤ V i j) (i k : Fin b) :
    0 ≤ probability V i k := by
  unfold probability
  split <;> split <;> first | exact div_nonneg (hn i k) (moving_nonneg hn i) | norm_num

theorem probability_sum (V : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) :
    ∑ k, probability V i k = 1 := by
  by_cases h : moving V i = 0
  · simp [probability,h]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [probability, h, ite_false, ite_true, zero_add]
  rw [Finset.sum_congr rfl (g := fun k => V i k / moving V i) (fun k hk =>
    ite_eq_right (Finset.mem_erase.mp hk).1.symm), ← Finset.sum_div]
  exact div_self h

def row (d z : Fin b → ℝ) (i k j : Fin b) :=
  if j = i then d i else if j = k then z i else 0

theorem mixture {V : Matrix (Fin b) (Fin b) ℝ} (hn : ∀ i j, 0 ≤ V i j) (i j : Fin b) :
    V i j = ∑ k, probability V i k * row V.diag (moving V) i k j := by
  by_cases hji : j = i
  · subst j
    simp [row, ← Finset.sum_mul, probability_sum]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => by
    simp [row, hji, Ne.symm hk])]
  by_cases hz : moving V i = 0
  · have he := Finset.single_le_sum (f := V i) (fun k _ => hn i k)
      (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
    have hj : V i j = 0 := (he.trans_eq hz).antisymm (hn i j)
    simp [hj,row,hji,hz]
  simp [row,hji,probability,hz,Ne.symm hji]

theorem sparse_rows (d z : Fin b → ℝ) (g : Fin b → Fin b) :
    ∑ p : Perm (Fin b), ∏ i, row d z i (g i) (p i) ≤
      ∏ i, Real.sqrt (d i^2 + z i^2) := by
  refine le_trans (le_of_eq ?_) (sparse d z g)
  have hf : ∀ p ∈ (Finset.univ : Finset (Perm (Fin b))),
      (∏ i, row d z i (g i) (p i)) ≠ 0 → ∀ i, p i = i ∨ p i = g i := by
    intro p _ h i
    by_contra! he
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [row,he.1,he.2]))
  rw [← Finset.sum_filter_of_ne hf]
  refine Finset.sum_congr rfl fun p hp => Finset.prod_congr rfl fun i _ => ?_
  by_cases hpi : p i = i
  · simp [row,hpi]
  · simp only [row, ite_eq_right hpi, ite_eq_left (allowed_apply hp i hpi)]

/-- A direct proof of the product bound in Section 2 by averaging over
one possible moving destination per row. Zero masses are included. -/
theorem product_bound {V : Matrix (Fin b) (Fin b) ℝ} (hn : ∀ i j, 0 ≤ V i j) :
    V.permanent ≤ ∏ i, Real.sqrt ((V i i)^2 + (moving V i)^2) := by
  let w (g : Fin b → Fin b) := ∏ i, probability V i (g i)
  have hs : ∑ g, w g = 1 := by
    unfold w
    rw [← Fintype.prod_sum]
    simp [probability_sum]
  have he (p : Perm (Fin b)) : (∏ i, V i (p i)) =
      ∑ g, w g * ∏ i, row V.diag (moving V) i (g i) (p i) := by
    calc
      _ = ∏ i, ∑ k, probability V i k * row V.diag (moving V) i k (p i) :=
        Finset.prod_congr rfl fun i _ => mixture hn _ _
      _ = _ := by rw [Fintype.prod_sum]; simp only [Finset.prod_mul_distrib, w]
  rw [perm_rows]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine le_trans ?_ (le_of_eq (show (∑ g, w g * ∏ i, Real.sqrt ((V i i)^2 + (moving V i)^2)) =
    _ by rw [← Finset.sum_mul, hs, one_mul]))
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sparse_rows _ _ g)
    (Finset.prod_nonneg fun i _ => probability_nonneg hn i _)

end Reveal
end Lieb
