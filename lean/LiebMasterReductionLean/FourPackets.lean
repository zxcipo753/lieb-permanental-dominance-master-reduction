module

public import LiebMasterReductionLean.QuartetMatching

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ} {A : Pack a b}

def pdMatrix (A : Pack a b) := Matrix.of fun i j =>
  maxPD (block A i j) / Real.sqrt (packetP A i * packetP A j)

theorem pdMatrix_unit (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i)
    (i : Fin b) : pdMatrix A i i = 1 := by
  rw [pdMatrix, of_apply, pd_diag hA, ← sq, Real.sqrt_sq (hp i).le, div_self (hp i).ne']

theorem pdMatrix_symm (hA : A.PosSemidef) : (pdMatrix A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [pdMatrix, of_apply, of_apply, pd_symm hA i j, mul_comm]

theorem pdMatrix_sq (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i) (i j : Fin b) :
    pdMatrix A i j ^ 2 ≤ 1 := by
  have h := mul_pos (hp i) (hp j)
  rw [pdMatrix, of_apply, div_pow, Real.sq_sqrt h.le, div_le_one h]
  exact pd_edge hA i j

theorem pdMatrix_perm (hp : ∀ i, 0 < packetP A i) :
    (prices A maxPD).permanent = (∏ i, packetP A i) * (pdMatrix A).permanent := by
  let f := fun i => Real.sqrt (packetP A i)
  have he (i j : Fin b) : prices A maxPD i j = f i * pdMatrix A i j * f j := by
    have hx : 0 < f i := Real.sqrt_pos.mpr (hp i)
    have hy : 0 < f j := Real.sqrt_pos.mpr (hp j)
    rw [prices, of_apply, pdMatrix, of_apply, Real.sqrt_mul (hp i).le]
    change _ = f i * (_ / (f i * f j)) * f j
    field_simp
  rw [scaled_perm f f he, ← sq, ← Finset.prod_pow]
  have hx (i) : f i ^ 2 = packetP A i := Real.sq_sqrt (hp i).le
  simp_rw [hx]

theorem matching_pair {A : Pack 5 b} (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i)
    (i j : Fin b) (hij : i ≠ j) :
    (∏ k ∈ ({i,j} : Finset (Fin b)), packetP A k) * (1+5 * pdMatrix A i j ^ 2) ≤
      packetValue A {i,j} := by
  have hx := mul_pos (hp i) (hp j)
  rw [Finset.prod_pair hij, pdMatrix, of_apply, div_pow, Real.sq_sqrt hx.le, mul_add, mul_one,
    mul_left_comm _ (5:ℝ), mul_div_cancel₀ _ hx.ne']
  exact five_gain hA hij

theorem matching_two {A : Pack 5 b} (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i)
    (i j k l : Fin b) (hij : i ≠ j) (hkl : k ≠ l)
    (hd : Disjoint ({i,j} : Finset (Fin b)) {k,l})
    (hu : ({i,j} : Finset (Fin b)) ∪ {k,l} = Finset.univ) :
    (∏ r, packetP A r) * ((1+5*pdMatrix A i j^2)*(1+5*pdMatrix A k l^2)) ≤ A.permanent.re := by
  have h := mul_le_mul (matching_pair hA hp i j hij) (matching_pair hA hp k l hkl)
    (mul_nonneg (Finset.prod_nonneg fun r _ => (hp r).le) (by positivity)) (value_nonneg hA _)
  have ht := h.trans (value_union hA hd)
  rwa [mul_mul_mul_comm, ← Finset.prod_union hd, hu, value_univ] at ht

theorem maxPD_four_pos {A : Pack 5 4} (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i) :
    (prices A maxPD).permanent ≤ A.permanent.re := by
  have hh := Four.matching_bound _ (pdMatrix_symm hA) (pdMatrix_unit hA hp) (pdMatrix_sq hA hp)
  have ht := mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg
    (s := Finset.univ) (fun i _ => (hp i).le))
  have h₁ := matching_two hA hp 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h₂ := matching_two hA hp 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have h₃ := matching_two hA hp 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
  rw [pdMatrix_perm hp]
  linarith only [ht,h₁,h₂,h₃]

theorem maxPD_four {A : Pack 5 4} (hA : A.PosSemidef) :
    (prices A maxPD).permanent ≤ A.permanent.re := by
  by_cases hp : ∀ i, 0 < packetP A i
  · exact maxPD_four_pos hA hp
  push Not at hp
  obtain ⟨i,hi⟩ := hp
  have he : ∀ j, maxPD (block A i j) = 0 := by
    intro j
    have h := pd_edge hA i j
    rw [hi.antisymm (packetP_nonneg hA _), zero_mul] at h
    exact (sq_eq_zero_iff.mp (h.antisymm (sq_nonneg _)))
  rw [perm_rows, Finset.sum_eq_zero (fun g _ => Finset.prod_eq_zero (Finset.mem_univ i) (he (g i)))]
  exact (Complex.nonneg_iff.mp (permanent_nonneg hA)).1

theorem fifth_four {A : Pack 5 4} (hA : A.PosSemidef) :
    fifthChain A (fifthDiag A) ∧ fifthChain A (allowance A) ∧
    ∀ d : Fin 4 → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ allowance A i) →
      ((movingMax A d).permanent : ℂ) ≤ A.permanent :=
  fifth_complete_at hA ((cast_mono ((fifth_max_price hA).trans (maxPD_four hA))).trans
    (real_cast (permanent_nonneg hA)).le)

end Lieb
