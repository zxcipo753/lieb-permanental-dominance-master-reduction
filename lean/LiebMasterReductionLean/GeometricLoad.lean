module

public import LiebMasterReductionLean.Frame

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Balance

variable {n : ℕ} [NeZero n]

/-- A lower geometric mean bound implies every weighted arithmetic mean
bound with unit product weights. -/
theorem weighted_amgm (f w : Fin n → ℝ) {z : ℝ} (hf : ∀ k, 0 ≤ f k)
    (hw : ∀ k, 0 ≤ w k) (hu : ∏ k, w k = 1) (he : z^n ≤ ∏ k, f k) :
    n * z ≤ ∑ k, f k * w k := by
  have h := Rows.amgm (fun k => f k * w k) fun k => mul_nonneg (hf k) (hw k)
  rw [Finset.prod_mul_distrib,hu,mul_one] at h
  apply le_of_pow_le_pow_left₀ (NeZero.ne n)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hf _) (hw _))
  rw [mul_pow, mul_comm]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans h

theorem sum_geometric (J : Type) [Fintype J] (f : J → Fin n → ℝ) (z : J → ℝ)
    (hf : ∀ j k, 0 ≤ f j k) (hz : ∀ j, 0 ≤ z j) (he : ∀ j, z j ^ n ≤ ∏ k, f j k) :
    (1+∑ j, z j)^n ≤ ∏ k, (1 + ∑ j, f j k) := by
  let y (k : Fin n) := 1 + ∑ j, f j k
  have hy (k) : 0 < y k := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => hf j k)
  let t := (∏ k, y k) ^ ((n : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (Finset.prod_nonneg fun k _ => (hy k).le) _
  have ht' : t^n = ∏ k, y k :=
    Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun k _ => (hy k).le) (NeZero.ne n)
  let w (k : Fin n) := t/y k
  have hw (k) : 0 ≤ w k := div_nonneg ht (hy k).le
  have hu : ∏ k, w k = 1 := by
    unfold w
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ht',
      div_self (Finset.prod_pos (fun k _ => hy k)).ne']
  have h0 := weighted_amgm (fun _ => 1) w (z := 1) (fun _ => zero_le_one) hw hu (by simp)
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    weighted_amgm (f j) w (hf j) hw hu (he j)
  have hh : 1 + ∑ j, z j ≤ t := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : 0 < (n:ℝ))
    rw [mul_add,Finset.mul_sum]
    refine (add_le_add h0 h1).trans (le_of_eq ?_)
    rw [Finset.sum_comm (s := Finset.univ (α := J)), ← Finset.sum_add_distrib]
    have e (k : Fin n) : 1 * w k + ∑ j, f j k * w k = t := by
      rw [← Finset.sum_mul, ← add_mul]
      exact mul_div_cancel₀ _ (hy k).ne'
    simp_rw [e]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (pow_le_pow_left₀ (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hz j)) hh n).trans_eq ht'

end Balance

namespace Five

variable {b : ℕ} {A : Pack 5 b} {x : Fin b → ℝ}

def variance (A : Pack 5 b) (x : Fin b → ℝ) (i : Fin b) (k : Fin 5) :=
  ∑ j, rowEnergy (block A i j) k * Balance.coefficient (x j)

theorem variance_ge (hu : ∀ r, A r r = 1) (hx : ∀ i, 0 ≤ x i) (i : Fin b) (k : Fin 5) :
    Balance.coefficient (x i) ≤ variance A x i k := by
  refine (le_mul_of_one_le_left (Balance.coefficient_nonneg (hx i))
    (unit_energy hu i k)).trans ?_
  exact Finset.single_le_sum (f := fun j => rowEnergy (block A i j) k * Balance.coefficient (x j))
    (fun j _ => mul_nonneg (energy_nonneg _ _) (Balance.coefficient_nonneg (hx j))) (Finset.mem_univ i)

theorem variance_product (hA : A.PosSemidef) (hu : ∀ r, A r r = 1) (hx : ∀ i, 0 ≤ x i)
    (he : Balance.update (internalLoad A) (loadMatrix A) x = x) (i : Fin b) :
    (1+x i)^5 ≤ ∏ k, (1 + variance A x i k) := by
  have e : ∑ j, frame A i j * Balance.coefficient (x j) = x i := by
    rw [frame_update,he]
  conv_lhs => rw [← e]
  apply Balance.sum_geometric (Fin b)
    (fun j k => rowEnergy (block A i j) k * Balance.coefficient (x j))
    (fun j => frame A i j * Balance.coefficient (x j))
  · exact fun j _ => mul_nonneg (energy_nonneg _ _) (Balance.coefficient_nonneg (hx j))
  · exact fun j => mul_nonneg (frame_nonneg A i j) (Balance.coefficient_nonneg (hx j))
  · intro j
    rw [mul_pow, Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (frame_bound hA hu i j)
      (pow_nonneg (Balance.coefficient_nonneg (hx j)) _)

end Five
end Lieb
