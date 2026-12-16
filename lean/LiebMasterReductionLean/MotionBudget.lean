module

public import LiebMasterReductionLean.MotionScale

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Motion
open Transfer
variable {b a d : ℕ}

variable {X : Lists d a b}

local notation "P" => packetP (Xᴴ * X)

def budget (a k : ℕ) : ℝ := (1 + (a:ℝ))^k - 1

theorem budget_nonneg (a k) : 0 ≤ budget a k :=
  sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem budget_step {w p r : ℝ} (k : ℕ) (hw : 0 ≤ w) (hu : w ≤ 1)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hr : r ≤ w*p) :
    1 + budget a (k+1) * r ≤ (1+(a:ℝ)*w) * (1+budget a k*p) := by
  have h₁ := mul_le_mul_of_nonneg_left hr (budget_nonneg a (k+1))
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw hq)
    (Nat.cast_nonneg (α:=ℝ) a)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp hu) (budget_nonneg a k)
  unfold budget at *
  rw [pow_succ] at h₁ ⊢
  linarith only [h₁,h₂,h₃]

theorem exchange (ha : 1 ≤ a) {i j : Fin b} (hij : i ≠ j) :
    P i * P j + (a:ℝ) * reciprocal X i j ^ 2 ≤ packetValue (Xᴴ * X) {i,j} := by
  cases a with
  | zero => omega
  | succ n => exact reciprocal_gain X hij (reciprocal_nn X i j) le_rfl

theorem pair (ha : 1 ≤ a) (hp : ∀ i, 0 < P i) (i j : Fin b) (hij : i ≠ j) :
    (∏ k ∈ ({i,j} : Finset (Fin b)), P k) * (1+(a:ℝ)*W X i j ^ 2) ≤
      packetValue (Xᴴ * X) {i,j} := by
  have hx := mul_pos (hp i) (hp j)
  rw [Finset.prod_pair hij,W,of_apply,div_pow,Real.sq_sqrt hx.le,mul_add,mul_one,
    mul_left_comm _ (a:ℝ),mul_div_cancel₀ _ hx.ne']
  exact exchange ha hij

theorem pair_five (ha : 5 ≤ a) (hp : ∀ i, 0 < P i) (i j : Fin b) (hij : i ≠ j) :
    (∏ k ∈ ({i,j} : Finset (Fin b)), P k) * (1+5*W X i j ^ 2) ≤
      packetValue (Xᴴ * X) {i,j} := by
  refine le_trans ?_ (pair (by omega : 1 ≤ a) hp i j hij)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (sq_nonneg _)))
    (Finset.prod_nonneg fun k _ => (hp k).le)

end Motion
end Lieb
