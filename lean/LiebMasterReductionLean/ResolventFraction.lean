module

public import LiebMasterReductionLean.ResolventParts

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Resolvent
open Real Set Filter MeasureTheory Topology
/-- Integer convergents with a selectable terminal value, at the argument p/q.
Both endpoints advance by the same matrix with nonnegative entries. -/
def step (p q n : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  let u := q * a.2 + (n+1)*p*a.1
  (u,u+(n+1)*p*a.2)

def cf (p q : ℕ) (a : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | _, 0 => a
  | n, l+1 => step p q n (cf p q a (n+1) l)

def diff (x : ℝ) (n : ℕ) (a : ℕ × ℕ) : ℝ := a.2 * V x n - a.1 * M x n

variable {x : ℝ} {p q : ℕ}

theorem diff_step (hx : 0 < x) (he : (q:ℝ)*x = p) (n : ℕ) (a : ℕ × ℕ) :
    diff x n (step p q n a) = ((n:ℝ)+1)*p*x * diff x (n+1) a := by
  simp only [step,diff,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [split n hx,recurrence n hx,← he]
  ring

theorem cf_lower (hx : 0 < x) (he : (q:ℝ)*x = p) (n l : ℕ) :
    0 ≤ diff x n (cf p q (0,1) n l) := by
  induction l generalizing n with
  | zero => simpa [cf,diff] using V_nn n hx
  | succ l ih =>
    rw [cf,diff_step hx he]
    exact mul_nonneg (by positivity) (ih _)

theorem cf_upper (hx : 0 < x) (he : (q:ℝ)*x = p) (n l : ℕ) :
    diff x n (cf p q (1,1) n l) ≤ 0 := by
  induction l generalizing n with
  | zero => simpa [cf,diff] using sub_nonpos.mpr (V_le n hx)
  | succ l ih =>
    rw [cf,diff_step hx he]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (ih _)

theorem cf_pos (p : ℕ) (hq : 0 < q) {a : ℕ × ℕ} (ha : 0 < a.2) (n l : ℕ) :
    0 < (cf p q a n l).2 := by
  induction l generalizing n with
  | zero => exact ha
  | succ l ih =>
    have h := ih (n+1)
    simp only [cf,step]
    positivity

theorem lower (p q l : ℕ) {r : ℝ} {u v : ℕ}
    (hx : 0 < x) (he : (q:ℝ)*x = p) (hq : 0 < q)
    (hr : (v:ℝ)*r = u) (hv : 0 < v)
    (hc : u * (cf p q (0,1) 0 l).2 ≤ v * (cf p q (0,1) 0 l).1) : r ≤ I x := by
  let a := cf p q (0,1) 0 l
  have h : (a.1:ℝ) ≤ a.2 * I x := by
    simpa only [a,I,diff,initial,mul_one,sub_nonneg] using cf_lower hx he 0 l
  have ha : 0 < (a.2 : ℝ) := by exact_mod_cast cf_pos p hq (a:=(0,1)) (by decide) 0 l
  have hs : (u:ℝ) * a.2 ≤ (v:ℝ) * a.1 := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (mul_pos (Nat.cast_pos.mpr hv : (0:ℝ) < v) ha)
  rw [mul_right_comm,hr]
  exact hs.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_assoc _ _ _).symm)

theorem upper (p q l : ℕ) {r : ℝ} {u v : ℕ}
    (hx : 0 < x) (he : (q:ℝ)*x = p) (hq : 0 < q)
    (hr : (v:ℝ)*r = u) (hv : 0 < v)
    (hc : v * (cf p q (1,1) 0 l).1 ≤ u * (cf p q (1,1) 0 l).2) : I x ≤ r := by
  let a := cf p q (1,1) 0 l
  have h : a.2 * I x ≤ (a.1:ℝ) := by
    simpa only [a,I,diff,initial,mul_one,sub_nonpos] using cf_upper hx he 0 l
  have ha : 0 < (a.2 : ℝ) := by exact_mod_cast cf_pos p hq (a:=(1,1)) (by decide) 0 l
  have hs : (v:ℝ) * a.1 ≤ (u:ℝ) * a.2 := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (mul_pos (Nat.cast_pos.mpr hv : (0:ℝ) < v) ha)
  rw [mul_right_comm _ _ r,hr,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hs

end Resolvent
end Lieb
