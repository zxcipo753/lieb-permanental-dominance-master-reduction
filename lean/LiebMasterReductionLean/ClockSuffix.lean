module

public import LiebMasterReductionLean.ClockTraversal
public import LiebMasterReductionLean.ClockShift

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def tailSample (n : ℕ) :=
  quot (down 3324000000000 (falling (2*(360-n)))) (table n).coeff

theorem tail_sample {n m : ℕ} (hn : n < 360) (hm : 360 ≤ m + n) :
    val (tailSample n) ≤ response m 0 (weakA m) n := by
  have ha : scale m = scale (360-n) * scale (m+n-360) := by
    rw [← scale_add,show 360-n+(m+n-360) = m by omega]
  rw [response,atTime,ite_eq_left (Nat.zero_le _),Nat.sub_zero,
    show coeff (m+n) = Far.coefficient (m+n-360) from ite_eq_right (not_lt.mpr hm),
    coefficient_hit hn,weakA,ha,Far.coefficient]
  have hp := Panel.positive (table_ok n).1
  refine (quot_le _ (val_pos.mp hp)).trans (div_le_div_of_nonneg_right
    ((down_le _ _).trans ?_) hp.le)
  rw [show val 3324000000000 = 3.324 by norm_num [val,unit]]
  refine (mul_le_mul_of_nonneg_left (falling_range _).1 (by norm_num : (0:ℝ) ≤ 3.324)).trans_eq ?_
  rw [scale_mul]
  have := scale_pos (m+n-360)
  field_simp
  ring

def suffixEntry : ℕ → Entry
  | 0 => .zero
  | k+1 =>
    let n := 360-(k+1)
    (Entry.block n (n+1) (tailSample n)).add (suffixEntry k)

theorem suffix_covers {m k : ℕ} (hm : k ≤ m) (hk : k ≤ 360) :
    (suffixEntry k).Covers (response m 0 (weakA m)) (360-k) 360 := by
  induction k with
  | zero => exact Entry.empty _ _
  | succ k ih =>
    let n := 360-(k+1)
    have hn : n < 360 := by unfold n; omega
    have hb : n + 1 ≤ boundary n := (available n hn).1
    have hi := ih (by omega) (by omega)
    rw [show 360-k = n+1 by unfold n; omega] at hi
    rw [suffixEntry]
    refine Entry.joined (Nat.le_succ _) hn
      (Entry.block_bound (Nat.le_succ _) hb ?_) hi
    intro i ha hc
    obtain rfl : i = n := by omega
    exact ⟨response_nn _ _ _ (weak_pos _).le,tail_sample hn (by omega)⟩

end Clock
end Lieb
