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
def early (m : ℕ) : Stepper where
  stop l := boundary (m+l)-m
  sample l := ratio (weakZ m) (m+l) l

def late (m : ℕ) : Stepper where
  stop l := if l < m then m else boundary (l-m)+m
  sample l := if l < m then 0 else ratio (strongZ m) (l-m) l

theorem early_valid (m : ℕ) :
    (early (min m 360)).Valid (response m 0 (weakA m)) (360-min m 360) := by
  intro l hl
  have hm : m ≤ 360 := by omega
  rw [min_eq_left hm] at hl ⊢
  have hp := (available (m+l) (by omega)).1
  refine ⟨by simp only [early]; omega,?_⟩
  intro n hn ht hb hs
  simp only [early] at hs ⊢
  refine ⟨response_nn _ _ _ (weak_pos _).le,?_⟩
  rw [response,atTime,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
  exact ratio_le (weak_le m) (by omega) (by omega) (by omega) hn hb (by omega)

theorem late_valid (m : ℕ) :
    (late (min m 360)).Valid (response 0 m (strongA m)) 360 := by
  intro l hl
  by_cases he : l < min m 360
  · simp only [late,ite_eq_left he]
    refine ⟨he,?_⟩
    intro n _ _ _ _
    rw [val_zero]
    exact ⟨response_nn _ _ _ (strong_pos _).le,response_nn _ _ _ (strong_pos _).le⟩
  have hm : m ≤ 360 := by omega
  have hp := (available (l-m) (by omega)).1
  rw [min_eq_left hm] at he ⊢
  simp only [late,ite_eq_right he]
  refine ⟨by omega,?_⟩
  intro n hn ht hb hs
  refine ⟨response_nn _ _ _ (strong_pos _).le,?_⟩
  rw [response,Nat.zero_add,atTime,ite_eq_left (by omega : m ≤ n)]
  exact ratio_le (strong_le m) (by omega) (by omega) (by omega) hn hb ht

def lateEntry (m : ℕ) := (late m).run 360

theorem late_covers (m : ℕ) :
    (lateEntry (min m 360)).Covers (response 0 m (strongA m)) 0 360 :=
  Stepper.sound le_rfl (late_valid m)

end Clock
end Lieb
