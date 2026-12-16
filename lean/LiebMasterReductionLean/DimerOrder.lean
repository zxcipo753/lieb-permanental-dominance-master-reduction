module

public import LiebMasterReductionLean.DimerDerivative

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Dimers
open Real Set Filter Topology
variable {I : Type} [DecidableEq I] {S T : Finset I} {e f : I × I} {i j : I}

variable {w a : Weights I}

theorem raw_eq (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i j = a i j) (l : List (I × I)) :
    raw w l S = raw a l S := by
  induction l generalizing S with
  | nil => rfl
  | cons e l ih =>
    rw [raw,raw,ih h]
    by_cases he : live e S
    · have hs : cut e S ⊆ S := fun k hk =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      rw [h _ he.1 _ he.2.1 he.2.2,ih (fun i hi j hj => h i (hs hi) j (hs hj))]
    simp [flag,he]

theorem raw_zero (l : List (I × I)) (S : Finset I) : raw 0 l S = 1 := by
  induction l generalizing S with
  | nil => rfl
  | cons e l ih => simp [raw,ih]

theorem raw_mono (h : ∀ i j, i ≠ j → 0 ≤ w i j) (ha : ∀ i j, i ≠ j → w i j ≤ a i j)
    (l : List (I × I)) (S : Finset I) : 1 ≤ raw w l S ∧ raw w l S ≤ raw a l S := by
  induction l generalizing S with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e l ih =>
    rw [raw,raw]
    by_cases he : live e S
    · simp only [flag,ite_eq_left he,mul_one]
      have hh := h _ _ he.2.2
      have hg := ha _ _ he.2.2
      have hu := zero_le_one.trans (ih (cut e S)).1
      exact ⟨(ih S).1.trans (le_add_of_nonneg_right (mul_nonneg hh hu)),
        add_le_add (ih S).2 (mul_le_mul hg (ih _).2 hu (hh.trans hg))⟩
    simp only [flag,ite_eq_right he,mul_zero,zero_mul,add_zero]
    exact ih S

theorem raw_cont (l : List (I × I)) (S : Finset I) :
    Continuous (fun w : Weights I => raw w l S) := by
  induction l generalizing S with
  | nil => exact continuous_const
  | cons e l ih =>
    simp only [raw]
    exact (ih S).add (((continuous_apply_apply _ _).mul continuous_const).mul (ih _))

variable [Fintype I]

theorem Z_cont (S : Finset I) : Continuous (fun w : Weights I => Z w S) := raw_cont _ _
theorem Z_zero (S : Finset I) : Z 0 S = 1 := raw_zero _ _
theorem Z_mono (h : ∀ i j, i ≠ j → 0 ≤ w i j) (ha : ∀ i j, i ≠ j → w i j ≤ a i j)
    (S : Finset I) : Z w S ≤ Z a S := (raw_mono h ha _ S).2
theorem Z_one (h : ∀ i j, i ≠ j → 0 ≤ w i j) (S : Finset I) :
    1 ≤ Z w S := (raw_mono h (fun _ _ _ => le_rfl) _ S).1
theorem Z_pos (h : ∀ i j, i ≠ j → 0 ≤ w i j) (S : Finset I) :
    0 < Z w S := zero_lt_one.trans_le (Z_one h S)

end Dimers
end Lieb
