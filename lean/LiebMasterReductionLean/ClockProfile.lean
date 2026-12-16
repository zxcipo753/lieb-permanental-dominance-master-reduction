module

public import LiebMasterReductionLean.ClockLines

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
structure Profile where
  first : Line
  rest : List Line

namespace Profile
def follow (l : Line) : List Line → Bool
  | [] => true
  | r :: a => l.linked r && follow r a
def valid (p : Profile) := decide (440000000000 ≤ p.first.m) && follow p.first p.rest

def low (l : Line) (q : ℝ) : List Line → ℝ
  | [] => l.eval q
  | r :: a => min (l.eval q) (low r q a)

def value (p : Profile) (q : ℝ) := low p.first (axis q) p.rest

def select (l : Line) : List Line → ℕ → Line
  | [], _ => l
  | _::_, 0 => l
  | r::a, n+1 => select r a n

def get (p : Profile) (i : ℕ) := select p.first p.rest i

theorem head (l : Line) (q : ℝ) (a : List Line) : low l q a ≤ l.eval q := by
  cases a
  · exact le_rfl
  exact min_le_left _ _

theorem low_le (l : Line) (q : ℝ) (a : List Line) (i : ℕ) :
    low l q a ≤ (select l a i).eval q := by
  induction a generalizing l i with
  | nil => exact le_rfl
  | cons r a ih =>
    cases i
    · exact min_le_left _ _
    exact (min_le_right _ _).trans (ih r _)

theorem upper (p : Profile) (i : ℕ) (q : ℝ) : p.value q ≤ (p.get i).eval (axis q) :=
  low_le _ _ _ _

theorem touch {y : ℝ} (hy : 0 ≤ y) (l : Line) (a : List Line)
    (hv : follow l a = true) (ha : l.eval (axis y) ≤ low l (axis y) a → l.ready y) :
    ∃ r : Line, r.ready y ∧ r.eval (axis y) ≤ low l (axis y) a ∧ ∀ x, low l x a ≤ r.eval x := by
  induction a generalizing l with
  | nil => exact ⟨l,ha le_rfl,le_rfl,fun _ => le_rfl⟩
  | cons r a ih =>
    by_cases he : l.eval (axis y) ≤ low l (axis y) (r::a)
    · exact ⟨l,ha he,he,fun x => head l x _⟩
    rw [follow,Bool.and_eq_true] at hv
    rw [low,le_min_iff] at he
    have ht := le_of_not_ge (fun h => he ⟨le_rfl,h⟩)
    obtain ⟨p,h₁,h₂,h₃⟩ := ih r hv.2 (fun hh => Line.ready_next hv.1 hy (hh.trans ht))
    exact ⟨p,h₁,le_min (h₂.trans ht) h₂,fun x => (min_le_right _ _).trans (h₃ x)⟩

theorem supported {p : Profile} (h : p.valid = true) : Supported p.value := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  intro y hy
  obtain ⟨l,hr,hl,hu⟩ := touch hy p.first p.rest h.2 (fun _ => Line.ready_first h.1 hy)
  have hp : 0 ≤ val l.m := le_trans (by norm_num) hr.1
  refine ⟨val l.m*rate y,mul_nonneg hp (rate_pos _).le,Line.ready_axis hr,fun x _ => ?_⟩
  refine (hu (axis x)).trans ?_
  unfold value
  unfold Line.eval at hl ⊢
  linarith only [hl,mul_le_mul_of_nonneg_left (axis_support x y) hp]

end Profile

end Clock
end Lieb
