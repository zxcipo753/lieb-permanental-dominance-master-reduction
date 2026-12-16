module

public import LiebMasterReductionLean.LowProjection

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Dimers
open Real Set Filter Topology
variable {I : Type} [DecidableEq I] {S T : Finset I} {e f : I × I} {i j : I}

def live (e : I × I) (S : Finset I) := e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2

def cut (e : I × I) (S : Finset I) := (S.erase e.1).erase e.2

def flag (e : I × I) (S : Finset I) : ℝ := if live e S then 1 else 0

theorem cut_comm (e f : I × I) (S : Finset I) :
    cut e (cut f S) = cut f (cut e S) := by
  ext
  simp only [cut,Finset.mem_erase]
  tauto

theorem live_cut : live e (cut f S) ↔ live e S ∧
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
  simp only [live,cut,Finset.mem_erase]
  tauto

theorem flag_comm (e f : I × I) (S : Finset I) :
    flag f S * flag e (cut f S) = flag e S * flag f (cut e S) := by
  have he : live f S ∧ live e (cut f S) ↔ live e S ∧ live f (cut e S) := by
    rw [live_cut,live_cut]
    grind
  unfold flag
  split_ifs <;> norm_num
  all_goals tauto

abbrev Weights (I : Type) := I → I → ℝ

def raw (w : Weights I) : List (I × I) → Finset I → ℝ
  | [],_ => 1
  | e::l,S => raw w l S + w e.1 e.2 * flag e S * raw w l (cut e S)

def marked (a : Weights I) (g : Finset I → ℝ) (S : Finset I) (e : I × I) :=
  a e.1 e.2 * flag e S * g (cut e S)

theorem propagate (a w : Weights I) (l : List (I × I)) (S : Finset I) (e f : I × I) :
    marked a (raw w (e::l)) S f = marked a (raw w l) S f +
      w e.1 e.2 * flag e S * marked a (raw w l) (cut e S) f := by
  simp only [marked,raw,cut_comm e f S]
  linear_combination a f.1 f.2 * w e.1 e.2 * raw w l (cut f (cut e S)) * flag_comm e f S

end Dimers
end Lieb
