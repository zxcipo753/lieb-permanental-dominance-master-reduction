module

public import LiebMasterReductionLean.LevelsGrid

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] {N : Matrix ι ι ℝ} {μ q : ℝ}

theorem best_coordinate (N : Matrix ι ι ℝ) (μ : ℝ)
    (hq : 0 < q) (hu : q < 1) (i : ι) :
    ∃ a, (∃ v, feasible N q μ v ∧ v i = a) ∧ ∀ v, feasible N q μ v → v i ≤ a := by
  by_cases hl : ∃ n : ℕ, ∃ v, feasible N q μ v ∧ v i = q^n
  · refine ⟨q^Nat.find hl,Nat.find_spec hl,fun v hv => ?_⟩
    rcases (hv i).1 with he|⟨n,he⟩
    · rw [he]; positivity
    rw [he]
    exact pow_le_pow_of_le_one hq.le hu.le (Nat.find_min' hl ⟨v,hv,he⟩)
  refine ⟨0,⟨0,zero_feasible N q μ,rfl⟩,fun v hv => ?_⟩
  rcases (hv i).1 with he|⟨n,he⟩
  · exact he.le
  exact (hl ⟨n,v,hv,he⟩).elim

/-- A greatest solution is obtained one coordinate at a time. Taking
all the maxima simultaneously only increases every right hand side. -/
theorem greatest (hn : ∀ i j, 0 ≤ N i j) (μ : ℝ) (hq : 0 < q) (hu : q < 1) :
    ∃ v, feasible N q μ v ∧ ∀ w, feasible N q μ w → w ≤ v := by
  choose v hv using best_coordinate N μ hq hu
  have hmax (w) (hw : feasible N q μ w) : w ≤ v := fun i => (hv i).2 w hw
  refine ⟨v,?_,hmax⟩
  intro i
  obtain ⟨w,hw,he⟩ := (hv i).1
  rw [← he]
  exact ⟨(hw i).1,(hw i).2.trans (monotone_row hn (hmax w hw) i)⟩

structure Maximal (N : Matrix ι ι ℝ) (q μ : ℝ) (v : ι → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ N i j
  pos : 0 < q
  lt : q < 1
  valid : feasible N q μ v
  maximal : ∀ w, feasible N q μ w → w ≤ v
  live : ∃ i, 0 < v i

theorem solution [DecidableEq ι] (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j)
    (hp : 0 < μ) (he : μ < ‖N‖) (hq : 0 < q) (hu : q < 1) :
    ∃ v, Maximal N q μ v := by
  obtain ⟨v,hv,hh⟩ := greatest hn μ hq hu
  obtain ⟨w,hw,i,hi⟩ := start hs hn hp he hq hu
  exact ⟨v,hn,hq,hu,hv,hh,i,hi.trans_le (hh w hw i)⟩

end Levels
end Lieb
