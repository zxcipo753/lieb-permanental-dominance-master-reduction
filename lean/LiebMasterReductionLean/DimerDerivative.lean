module

public import LiebMasterReductionLean.DimerEdge

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Dimers
open Real Set Filter Topology
variable {I : Type} [DecidableEq I] {S T : Finset I} {e f : I × I} {i j : I}

variable {w a : Weights I}

theorem mark_self (a w : Weights I) (l : List (I × I)) (S : Finset I) (e : I × I) :
    marked a (raw w (e::l)) S e = marked a (raw w l) S e := by
  have hz : flag e (cut e S) = 0 := ite_eq_right (by simp [live_cut])
  rw [propagate]
  simp only [marked,hz,mul_zero,zero_mul,add_zero]

theorem propagate_sum (a w : Weights I) (l : List (I × I)) (S : Finset I) (e : I × I) :
    (l.map (marked a (raw w (e::l)) S)).sum =
    (l.map (marked a (raw w l) S)).sum +
      w e.1 e.2 * flag e S * (l.map (marked a (raw w l) (cut e S))).sum := by
  rw [show marked a (raw w (e::l)) S = _ from funext (propagate a w l S e)]
  rw [List.sum_map_add,List.sum_map_mul_left]

theorem raw_deriv {g : ℝ → Weights I} {x : ℝ}
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (a i j) x) (l : List (I × I)) (S : Finset I) :
    HasDerivAt (fun t => raw (g t) l S)
      (l.map (marked a (raw (g x) l) S)).sum x := by
  induction l generalizing S with
  | nil => simp only [raw,List.map_nil,List.sum_nil];exact hasDerivAt_const _ _
  | cons e l ih =>
    rw [List.map_cons,List.sum_cons,mark_self,propagate_sum]
    have hh := (ih S).add (((hg e.1 e.2).mul_const (flag e S)).mul (ih (cut e S)))
    convert hh using 1
    · funext t
      rw [raw]
      rfl
    unfold marked
    ring

variable [Fintype I]

/-- A matching can use either orientation of an unordered edge, and
using one removes both endpoints. -/
def Z (w : Weights I) := raw w Finset.univ.toList

def sumEdge (S : Finset I) (g : I → I → ℝ) := ∑ i ∈ S, ∑ j ∈ S.erase i, g i j

theorem mark_sum (w : Weights I) (F : Finset I → ℝ) (S : Finset I) :
    ∑ i, ∑ j, marked w F S (i,j) =
      sumEdge S (fun i j => w i j * F ((S.erase i).erase j)) := by
  unfold sumEdge
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (f:=fun i => ∑ j, marked w F S (i,j)) (by
      intro i _ hi; simp [marked,flag,live,hi])]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (S.erase i))
    (f:=fun j => marked w F S (i,j)) (by
      intro j _ hj
      have hn : ¬ live (i,j) S := by
        simp only [live,Finset.mem_erase] at *
        grind
      simp [marked,flag,hn])]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  simp [marked,flag,live,hne.symm,hj,hi,cut]

theorem Z_deriv {g : ℝ → Weights I} {x : ℝ}
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (a i j) x) (S : Finset I) :
    HasDerivAt (fun t => Z (g t) S)
      (sumEdge S (fun i j => a i j * Z (g x) ((S.erase i).erase j))) x := by
  have h := raw_deriv hg Finset.univ.toList S
  rw [Finset.sum_map_toList,Fintype.sum_prod_type,mark_sum] at h
  exact h

end Dimers
end Lieb
