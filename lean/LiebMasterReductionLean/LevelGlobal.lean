module

public import LiebMasterReductionLean.LevelTransfer

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
namespace Net
variable {ι : Type} [Fintype ι] [LinearOrder ι] (G : Net ι) {i j k : ι}
variable {s : Schedule} {x : ι → ℝ} (hs : s.Paid) (hx : ∀ i, validShape (x i))
include hs hx

theorem both (i j : ι) :
    G.debit i j + G.debit j i ≤ G.credit s x i j + G.credit s x j i := by
  by_cases he : G.N i j = 0
  · have he' : G.N j i = 0 := (G.sym.apply i j).trans he
    simp [credit,debit,amount,(G.p_zero _ _).mpr he,(G.p_zero _ _).mpr he']
  have he' : G.N j i ≠ 0 := by rw [G.sym.apply i j]; exact he
  by_cases hh : i ∈ G.T ∧ j ∈ G.T
  · exact add_le_add (G.internal hs hx hh.1 hh.2 he) (G.internal hs hx hh.2 hh.1 he')
  rcases lt_trichotomy (G.stamp i) (G.stamp j) with h|h|h
  · have hj : j ∉ G.T := by
      intro hj
      refine hh ⟨G.mem_T.mpr ?_,hj⟩
      exact Nat.eq_zero_of_le_zero ((G.levels h).trans_eq (G.mem_T.mp hj))
    rw [add_comm,add_comm (G.credit s x i j)]
    exact G.external hs hx hj h he'
  · exact (he ((G.stamp_inj h) ▸ G.diag _)).elim
  have hi : i ∉ G.T := by
    intro hi
    refine hh ⟨hi,G.mem_T.mpr ?_⟩
    exact Nat.eq_zero_of_le_zero ((G.levels h).trans_eq (G.mem_T.mp hi))
  exact G.external hs hx hi h he

theorem total : (∑ i, survive (G.level i) * G.bill i) ≤ ∑ i, ∑ j, G.credit s x i j := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => G.both hs hx i j
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_comm (f:=fun i j => G.debit j i),
    Finset.sum_comm (f:=fun i j => G.credit s x j i)] at he
  have ht : (∑ i, survive (G.level i) * G.bill i) = ∑ i, ∑ j, G.debit i j := by
    simp only [debit,amount,bill,Finset.mul_sum,mul_assoc]
  rw [ht]
  linarith only [he]

end Net

end Levels
end Lieb
