module

public import LiebMasterReductionLean.LevelOrder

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
/-- The amount charged to a directed incidence before multiplying by its probability. -/
def edge (i j : ι) :=
  if i ∈ G.T then if j ∈ G.T then Toll.A (G.r i) else Toll.B (G.r i)
  else if j ∈ G.after i then (0.399:ℝ) else 0.092 * (1-G.p i j)
def bill (i : ι) := ∑ j, G.p i j * G.edge i j

theorem bill_top (hi : i ∈ G.T) :
    G.bill i = G.share i G.T * Toll.A (G.r i) + (1-G.share i G.T) * Toll.B (G.r i) := by
  rw [bill,← Finset.sum_add_sum_compl G.T,← G.share_compl,share,share,
    Finset.sum_mul,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [edge,ite_eq_left hi,ite_eq_left hj]
  exact Finset.sum_congr rfl fun j hj => by
    rw [edge,ite_eq_left hi,ite_eq_right (Finset.mem_compl.mp hj)]

theorem bill_later (hi : i ∉ G.T) :
    log (1+0.49*G.share i (G.after i)) ≤ G.bill i := by
  let S := G.after i
  refine (Toll.single (G.share_nn i S) (G.share_le i S)).trans ?_
  rw [bill,← Finset.sum_add_sum_compl S,← G.share_compl,share,share,
    Finset.mul_sum,Finset.mul_sum]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) (Finset.sum_le_sum ?_)
  · intro j hj
    rw [edge,ite_eq_right hi,ite_eq_left hj,mul_comm]
  intro j hj
  have he := Finset.mem_compl.mp hj
  rw [edge,ite_eq_right hi,ite_eq_right he]
  change 0.092*G.share i (G.after i)*G.p i j ≤ _
  linarith only [mul_le_mul_of_nonneg_right (G.p_after he) (G.p_nonneg i j)]

theorem edge_back (hi : i ∉ G.T) (hle : G.stamp j < G.stamp i) :
    G.edge i j = 0.092 * (1-G.p i j) := by
  rw [edge,ite_eq_right hi,ite_eq_right (mt G.mem_after.mp hle.not_gt)]

theorem edge_forward (hi : i ∉ G.T) (hle : G.stamp j < G.stamp i) :
    G.edge j i ≤ Toll.V (max 1 (G.r j / 0.7)) := by
  rw [edge]
  split
  · apply Toll.covers_B (le_max_left _ _) (G.r_pos _).le
    linarith only [le_max_right (1:ℝ) (G.r j / 0.7),
      show G.r j / 0.7 = G.r j * (10/7) by ring]
  rw [ite_eq_left (G.mem_after.mpr hle)]
  exact Toll.covers_single (le_max_left _ _)

end Net

end Levels
end Lieb
