module

public import LiebMasterReductionLean.LevelBill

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
open Barrier

omit [LinearOrder ι] in
theorem boundary : Data G.N G.T G.v 0.7 := by
  refine ⟨G.sym,G.nn,G.diag,by norm_num,by norm_num,fun i => (G.v_pos i).le,?_,?_⟩
  · exact fun _ hi => G.v_one (G.mem_T.mp hi)
  exact fun _ hi => G.hi _ (mt G.mem_T.mpr hi)

omit [LinearOrder ι] in
theorem inside_eq (hi : i ∈ G.T) :
    inside G.N G.T i = G.share i G.T * G.r i := by
  have he := G.share_eq i G.T
  rw [G.v_one (G.mem_T.mp hi),mul_one] at he
  rw [he]
  exact Finset.sum_congr rfl fun j hj => by rw [G.v_one (G.mem_T.mp hj),mul_one]

theorem exit_eq (hi : i ∈ G.T) :
    exitCost G.N G.T G.v 0.7 i = (1-G.share i G.T)*0.7*G.r i := by
  have he := G.share_eq i G.Tᶜ
  rw [G.v_one (G.mem_T.mp hi),mul_one,G.share_compl] at he
  rw [show (1-G.share i G.T)*0.7*G.r i = 0.7*((1-G.share i G.T)*G.r i) by ring,
    he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem top_price (hi : i ∈ G.T) : log (price G.N G.T G.v 0.7 i) ≤ G.bill i := by
  rw [price,G.inside_eq hi,G.exit_eq hi,mul_pow,G.bill_top hi]
  exact Toll.top (G.share_nn i G.T) (G.share_le i G.T) (G.r_sqrt i)

theorem top_cost : log (1+G.N).permanent ≤ (∑ i ∈ G.T, G.bill i) + log (Z G.N G.Tᶜ) := by
  have hp : 0 < (1+G.N).permanent := by rw [← Z_univ]; exact Z_pos G.nn _
  have he := Real.log_le_log hp G.boundary.deletion
  rw [← Z,Real.log_mul (Finset.prod_pos (fun i _ => G.boundary.pp i)).ne'
      (Z_pos G.nn G.Tᶜ).ne',Real.log_prod (fun i _ => (G.boundary.pp i).ne')] at he
  exact he.trans (add_le_add (Finset.sum_le_sum fun i hi => G.top_price hi) le_rfl)

end Net

end Levels
end Lieb
