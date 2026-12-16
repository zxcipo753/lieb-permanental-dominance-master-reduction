module

public import LiebMasterReductionLean.LevelLateCost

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

theorem cut_cost (n : ℕ) :
    log (1+G.N).permanent ≤ (∑ i ∈ G.cut n, G.bill i) + log (Z G.N (G.cut n)ᶜ) := by
  have hs := G.T_sub n
  have he : G.cut n \ G.T ∪ (G.cut n)ᶜ = G.Tᶜ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_compl]
    have := @hs i
    tauto
  have hh := G.later_cost (G.cut n)ᶜ (G.cut n \ G.T)
    (fun _ h => (Finset.mem_sdiff.mp h).2) (fun i hi j hj => G.mem_after.mpr
      (G.later.mpr (.inl ((G.mem_cut.mp (Finset.mem_sdiff.mp hi).1).trans_lt
        (lt_of_not_ge (mt G.mem_cut.mpr (Finset.mem_compl.mp hj)))))))
  rw [he] at hh
  have hf := Finset.sum_sdiff hs (f:=G.bill)
  linarith only [G.top_cost,hh,hf]

/-- Consequence of a least failure: the normalized log gain on
every initial segment falls strictly below the sum of its bills. -/
theorem deficit (R : Finset ι → ℝ)
    (h : ∀ S : Finset ι, S.Nonempty → R S * Z G.N Sᶜ < (1+G.N).permanent)
    (hp : ∀ S, 0 < R S) (n : ℕ) :
    log (R (G.cut n)) < ∑ i ∈ G.cut n, G.bill i := by
  have hh := (Real.log_lt_log (mul_pos (hp _) (Z_pos G.nn _)) (h _ (G.nonempty n))).trans_le
    (G.cut_cost n)
  rw [Real.log_mul (hp _).ne' (Z_pos G.nn _).ne'] at hh
  exact lt_of_add_lt_add_right hh

end Net

end Levels
end Lieb
