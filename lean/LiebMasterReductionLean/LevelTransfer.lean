module

public import LiebMasterReductionLean.LevelBalance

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
def credit (s : Schedule) (x : ι → ℝ) (i j : ι) :=
  G.amount i j * s.J (x i) (G.level i) (G.level j) (G.signal i j)

def debit (i j : ι) := G.amount i j * G.edge i j

variable {s : Schedule} {x : ι → ℝ} (hs : s.Paid) (hx : ∀ i, validShape (x i))
include hs hx

theorem internal (hi : i ∈ G.T) (hj : j ∈ G.T) (he : G.N i j ≠ 0) :
    G.debit i j ≤ G.credit s x i j := by
  rw [debit,credit,edge,ite_eq_left hi,ite_eq_left hj,G.mem_T.mp hi,G.mem_T.mp hj]
  exact mul_le_mul_of_nonneg_left
    ((hs.top _ (hx i) _ (G.r_sqrt i)).trans
      (s.J_mono (hx i) _ _ (le_max_of_le_left (Real.sqrt_nonneg _))
        (G.signal_strong (G.mem_T.mp hi) (G.mem_T.mp hj) he))) (G.amount_nn i j)

theorem external (hi : i ∉ G.T) (hle : G.stamp j < G.stamp i) (he : G.N i j ≠ 0) :
    G.debit i j + G.debit j i ≤ G.credit s x i j + G.credit s x j i := by
  obtain ⟨m,hl⟩ := Nat.exists_eq_add_of_le (G.levels hle)
  obtain ⟨W,D,E,hw,h₁,h₂,hc,hd,hf⟩ := hs.cross m
  have hi' := mt G.mem_T.mpr hi
  have hw' := h₁ _ (hx i) _ (G.at_least_one i j he)
  have hz' := h₂ _ (hx j) _ (G.factor_one j)
  have hw'' : W + G.edge i j ≤ s.J (x i) (G.level i) (G.level j) (G.signal i j) := by
    refine le_trans ?_ (s.J_mono (hx i) _ _ (by have := G.p_pos he; positivity)
      (G.weak_signal hl he))
    rw [hl,G.edge_back hi hle]
    refine (add_le_add le_rfl (G.recovery he)).trans ?_
    simpa using hw'.trans_eq (s.J_cancel (x i) (0.831*scale m^2*(√(G.p i j))⁻¹) m 0 (G.level j)).symm
  have hz'' : D + E*log (G.factor j) ≤
      s.J (x j) (G.level j) (G.level i) (G.signal j i) := by
    refine le_trans ?_ (s.J_mono (hx j) _ _ (by have := G.factor_pos j; have := scale_pos m; positivity)
      (G.strong_signal hi' hl he))
    rw [hl]
    simpa using hz'.trans_eq (s.J_cancel (x j) (0.826*G.factor j/scale m^6) 0 m (G.level j)).symm
  have hb := (G.edge_forward hi hle).trans (Toll.allowance (G.factor_one j) hc hd hf)
  change G.edge j i ≤ G.factor j*(0.988*W/scale m^3) + D + E*log (G.factor j) at hb
  unfold debit credit
  linarith only [mul_le_mul_of_nonneg_left hw'' (G.amount_nn i j),
    mul_le_mul_of_nonneg_left hz'' (G.amount_nn j i),
    mul_le_mul_of_nonneg_left hb (G.amount_nn j i), G.weighted hi' hl hw.le]

end Net

end Levels
end Lieb
