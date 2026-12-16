module

public import LiebMasterReductionLean.LevelClock

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
namespace Net
variable {ι : Type} [Fintype ι] (G : Net ι) {i j k : ι}
def gross (s : Schedule) (x : ι → ℝ) (i : ι) (h : ℕ) :=
  ∑ j, G.p i j * s.F (x i) h (G.signal i j * atTime s.k (G.level j) (G.level i + h))

def field (s : Schedule) (i : ι) (n : ℕ) :=
  ∑ j ∈ G.cut n, √(G.N i j) * s.k (n-G.level j)

def lower (s : Schedule) (x : ι → ℝ) (n : ℕ) :=
  ∑ i ∈ G.cut n, s.F (x i) (n-G.level i) (G.field s i n)

variable (s : Schedule) {x : ι → ℝ} (hx : ∀ i, validShape (x i))
include hx

theorem row_sum (i : ι) :
    HasSum (fun n => mass n*G.gross s x i n)
      (∑ j, G.p i j*s.J (x i) (G.level i) (G.level j) (G.signal i j)) := by
  have hh := hasSum_sum (s:=Finset.univ) fun j _ =>
    ((s.finite (x i) (hx i) (G.signal i j) (G.signal_nn i j) (G.level i)
      (G.level j)).hasSum.mul_left (G.p i j))
  refine hh.congr_fun fun n => ?_
  rw [gross,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem credit_sum : HasSum (fun n => mass n*∑ i ∈ G.cut n, G.gross s x i (n-G.level i))
    (∑ i, ∑ j, G.credit s x i j) := by
  have hh := G.cut_sum (f:=G.gross s x) (G.row_sum s hx)
  simp only [credit,amount,Finset.mul_sum,mul_assoc] at hh ⊢
  exact hh

theorem row_gain {n : ℕ} (hi : i ∈ G.cut n) :
    G.gross s x i (n-G.level i) ≤ s.F (x i) (n-G.level i) (G.field s i n) := by
  have hh := (s.concave (x i) (hx i) (n-G.level i)).le_map_sum
    (p:=fun j => G.signal i j*atTime s.k (G.level j) n)
    (fun j _ => G.p_nonneg i j) (G.p_sum i)
    (fun j _ => mul_nonneg (G.signal_nn _ _) (s.time_nn _ _))
  simp only [smul_eq_mul] at hh
  rw [gross,Nat.add_sub_of_le (G.mem_cut.mp hi)]
  refine hh.trans_eq (congrArg _ ?_)
  simp only [field,cut,Finset.sum_filter,← mul_assoc,signal_eq,atTime,mul_ite,mul_zero]

theorem average [LinearOrder ι] (hs : s.Paid) :
    ∃ n : ℕ, (∑ i ∈ G.cut n, G.bill i) ≤ G.lower s x n := by
  by_contra! he
  have hl (n : ℕ) : mass n * ∑ i ∈ G.cut n, G.gross s x i (n-G.level i) <
      mass n * ∑ i ∈ G.cut n, G.bill i :=
    mul_lt_mul_of_pos_left ((Finset.sum_le_sum fun _ hi =>
      G.row_gain s hx hi).trans_lt (he n)) (mass_pos n)
  exact (G.total hs hx).not_gt (hasSum_lt (fun n => (hl n).le) (hl 0)
    (G.credit_sum s hx) G.bill_sum)

end Net

end Levels
end Lieb
