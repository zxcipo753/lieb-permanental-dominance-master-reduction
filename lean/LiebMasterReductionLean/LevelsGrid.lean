module

public import LiebMasterReductionLean.LevelsSeed

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
def grid (q x : ℝ) := x = 0 ∨ ∃ n : ℕ, x = q^n

variable {q x : ℝ}
theorem grid.bounds (h : grid q x) (hq : 0 < q) (hu : q < 1) : 0 ≤ x ∧ x ≤ 1 := by
  rcases h with rfl|⟨n,rfl⟩
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨by positivity,pow_le_one₀ hq.le hu.le⟩

theorem grid.up (h : grid q x) (h₁ : x < 1) (hq : 0 < q) : grid q (q⁻¹*x) := by
  rcases h with rfl|⟨_|n,rfl⟩
  · exact Or.inl (mul_zero _)
  · simp at h₁
  exact Or.inr ⟨n,by rw [pow_succ',inv_mul_cancel_left₀ hq.ne']⟩

theorem round_down (hq : 0 < q) (hu : q < 1) (hx : 0 ≤ x) (he : x ≤ 1) :
    ∃ y, grid q y ∧ y ≤ x ∧ q*x ≤ y := by
  rcases hx.eq_or_lt with hz|hz
  · exact ⟨0,Or.inl rfl,hx,by rw [← hz,mul_zero]⟩
  have H : ∃ n : ℕ, q^n ≤ x := (exists_pow_lt_of_lt_one hz hu).imp fun _ h => h.le
  refine ⟨q^Nat.find H,Or.inr ⟨_,rfl⟩,Nat.find_spec H,?_⟩
  cases ht : Nat.find H with
  | zero => rw [pow_zero]; exact (mul_le_of_le_one_left hx hu.le).trans he
  | succ n =>
    have hn : x ≤ q^n := (lt_of_not_ge (Nat.find_min H (show n < Nat.find H by omega))).le
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hn hq.le

variable {ι : Type} [Fintype ι] {N : Matrix ι ι ℝ} {μ : ℝ} {v w : ι → ℝ}

def feasible (N : Matrix ι ι ℝ) (q μ : ℝ) (v : ι → ℝ) :=
  ∀ i, grid q (v i) ∧ μ*q*v i ≤ (N *ᵥ v) i

theorem zero_feasible (N : Matrix ι ι ℝ) (q μ : ℝ) : feasible N q μ 0 := by
  intro i
  exact ⟨Or.inl rfl,by simp⟩

theorem monotone_row (hn : ∀ i j, 0 ≤ N i j) (he : v ≤ w) (i : ι) :
    (N *ᵥ v) i ≤ (N *ᵥ w) i :=
  dotProduct_le_dotProduct_of_nonneg_left he (show 0 ≤ N.row i from hn i)

theorem start [DecidableEq ι] (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j)
    (hp : 0 < μ) (he : μ < ‖N‖) (hq : 0 < q) (hu : q < 1) :
    ∃ v, feasible N q μ v ∧ ∃ i, 0 < v i := by
  obtain ⟨x,⟨i,hi⟩,hx,hh⟩ := seed hs hn hp.le he
  choose y hy using fun j => round_down hq hu (hx j).1 (hx j).2
  refine ⟨y,?_,i,(mul_pos hq hi).trans_le (hy i).2.2⟩
  intro j
  refine ⟨(hy j).1,?_⟩
  have hl : q • x ≤ y := fun k => (hy k).2.2
  have hm := monotone_row hn hl j
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left (hh j) hq.le,
    mul_le_mul_of_nonneg_left (hy j).2.1 (mul_pos hp hq).le]

end Levels
end Lieb
