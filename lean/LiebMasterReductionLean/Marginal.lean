module

public import LiebMasterReductionLean.MarkedSlot

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Marginal
open Tilt
variable {n d : ℕ}
abbrev ArrayM (d n : ℕ) := Matrix (Fin d) (Fin (n+1)) ℂ

/-- The unnormalized one-slot density, with trace equal to packet size
times the packet permanent. -/
def density (X : ArrayM d n) := X * (omitted (Xᴴ * X))ᵀ * Xᴴ

theorem density_psd (X : ArrayM d n) : (density X).PosSemidef :=
  (omitted_psd (posSemidef_conjTranspose_mul_self X)).transpose.mul_mul_conjTranspose_same X

theorem density_rank (X : ArrayM d n) : (density X).rank ≤ n+1 := by
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_left X _).trans
    ((rank_le_card_width X).trans_eq (Fintype.card_fin _)))

theorem marked_trace (X : ArrayM d n) (u : Fin d → ℝ) :
    moment (coeff X) (fun x => ∑ i, u (x i)) = (diagReal u * density X).trace := by
  have h : moment (coeff X) (fun x => ∑ i, u (x i)) =
      ∑ i, moment (coeff X) (fun x => u (x i)) := by
    simp only [moment,Complex.ofReal_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h,density,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [marked_moment,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.sum_mul]

theorem single_slot (X : ArrayM d n) {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (↑(n+1 : ℕ) : ℝ) * (Xᴴ * diagReal u * X).permanent.re ≤
      (diagReal (fun i => u i ^ (n+1)) * density X).trace.re := by
  rw [← marked_trace,← diagonal_moment]
  let f (x : Fin (n+1) → Fin d) : ℝ := ∏ i, u (x i)
  let g (x : Fin (n+1) → Fin d) : ℝ := ∑ i, u (x i)^(n+1)
  have hf (σ : Perm (Fin (n+1))) (x : Fin (n+1) → Fin d) :
      (↑(n+1 : ℕ) : ℝ) * f (move σ x) = (↑(n+1 : ℕ) : ℝ) * f x :=
    congrArg ((↑(n+1 : ℕ) : ℝ) * ·) (Equiv.prod_comp σ.symm (fun i => u (x i)))
  have hg (σ : Perm (Fin (n+1))) (x : Fin (n+1) → Fin d) :
      g (move σ x) = g x := Equiv.sum_comp σ.symm (fun i => u (x i)^(n+1))
  have hm (x : Fin (n+1) → Fin d) : (↑(n+1 : ℕ) : ℝ) * f x ≤ g x := by
    have he := Balance.weighted_amgm (fun i => u (x i)^(n+1)) (fun _ => 1) (z := f x)
      (fun i => pow_nonneg (hu _) _) (fun _ => zero_le_one) (by simp)
      (by unfold f; rw [Finset.prod_pow])
    simpa only [mul_one] using he
  have hh := moment_mono (coeff X) hf hg hm
  rw [moment_scale, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact hh

end Marginal
end Lieb
