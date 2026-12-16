module

public import LiebMasterReductionLean.ShortTriangle

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open scoped Matrix.Norms.L2Operator
variable {d b : ℕ}

theorem column_energy (N : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) :
    ∑ j, (N j i)^2 ≤ ‖N‖^2 := by
  have he := norm_apply_le_l2_opNorm (Nᴴ * N) i i
  rw [l2_opNorm_conjTranspose_mul_self, Matrix.mul_apply,← sq] at he
  simp only [conjTranspose_apply,star_trivial,← sq,Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

theorem operator_three {X : Lists d 4 3} (hu : ∀ r, (Xᴴ * X) r r = 1)
    {L : Matrix (Fin 3) (Fin 3) ℝ} (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ * X) i)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (he : ‖normalizedEdges (Xᴴ * X) L‖ ≤ 7/10) :
    (L.permanent : ℂ) ≤ (Xᴴ * X).permanent := by
  apply Triple.small_three hs hn hd hw
  let p := packetP (Xᴴ * X)
  have hp (i) : 0 < p i := lt_of_lt_of_le
    (show 0 < packetQ (Xᴴ * X) i by simp [packetQ,block,hu])
    (packet_sandwich (posSemidef_conjTranspose_mul_self X) i).2
  let N := normalizedEdges (Xᴴ * X) L
  have h := (column_energy N 2).trans (pow_le_pow_left₀ (norm_nonneg N) he 2)
  rw [Fin.sum_univ_three] at h
  have hc : N 0 2 ≤ 1/2 ∨ N 1 2 ≤ 1/2 := by
    by_contra! ht
    nlinarith only [h,ht.1,ht.2,sq_nonneg (N 2 2)]
  have ht (i : Fin 3) (hi : i ≠ 2) (hx : N i 2 ≤ 1/2) :
      L i 2 ≤ Real.sqrt (p i*p 2)/2 := by
    have hj := Real.sqrt_pos.mpr (mul_pos (hp i) (hp 2))
    change (if i = 2 then (0:ℝ) else L i 2 / Real.sqrt (p i*p 2)) ≤ 1/2 at hx
    rw [ite_eq_right hi,div_le_iff₀ hj] at hx
    linarith only [hx]
  exact Or.inr (hc.imp (ht 0 (by decide)) (ht 1 (by decide)))

end Lieb
