module

public import LiebMasterReductionLean.DenseCut
public import LiebMasterReductionLean.ShortOperator

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Nested

variable {d : ℕ} {X : Lists d 4 3} {L : Matrix (Fin 3) (Fin 3) ℝ}

theorem load_symm {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ} (hs : M.IsSymm) (i j : Fin b) :
    load M j i = load M i j := by
  by_cases h : i = j
  · subst j; rfl
  rw [load,load,ite_eq_right (Ne.symm h), ite_eq_right h,hs.apply i j,mul_comm (scale M j)]

theorem log_six : Real.log 6 ≤ 1.8 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.8) 7)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem shape_three (hu : ∀ r, (Xᴴ * X) r r = 1)
    (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ * X) i)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (h : Shape (Xᴴ * X) L)
    (he : ∀ i j, i ≠ j → L i j ≤ Real.sqrt (L i i * L j j)) :
    (L.permanent : ℂ) ≤ (Xᴴ * X).permanent := by
  by_cases hm : Triple.small L (packetP (Xᴴ * X))
  · exact Triple.small_three hs hn hd hw hm
  unfold Triple.small at hm
  push Not at hm
  have h₁ := edge_signal h hd (by decide : (0 : Fin 3) ≠ 1) hm.1.le
  have h₂ := edge_signal h hd (by decide : (0 : Fin 3) ≠ 2) hm.2.1.le
  have h₃ := edge_signal h hd (by decide : (1 : Fin 3) ≠ 2) hm.2.2.le
  have hh (i : Fin 3) : 3.41 ≤ scale L i + ∑ j, load L i j := by
    have ht : 2 ≤ scale L i + load L i i := by
      rw [load,ite_eq_left rfl]; exact threshold_sum h i
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num only [Fin.zero_eta,Fin.isValue,Fin.reduceFinMk,
      load_symm hs 0 1,load_symm hs 0 2,load_symm hs 1 2] at ht ⊢ <;>
      linarith only [ht,h₁,h₂,h₃]
  have hp := posSemidef_conjTranspose_mul_self X
  have ht := signal_gain hp hu h hn hh
  have hz := Finset.prod_pos (s:=Finset.univ) fun i _ => zero_lt_one.trans_le (h.lower i)
  refine (cast_mono ((factorial_bound hn he).trans ?_)).trans (real_cast (permanent_nonneg hp)).le
  rw [show (↑(Nat.factorial 3):ℝ) = 6 by norm_num [Nat.factorial]]
  apply (Real.log_le_log_iff (mul_pos (by norm_num) hz) (Balance.unit_positive hp hu)).mp
  rw [Real.log_mul (by norm_num) hz.ne']
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht,log_six]

end Nested
end Lieb
