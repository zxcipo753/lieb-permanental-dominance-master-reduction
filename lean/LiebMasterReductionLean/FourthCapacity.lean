module
public import LiebMasterReductionLean.FourthSum

/-! Fourth-power capacity for correlation matrices of arbitrary order.
The proof specializes the weighted matching argument of Peng and Wu,
Packet inequalities, (A1)–(A2), to exponent four. -/
@[expose] public section
noncomputable section
open Real Matrix Finset Equiv Lieb.Balance Lieb.SquareTerms
open scoped Classical ComplexOrder
namespace Lieb.Reduction
open Fourth

theorem fourth_rows {n : ℕ} {A : Square n} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
      (∏ i, ∑ j, ‖A i j‖^4 * (d j / d i)) ≤ A.permanent.re ^ 4 := by
  obtain ⟨x,hx,hr,he,hg⟩ := Fourth.balance hp hu
  choose d a h using fun i => node (hx i)
  have hd (i) := (h i).pos
  have hh := charge hp hu h hr he
  let R (i : Fin n) := ∑ j, ‖A i j‖^4 * (d j / d i)
  have hR (i) : 0 < R i := by
    refine sum_pos' (fun j _ => mul_nonneg (by positivity)
      (div_nonneg (hd j).le (hd i).le)) ⟨i,mem_univ _,?_⟩
    rw [hu,norm_one,one_pow,one_mul]
    exact div_pos (hd i) (hd i)
  have hlog (i) : log (R i) ≤ 2.88 * gain (x i) - a i * load (x i) +
      ∑ j, links A i j ^ 2 * d i * d j := by
    have hdi := hd i
    have ht := log_le_sub_one_of_pos (mul_pos (hR i) (sq_pos_of_pos hdi))
    have hs : R i * d i ^ 2 = d i ^ 2 + ∑ j, links A i j ^ 2 * d i * d j := by
      unfold R
      rw [sum_mul,← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ (fun j => links A i j^2*d i*d j) (mem_univ i)]
      simp only [links,of_apply,hu,norm_one,one_pow,one_mul,div_self hdi.ne',ite_true,
        zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add]
      refine congrArg (d i ^ 2 + ·) (sum_congr rfl fun j hj => ?_)
      rw [ite_eq_right (mem_erase.mp hj).1.symm]
      field_simp
    rw [log_mul (hR i).ne' (pow_ne_zero _ hdi.ne'),log_pow,hs] at ht
    norm_num only [Nat.cast_ofNat] at ht
    have hpr := (h i).price
    unfold surplus at hpr
    linarith only [ht,hpr]
  refine ⟨d,hd,?_⟩
  have hpos := lt_of_lt_of_le zero_lt_one (unit_perm_one hp hu)
  apply (log_le_log_iff (prod_pos fun i _ => hR i) (pow_pos hpos _)).mp
  change log (∏ i, R i) ≤ _
  rw [log_prod (fun i _ => (hR i).ne'),log_pow]
  norm_num only [Nat.cast_ofNat]
  have hl := sum_le_sum (s:=univ) (fun i _ => hlog i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at hl
  linarith only [hl,hg,hh]

theorem fourth_capacity {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    ∃ d : I → ℝ, (∀ i, 0 < d i) ∧
      (∏ i, ∑ j, ‖A i j‖^4 * (d j / d i)) ≤ A.permanent.re ^ 4 := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨d,hd,ht⟩ := fourth_rows (hp.submatrix e) (fun i => hu _)
  rw [perm_reindex] at ht
  refine ⟨fun i => d (e.symm i),fun _ => hd _,?_⟩
  rw [← Equiv.prod_comp e]
  simp only [Equiv.symm_apply_apply]
  refine le_trans (le_of_eq ?_) ht
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply,submatrix_apply]

end Lieb.Reduction
