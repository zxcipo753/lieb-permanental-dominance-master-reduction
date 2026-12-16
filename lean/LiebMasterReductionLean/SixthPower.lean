module

public import LiebMasterReductionLean.Wick
public import LiebMasterReductionLean.BaseGain
public import LiebMasterReductionLean.OrbitGeneration

/-!
# Scaled fourth and sixth powers of Gram entries

Balancing the off-diagonal squared moduli gives a positive scaling.
The scalar gain estimate pays for the product of the scaled row sums.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped Classical ComplexOrder
namespace Lieb.Reduction
open Balance

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem unit_perm_one (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    1 ≤ A.permanent.re := by
  let e := (Fintype.equivFin I).symm
  have h := Complex.re_le_re (diagonal_sandwich (hp.submatrix e)).2
  rw [perm_reindex] at h
  simpa [hu] using h

theorem balanced_four (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧
      (∏ i, ∑ j, ‖A i j‖^4 * (u j / u i))^3 ≤ A.permanent.re ^ 16 := by
  let H := Matrix.of fun i j => if i = j then (0 : ℝ) else ‖A i j‖^2
  have hn (i j) : 0 ≤ H i j := ite_nonneg le_rfl (sq_nonneg _)
  have hs : H.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [H,of_apply,eq_comm (a:=j) (b:=i),← hp.isHermitian.apply i j,norm_star]
  obtain ⟨x,u,hx,hp',hf,he,_⟩ := scales_exist (B := fun _ => 0) (fun _ => le_rfl) hn hs
  have hcov := covariance_of_tilt gaussian_tilt _ A hp hu (fun i => coefficient (x i))
    (fun i => coefficient_nonneg (hx i))
  have hfix (i : I) : covarianceIncrement A (fun i => coefficient (x i)) i = x i := by
    refine Eq.trans ?_ (congrFun hf i)
    rw [covarianceIncrement,update,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => H i j * coefficient (x j)) (Finset.mem_univ i)]
    simp only [H,of_apply,hu,norm_one,one_pow,one_mul,add_zero,ite_true,zero_mul,zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
  simp_rw [hfix,← Panels.cost_eq (hx _)] at hcov
  let R (i : I) := 1 + radius (x i)^2
  have hr (i : I) : 0 < R i := by unfold R; positivity
  have hh : (∏ i, R i)^3 ≤ A.permanent.re^16 := by
    have h₁ := lt_of_lt_of_le zero_lt_one (unit_perm_one hp hu)
    apply (Real.log_le_log_iff (pow_pos (Finset.prod_pos fun i _ => hr i) _) (by positivity)).mp
    rw [Real.log_pow,Real.log_prod (fun i _ => (hr i).ne'),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcov (by norm_num : (0:ℝ) ≤ 16))
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => BaseGain.gain (hx i)
  refine ⟨fun i => u i ^ 2,fun i => pow_pos (hp' i) _,le_trans ?_ hh⟩
  apply pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.sum_nonneg fun j _ => by positivity
  intro i _
  have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun j => H i j * (u j / u i))
    (fun j _ => mul_nonneg (hn _ _) (div_nonneg (hp' _).le (hp' _).le))
  unfold R
  rw [he,zero_add]
  refine le_trans ?_ (add_le_add le_rfl hsum)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (H i j * (u j / u i))^2) (Finset.mem_univ i)]
  simp only [H,of_apply,hu,norm_one,one_pow,one_mul,ite_true,zero_mul,show (0:ℝ)^2 = 0 by norm_num,zero_add,div_self (pow_ne_zero 2 (hp' i).ne')]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm,mul_pow,div_pow,← pow_mul]

theorem balanced_six (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧
      (∏ i, ∑ j, ‖A i j‖^6 * (u j / u i)) ≤ A.permanent.re ^ 6 := by
  obtain ⟨u,hu',h⟩ := balanced_four hp hu
  have h₁ := unit_perm_one hp hu
  have huv (i j : I) : 0 ≤ u j / u i := (div_pos (hu' _) (hu' _)).le
  refine ⟨u,hu',?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (pow_nonneg (zero_le_one.trans h₁) 6)
  rw [← pow_mul]
  refine le_trans ?_ (h.trans (pow_le_pow_right₀ h₁ (by decide)))
  apply pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (huv _ _))
  apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (huv _ _))
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hej := psd_edge hp i j
  rw [hu,hu,Complex.one_re,one_mul] at hej
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg _) (by nlinarith) (by decide)) (huv i j)

end Lieb.Reduction
