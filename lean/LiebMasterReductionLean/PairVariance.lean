module

public import LiebMasterReductionLean.PairScaling

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Nested Route
variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

def tilt (L : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) := 1.2 * scale L i

theorem tilt_pos (h : Data A L) (i : Fin b) : 0 < tilt L i :=
  mul_pos (by norm_num) (scale_pos h i)

theorem variance_min (hu : ∀ r, A r r = 1) (h : Data A L) (i : Fin b) (k : Fin 4) :
    tilt L i ≤ var A (tilt L) i k := by
  rw [var_eq]
  refine (le_mul_of_one_le_left (tilt_pos h i).le (Five.unit_energy hu i k)).trans ?_
  exact Finset.single_le_sum (f := fun j => rowEnergy (block A i j) k * tilt L j)
    (fun j _ => mul_nonneg (energy_nonneg _ _) (tilt_pos h j).le) (Finset.mem_univ i)

theorem variance_product (h : Data A L) (i : Fin b) :
    (scale L i + 1.2*(1+signal (edges L) i))^4 ≤ ∏ k, scale L i*(1+var A (tilt L) i k) := by
  let f (j : Fin b) (k : Fin 4) := rowEnergy (block A i j) k * tilt L j
  let z (j : Fin b) := √(L i j) * tilt L j
  have hz (j) : z j ^ 4 ≤ ∏ k, f j k := by
    unfold z f
    rw [mul_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    conv_lhs => rw [show (4:ℕ) = 2*2 by decide, pow_mul,Real.sq_sqrt (h.nn i j)]
    exact mul_le_mul_of_nonneg_right (h.row i j) (pow_nonneg (tilt_pos h j).le 4)
  have hg := Balance.sum_geometric (Fin b) f z (fun j _ =>
    mul_nonneg (energy_nonneg _ _) (tilt_pos h j).le)
    (fun j => mul_nonneg (sqrt_nonneg _) (tilt_pos h j).le) hz
  have he (j) : scale L i * z j = 1.2 * ((if i = j then 1 else 0) + √(edges L i j)) := by
    rw [← scale_edge h]
    unfold z tilt
    ring
  have hm : scale L i * (1+∑ j, z j) = scale L i + 1.2*(1+signal (edges L) i) := by
    rw [mul_add,mul_one,Finset.mul_sum]
    simp only [he,← Finset.mul_sum,Finset.sum_add_distrib,Fintype.sum_ite_eq,signal]
  simp_rw [var_eq]
  rw [← hm,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left hg (pow_nonneg (scale_pos h i).le _)

theorem log_gain (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Data A L) :
    ∑ i, (log (L i i) + gain (scale L i) (signal (edges L) i)) ≤ log A.permanent.re := by
  have hg := covariance_of_tilt gaussian_tilt _ A hp hu (fun r => tilt L r.1)
    (fun r => (tilt_pos h r.1).le)
  rw [Fintype.sum_prod_type] at hg
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hg
  have hv := packet_gain (scale_lo h i) (scale_hi h i) (variance_min hu h i)
    (show 0 ≤ signal (edges L) i from Finset.sum_nonneg fun _ _ => sqrt_nonneg _)
    (variance_product h i)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  norm_num only [Nat.cast_ofNat] at hv
  rw [scale_log h i] at hv
  change _ ≤ ∑ k, (Panels.phi (var A (tilt L) i k) - 1.2*scale L i * Panels.J (var A (tilt L) i k))
  linarith only [hv]

end Discount
end Lieb
