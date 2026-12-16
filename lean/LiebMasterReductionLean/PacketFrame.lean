module
public import LiebMasterReductionLean.CubicGain

public import LiebMasterReductionLean.Wick

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Balance
open Panels

variable {a b : ℕ} {A : Pack a b} {x B : Fin b → ℝ} {H : Matrix (Fin b) (Fin b) ℝ}

def variance (A : Pack a b) (x : Fin b → ℝ) (i : Fin b) (k : Fin a) :=
  ∑ j, rowEnergy (block A i j) k * coefficient (x j)

theorem variance_increment (A : Pack a b) (x : Fin b → ℝ) (i : Fin b) (k : Fin a) :
    covarianceIncrement A (fun r => coefficient (x r.1)) (i,k) = variance A x i k := by
  rw [covarianceIncrement,Fintype.sum_prod_type,variance]
  simp only [rowEnergy, Finset.sum_mul]
  rfl

theorem variance_lower (hu : ∀ r, A r r = 1) (hx : ∀ i, 0 ≤ x i) (i : Fin b) (k : Fin a) :
    coefficient (x i) ≤ variance A x i k := by
  refine (le_mul_of_one_le_left (coefficient_nonneg (hx i))
    (Five.unit_energy hu i k)).trans ?_
  exact Finset.single_le_sum (f := fun j => rowEnergy (block A i j) k * coefficient (x j))
    (fun j _ => mul_nonneg (energy_nonneg _ _) (coefficient_nonneg (hx j))) (Finset.mem_univ i)

def frame (B : Fin b → ℝ) (H : Matrix (Fin b) (Fin b) ℝ) (i j : Fin b) :=
  (if i = j then 1+B i else 0) + H i j

theorem frame_product [NeZero a] (hx : ∀ i, 0 ≤ x i)
    (hb : ∀ i, 0 ≤ B i) (hh : ∀ i j, 0 ≤ H i j)
    (he : update B H x = x)
    (hf : ∀ i j, frame B H i j ^ a ≤ ∏ k, rowEnergy (block A i j) k) (i : Fin b) :
    (1+x i)^a ≤ ∏ k, (1 + variance A x i k) := by
  have e : ∑ j, frame B H i j * coefficient (x j) = x i := by
    simp only [frame,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Fintype.sum_ite_eq]
    rw [← add_mul]
    exact congrFun he i
  conv_lhs => rw [← e]
  apply sum_geometric (Fin b)
    (fun j k => rowEnergy (block A i j) k * coefficient (x j))
    (fun j => frame B H i j * coefficient (x j))
  · exact fun j _ => mul_nonneg (energy_nonneg _ _) (coefficient_nonneg (hx j))
  · intro j
    refine mul_nonneg (add_nonneg ?_ (hh i j)) (coefficient_nonneg (hx j))
    exact ite_nonneg (add_nonneg zero_le_one (hb i)) le_rfl
  · intro j
    rw [mul_pow, Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hf i j) (pow_nonneg (coefficient_nonneg (hx j)) _)

/-- Balanced covariance lower bound, allowing an arbitrary nonnegative
internal excess and any symmetric array of certified external loads. -/
theorem frame_gain [NeZero a] (hA : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hb : ∀ i, 0 ≤ B i) (hh : ∀ i j, 0 ≤ H i j) (hs : H.IsSymm)
    (hf : ∀ i j, frame B H i j ^ a ≤ ∏ k, rowEnergy (block A i j) k) :
    ∃ u : Fin b → ℝ, (∀ i, 0 < u i) ∧
    (∑ i, a * Real.log (1+(B i + ∑ j, H i j * (u j/u i))^2)) ≤
      6 * Real.log A.permanent.re := by
  obtain ⟨x,u,hx,hp,he,hr,_⟩ := scales_exist hb hh hs
  have hc := covariance_of_tilt gaussian_tilt _ A hA hu (fun r => coefficient (x r.1))
    (fun r => coefficient_nonneg (hx r.1))
  rw [Fintype.sum_prod_type] at hc
  simp only [variance_increment] at hc
  refine ⟨u,hp,le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 6))⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← hr]
  have hv := packet_average (hx i) (variance_lower hu hx i) (frame_product hx hb hh he hf i)
  linarith only [hv, mul_le_mul_of_nonneg_left (Cubic.gain (hx i)) (Nat.cast_nonneg (α := ℝ) a)]

end Balance
end Lieb
