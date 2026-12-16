module

public import LiebMasterReductionLean.Balancing
public import LiebMasterReductionLean.QuinticReduction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Balance

variable {I : Type} [Fintype I] {B : I → ℝ} {H : Matrix I I ℝ}

theorem internal_subsolution (hb : ∀ i, 0 ≤ B i) (hh : ∀ i j, 0 ≤ H i j) :
    B ≤ update B H B := by
  intro i
  have ht : 0 ≤ ∑ j, H i j * coefficient (B j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hh i j) (coefficient_nonneg (hb j))
  refine le_add_of_le_of_nonneg ?_ ht
  conv_lhs => rw [← coefficient_identity (hb i)]
  exact mul_le_mul_of_nonneg_right (by linarith only [radius_le (hb i)])
    (coefficient_nonneg (hb i))

theorem scales_exist (hb : ∀ i, 0 ≤ B i) (hh : ∀ i j, 0 ≤ H i j) (hs : H.IsSymm) :
    ∃ x u : I → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 < u i) ∧ update B H x = x ∧
      (∀ i, radius (x i) = B i + ∑ j, H i j * (u j / u i)) ∧
      (∀ i j, 0 < H i j → u i = coefficient (x i)) := by
  obtain ⟨x,hx,hfixed,hmax⟩ := greatest_subsolution _ _ (update_bounded hb hh) (update_mono hb hh)
  have hb' : B ≤ x := hmax _ hb (internal_subsolution hb hh)
  have hedge (i j : I) (he : 0 < H i j) : 0 < x i := by
    obtain ⟨y,hy,hh',hy'⟩ := local_subsolution hb hh hs i j he
    exact hy'.trans_le (hmax y hy hh' i)
  let u := fun i => if x i = 0 then 1 else coefficient (x i)
  have hu (i) : 0 < u i := by
    unfold u
    split
    · norm_num
    next h => exact coefficient_pos (lt_of_le_of_ne (hx i) (Ne.symm h))
  have he (i j : I) (h : 0 < H i j) : u i = coefficient (x i) :=
    ite_eq_right (hedge i j h).ne'
  refine ⟨x,u,hx,hu,hfixed,?_,he⟩
  intro i
  by_cases hi : x i = 0
  · have h0 : B i = 0 := ((hb' i).trans_eq hi).antisymm (hb i)
    have hz (j) : H i j = 0 := (le_of_not_gt fun h => (hedge i j h).ne' hi).antisymm (hh i j)
    simp [hi, radius, h0, hz]
  have hui : u i = coefficient (x i) := ite_eq_right hi
  have ht (j) : H i j * u j = H i j * coefficient (x j) := by
    rcases (hh i j).eq_or_lt with hz|hz
    · rw [← hz, zero_mul, zero_mul]
    rw [he j i ((hs.apply i j).symm ▸ hz)]
  simp_rw [← mul_div_assoc, ht]
  rw [← Finset.sum_div, ← sub_eq_iff_eq_add', eq_div_iff (hu i).ne',hui]
  have heq := congrFun hfixed i
  unfold update at heq
  linarith only [heq,coefficient_identity (hx i)]

end Balance

namespace Five

variable {b : ℕ}

def loadMatrix (A : Pack 5 b) := Matrix.of fun i j =>
  if i = j then (0 : ℝ) else edgeLoad (block A i j)

theorem load_symm {A : Pack 5 b} (hA : A.PosSemidef) : (loadMatrix A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases he : i = j
  · subst j
    rfl
  rw [loadMatrix, of_apply, of_apply, ite_eq_right (Ne.symm he), ite_eq_right he,
    edgeLoad, edgeLoad, pd_symm hA i j]
  simp only [rowConstant, block_adjoint hA i j, det_conjTranspose, perm_adjoint, norm_star]

theorem load_nonneg (A : Pack 5 b) (i j : Fin b) : 0 ≤ loadMatrix A i j := by
  unfold loadMatrix
  rw [of_apply]
  split
  · exact le_rfl
  · exact edgeLoad_nonneg _

theorem load_sum (A : Pack 5 b) (u : Fin b → ℝ) (i : Fin b) :
    ∑ j, loadMatrix A i j * (u j / u i) = externalLoad A u i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    show loadMatrix A i i = 0 from ite_eq_left rfl,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [loadMatrix,of_apply,ite_eq_right (Finset.mem_erase.mp hj).1.symm]

def internalLoad (A : Pack 5 b) (i : Fin b) :=
  max 0 (73/100 * packetP A i ^ (2/5 : ℝ) - 1)

/-- No balancing or similarity variables need to be chosen in this
sufficient covariance inequality. -/
def VarianceBound : Prop :=
  ∀ b : ℕ, 5 ≤ b → ∀ A : Pack 5 b, A.PosSemidef → (∀ r, A r r = 1) →
    ∀ x : Fin b → ℝ, (∀ i, 0 ≤ x i) →
    Balance.update (internalLoad A) (loadMatrix A) x = x →
    (∑ i, Real.log (1 + Balance.radius (x i)^2 / 2)) ≤ 4/5 * Real.log A.permanent.re

theorem has_scales_of_variance (h : VarianceBound) (hb : 5 ≤ b)
    {A : Pack 5 b} (hA : A.PosSemidef) (hu : ∀ r, A r r = 1) : HasScales A := by
  have hn (i) : 0 ≤ internalLoad A i := le_max_left _ _
  obtain ⟨x,u,hx,hp,hf,he,_⟩ := Balance.scales_exist hn (load_nonneg A) (load_symm hA)
  refine ⟨internalLoad A,u,hp,fun i => ⟨hn i,?_⟩,?_⟩
  · rw [add_comm,← sub_le_iff_le_add]
    exact le_max_right _ _
  · have hh := h b hb A hA hu x hx hf
    simp_rw [he,load_sum] at hh
    exact hh

theorem quintic_of_variance (h : VarianceBound) : QuinticFifthNorm :=
  quintic_of_large_scales (fun _ hb _ hA hu => has_scales_of_variance h hb hA hu)

end Five
end Lieb
