module

public import LiebMasterReductionLean.Component

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I J : Type} [Fintype I] [Fintype J]

theorem joint_factor {G : Matrix (I ⊕ J) (I ⊕ J) ℂ} (hG : G.PosSemidef) :
    ∃ U : Matrix (I ⊕ J) (I ⊕ J) ℂ, Uᴴ * U = G ∧
      ∀ (i : I) (j : J), U (.inr j) (.inl i) = 0 := by
  let e := (Equiv.sumCongr (Fintype.equivFin I) (Fintype.equivFin J)).trans finSumFinEquiv
  obtain ⟨V,ht,hv⟩ := triangular_factor (hG.submatrix e.symm)
  refine ⟨V.submatrix e e, ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hv]
    ext i j
    simp
  · intro i j
    apply ht
    change e (.inl i) < e (.inr j)
    simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    apply Fin.lt_def.mpr
    exact lt_of_lt_of_le (Fin.castAdd_lt _ _) (Nat.le_add_right _ _)

theorem trace_rank (c : (I ⊕ J) × (I ⊕ J) → ℂ) (h : ∀ j : J, c (.inr j, .inr j) = 0) :
    ‖∑ k : I ⊕ J, c (k,k)‖^2 ≤ (Fintype.card I : ℝ) * ∑ p, ‖c p‖^2 := by
  rw [Fintype.sum_sum_type]
  simp only [h, Finset.sum_const_zero, add_zero]
  let a (i : I) := ‖c (.inl i, .inl i)‖
  have he := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => 1) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at he
  have hc := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sum_le _ (fun i => c (.inl i, .inl i))).trans he) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Finset.sum_le_sum_of_injOn (fun i : I => ((.inl i,.inl i) : (I ⊕ J) × (I ⊕ J)))
    (fun _ _ _ _ h' => Sum.inl.inj (congrArg Prod.fst h')) (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

def jointMap (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    Matrix ((I ⊕ J) × (I ⊕ J)) (I × J) ℂ :=
  Matrix.of fun p z => star (U p.1 (.inl z.1)) * U p.2 (.inr z.2)

def jointKernel (G : Matrix (I ⊕ J) (I ⊕ J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun p q => G (.inl q.1) (.inl p.1) * G (.inr p.2) (.inr q.2)

theorem joint_mul (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    (jointMap U)ᴴ * jointMap U = jointKernel (Uᴴ * U) := by
  ext p q
  simp only [jointKernel, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, jointMap,
    star_mul, star_star, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem joint_trace (U : Matrix (I ⊕ J) (I ⊕ J) ℂ) (v : I × J → ℂ) :
    (∑ k : I ⊕ J, (jointMap U *ᵥ v) (k,k)) =
      ∑ p : I × J, (Uᴴ * U) (.inl p.1) (.inr p.2) * v p := by
  simp only [mulVec, dotProduct, jointMap, of_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

theorem joint_bound {G : Matrix (I ⊕ J) (I ⊕ J) ℂ} (hG : G.PosSemidef) (v : I × J → ℂ) :
    ((‖∑ p : I × J, G (.inl p.1) (.inr p.2) * v p‖ ^ 2 : ℝ) : ℂ) ≤
      (Fintype.card I : ℂ) * (star v ⬝ᵥ jointKernel G *ᵥ v) := by
  obtain ⟨U,rfl,hu⟩ := joint_factor hG
  have ht := trace_rank (jointMap U *ᵥ v) (by
    intro j
    simp [mulVec, dotProduct, jointMap, hu])
  rw [joint_trace] at ht
  refine (cast_mono ht).trans (le_of_eq ?_)
  rw [← joint_mul, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_sum, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [norm_sq_complex, Pi.star_apply, mul_comm]

end Lieb
