module

public import LiebMasterReductionLean.ThreeEigen

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

theorem spectral_ray {G : Square 4} (hG : G.PosSemidef) (hu : ∀ i, G i i = 1) :
    G = 1 ∨ ∃ B : Square 4, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ B.PosSemidef ∧
      (∀ i, B i i = 1) ∧ B.det = 0 ∧
        ∀ i j, i ≠ j → G i j = (t:ℂ) * B i j := by
  let h := hG.isHermitian
  let U := h.eigenvectorUnitary
  let l := h.eigenvalues
  let C := Unitary.conjStarAlgAut ℂ (Square 4) U
  let D := diagonal (fun i => (l i : ℂ))
  have hD : G = C D := h.spectral_theorem
  have ht : ∑ i, l i = 4 := by
    have he := congrArg Complex.re h.trace_eq_sum_eigenvalues
    simp [Complex.re_sum,Matrix.trace,hu] at he
    exact he.symm
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  have hm (i) : l k ≤ l i := hk i (Finset.mem_univ i)
  by_cases he : 1 ≤ l k
  · left
    have hl (i) : l i = 1 := by
      have hp := Finset.single_le_sum (s := Finset.univ) (f := fun j => l j-1)
        (fun j _ => sub_nonneg.mpr (he.trans (hm j))) (Finset.mem_univ i)
      norm_num [Finset.sum_sub_distrib,ht] at hp
      exact le_antisymm (by linarith only [hp]) (he.trans (hm i))
    rw [hD,show D = 1 by simp [D,hl],map_one]
  right
  let t := 1 - l k
  have hp : 0 < t := sub_pos.mpr (lt_of_not_ge he)
  have ht' : t ≤ 1 := sub_le_self _ (hG.eigenvalues_nonneg k)
  let v := fun i => (l i - l k)/t
  let E : Square 4 := diagonal (fun i => (v i:ℂ))
  have hv (i) : 0 ≤ v i := div_nonneg (sub_nonneg.mpr (hm i)) hp.le
  have hE : E.PosSemidef := posSemidef_diagonal_iff.mpr (fun i => by simp [hv i])
  have heq : D = (l k:ℂ) • (1 : Square 4) + (t:ℂ) • E := by
    ext i j
    by_cases hh : i=j
    · subst j
      simp only [D,E,diagonal_apply_eq,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      rw [show t*v i = l i - l k from mul_div_cancel₀ _ hp.ne',add_sub_cancel]
    simp [D,E,hh,one_apply_ne hh]
  have hb : G = (l k:ℂ) • (1 : Square 4) + (t:ℂ) • C E := by
    rw [hD,heq,map_add,map_smul,map_smul,map_one]
  refine ⟨C E,t,hp,ht',?_,?_,?_,?_⟩
  · exact hE.mul_mul_conjTranspose_same U.val
  · intro i
    have hi := hu i
    rw [hb,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,smul_eq_mul,mul_one] at hi
    have he' : (l k:ℂ) + (t:ℂ) = 1 := by rw [← Complex.ofReal_add,show l k+t=1 from add_sub_cancel _ _,Complex.ofReal_one]
    apply mul_left_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast hp.ne')
    rw [mul_one]
    exact add_left_cancel (hi.trans he'.symm)
  · have hz : E.det = 0 := by
      rw [show E = diagonal _ from rfl,det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [v])
    unfold C
    rw [Unitary.conjStarAlgAut_apply,det_mul,det_mul,hz,mul_zero,zero_mul]
  intro i j hij
  rw [hb,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply_ne hij,
    smul_zero,zero_add,smul_eq_mul]

end Quartet
end Lieb
