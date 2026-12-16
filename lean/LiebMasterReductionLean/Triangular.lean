module

public import LiebMasterReductionLean.Reciprocal
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

open InnerProductSpace

variable {n : ℕ}

open scoped MatrixOrder in
theorem gram_factor {I : Type} [Fintype I] [DecidableEq I] {G : Matrix I I ℂ}
    (hG : G.PosSemidef) : ∃ Z : Matrix I I ℂ, Zᴴ * Z = G := by
  refine ⟨CFC.sqrt G, ?_⟩
  rw [(CFC.sqrt_nonneg G).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self G hG.nonneg]

theorem triangular_factor {G : Square n} (hG : G.PosSemidef) :
    ∃ U : Square n, U.IsUpperTriangular ∧ Uᴴ * U = G := by
  obtain ⟨Z, rfl⟩ := gram_factor hG
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (fun i => Z i j)
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  let B := gramSchmidtOrthonormalBasis h v
  let U : Square n := Matrix.of fun i j => B.repr (v j) i
  refine ⟨U, fun _ _ hlt => gramSchmidtOrthonormalBasis_inv_triangular' h v hlt, ?_⟩
  ext i j
  have e := B.repr.inner_map_map (v i) (v j)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm _ (star (v i).ofLp)] at e
  exact e

/-- Permanent minors obtained by omitting one row and one column. -/
def omitted (G : Square (n+1)) : Square (n+1) := Matrix.of fun i j =>
  (G.submatrix i.succAbove j.succAbove).permanent

theorem perm_triangular {U : Square n} (h : U.IsUpperTriangular) :
    U.permanent = ∏ i, U i i := by
  rw [perm_rows, Finset.sum_eq_single (1 : Perm (Fin n))]
  · rfl
  · intro g _ hg
    by_contra he
    have hle (i : Fin n) : i.val ≤ (g i).val :=
      le_of_not_gt fun e => Finset.prod_ne_zero_iff.mp he i (Finset.mem_univ i) (h e)
    have hsome : ∃ i : Fin n, i.val < (g i).val := by
      by_contra! h'
      exact hg (Equiv.ext fun i => Fin.ext ((hle i).antisymm (h' i)).symm)
    have hc := Finset.sum_lt_sum (fun i _ => hle i)
      (hsome.imp fun i hi => ⟨Finset.mem_univ i,hi⟩)
    exact hc.ne (Equiv.sum_comp g Fin.val).symm
  · simp

theorem omitted_triangular {U : Square (n+1)} (h : U.IsUpperTriangular) :
    (omitted U).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  change (U.submatrix i.succAbove j.succAbove).permanent = 0
  rw [perm_rows]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_contra he
  have hle (k : Fin n) : (i.succAbove k).val ≤ (j.succAbove (g k)).val :=
    le_of_not_gt fun e => Finset.prod_ne_zero_iff.mp he k (Finset.mem_univ k) (h e)
  have hl := Finset.sum_le_sum (s := Finset.univ) fun k _ => hle k
  rw [Equiv.sum_comp g (fun k => (j.succAbove k).val)] at hl
  have eq := (Fin.sum_univ_succAbove Fin.val i).symm.trans (Fin.sum_univ_succAbove Fin.val j)
  exact (add_lt_add_of_lt_of_le (show i.val < j.val from hij) hl).ne eq

theorem omitted_det {U : Square (n+1)} (h : U.IsUpperTriangular) (h0 : U.det ≠ 0) :
    (omitted U).det = U.det ^ n := by
  have e (i : Fin (n+1)) : U i i * omitted U i i = U.det := by
    have hu : (U.submatrix i.succAbove i.succAbove).IsUpperTriangular :=
      fun _ _ lt => h (Fin.strictMono_succAbove i lt)
    rw [det_of_isUpperTriangular h, Fin.prod_univ_succAbove (fun k => U k k) i]
    exact congrArg (U i i * ·) (perm_triangular hu)
  apply mul_left_cancel₀ h0
  conv_lhs => lhs; rw [det_of_isUpperTriangular h]
  rw [det_of_isLowerTriangular _ (omitted_triangular h), ← Finset.prod_mul_distrib]
  simp_rw [e]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']

end Lieb
