module

public import LiebMasterReductionLean.RowCost
public import LiebMasterReductionLean.CutLoad

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Route
open Nested Real

variable {b : ℕ} {A : Pack 4 b} {L T : Matrix (Fin b) (Fin b) ℝ}

def edges (L : Matrix (Fin b) (Fin b) ℝ) :=
  Matrix.of fun i j => if i = j then 0 else L i j / √(L i i * L j j)

def signal (T : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) := ∑ j, √(T i j)
def radius (T : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) := ∑ j, T i j

theorem edges_diag (L : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) :
    edges L i i = 0 := ite_eq_left rfl

theorem edges_symm (hs : L.IsSymm) : (edges L).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases h : i = j
  · subst j; rfl
  rw [edges,of_apply,of_apply,ite_eq_right (Ne.symm h),ite_eq_right h,hs.apply i j,mul_comm]

theorem edges_nn (hn : ∀ i j, 0 ≤ L i j) (i j : Fin b) : 0 ≤ edges L i j :=
  ite_nonneg le_rfl (div_nonneg (hn _ _) (sqrt_nonneg _))

theorem edges_le (h : Shape A L) (he : ∀ i j, i ≠ j → L i j ≤ √(L i i * L j j))
    (i j : Fin b) : edges L i j ≤ 1 := by
  rw [edges,of_apply]
  split
  · exact zero_le_one
  next hij => exact (div_le_one (sqrt_pos.mpr (mul_pos (zero_lt_one.trans_le (h.lower i))
    (zero_lt_one.trans_le (h.lower j))))).mpr (he i j hij)

theorem scale_squared (h : Shape A L) (i : Fin b) : scale L i ^ 2 * √(L i i) = 1 := by
  have hp := zero_lt_one.trans_le (h.lower i)
  apply (sq_eq_sq₀ (by positivity : 0 ≤ scale L i^2*√(L i i)) zero_le_one).mp
  rw [mul_pow,sq_sqrt hp.le, ← pow_mul, one_pow]
  exact scale_pow h i

theorem load_eq (h : Shape A L) (hn : ∀ i j, 0 ≤ L i j) (i j : Fin b) :
    load L i j = (if i = j then threshold (scale L i) else 0) + √(edges L i j) := by
  by_cases hij : i = j
  · subst j; simp [load,edges_diag]
  rw [ite_eq_right hij,zero_add]
  apply (sq_eq_sq₀ (load_nonneg h i j) (sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (edges_nn hn i j),load,ite_eq_right hij,mul_pow,mul_pow,Real.sq_sqrt (hn i j),
    edges,of_apply,ite_eq_right hij,Real.sqrt_mul (hn i i)]
  have hp (k) := Real.sqrt_pos.mpr (zero_lt_one.trans_le (h.lower k))
  rw [eq_div_iff (mul_pos (hp i) (hp j)).ne']
  linear_combination L i j * (congrArg₂ (· * ·) (scale_squared h i) (scale_squared h j))

theorem scaled_perm (h : Shape A L) :
    L.permanent = (∏ i, L i i) * (1 + edges L).permanent := by
  let f i := √(L i i)
  have hp (i) := zero_lt_one.trans_le (h.lower i)
  have hf (i) : 0 < f i := sqrt_pos.mpr (hp i)
  have he (i j) : L i j = f i * (1+edges L) i j * f j := by
    rw [Matrix.add_apply]
    by_cases hij : i = j
    · subst j
      rw [one_apply_eq,edges_diag, add_zero,mul_one,← sq]
      exact (Real.sq_sqrt (hp i).le).symm
    rw [one_apply_ne hij,zero_add,edges,of_apply,ite_eq_right hij,Real.sqrt_mul (hp i).le]
    change _ = f i * (_/(f i*f j)) * f j
    have := hf i
    have := hf j
    field_simp
  rw [Lieb.scaled_perm f f he,← sq,← Finset.prod_pow]
  have hx (i) : f i ^ 2 = L i i := Real.sq_sqrt (hp i).le
  simp_rw [hx]

theorem radius_bounds (hn : ∀ i j, 0 ≤ T i j) (he : ∀ i j, T i j ≤ 1) (i : Fin b) :
    0 ≤ radius T i ∧ radius T i ≤ signal T i ∧ radius T i ≤ signal T i ^ 2 := by
  refine ⟨Finset.sum_nonneg fun j _ => hn i j,Finset.sum_le_sum fun j _ => ?_,?_⟩
  · exact Real.le_sqrt_of_sq_le (pow_le_of_le_one (hn i j) (he i j) (by decide : (2:ℕ) ≠ 0))
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f:=fun j => √(T i j)) (fun j _ => sqrt_nonneg _)
  simp_rw [Real.sq_sqrt (hn i _)] at hs
  exact hs

end Route
end Lieb
