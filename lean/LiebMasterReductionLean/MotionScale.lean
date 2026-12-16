module

public import LiebMasterReductionLean.HeavyArrow

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Motion
open Transfer
variable {b a d : ℕ}

variable {X : Lists d a b}

local notation "P" => packetP (Xᴴ * X)

def W (X : Lists d a b) := Matrix.of fun i j =>
  reciprocal X i j / Real.sqrt (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j)

theorem nonneg (X : Lists d a b) (i j : Fin b) : 0 ≤ W X i j :=
  div_nonneg (reciprocal_nn _ _ _) (Real.sqrt_nonneg _)

theorem symmetric (X : Lists d a b) : (W X).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [W,of_apply,of_apply,reciprocal_symm X j i,mul_comm]

theorem unit (hp : ∀ i, 0 < P i) (i : Fin b) : W X i i = 1 := by
  rw [W,of_apply,reciprocal_diag,← sq, Real.sqrt_sq (hp i).le,div_self (hp i).ne']

theorem upper (hp : ∀ i, 0 < P i) (i j : Fin b) : W X i j ≤ 1 :=
  (div_le_one (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j)))).mpr (reciprocal_upper X i j)

theorem scaled (hp : ∀ i, 0 < P i) (i j : Fin b) :
    reciprocal X i j = Real.sqrt (P i) * W X i j * Real.sqrt (P j) := by
  have hx := Real.sqrt_pos.mpr (hp i)
  have hy := Real.sqrt_pos.mpr (hp j)
  rw [W,of_apply,Real.sqrt_mul (hp i).le]
  field_simp

theorem scaled_perm (hp : ∀ i, 0 < P i) :
    (Matrix.of (reciprocal X)).permanent = (∏ i, P i) * (W X).permanent := by
  let f i := Real.sqrt (P i)
  rw [Lieb.scaled_perm f f (A:=Matrix.of (reciprocal X)) (B:=W X) (scaled hp),← sq,← Finset.prod_pow]
  have he (i) : f i ^ 2 = P i := Real.sq_sqrt (hp i).le
  simp_rw [he]

theorem scaled_term (hp : ∀ i, 0 < P i) (g : Perm (Fin b)) :
    contribution X g = (∏ i, P i) * (∏ i, W X i (g i)) := by
  unfold contribution
  simp_rw [scaled hp,Finset.prod_mul_distrib]
  rw [Equiv.prod_comp g (fun i => Real.sqrt (P i)),mul_right_comm,← sq,← Finset.prod_pow]
  simp_rw [Real.sq_sqrt (hp _).le]

theorem vanishing (hn : ¬ ∀ i, 0 < P i) :
    (Matrix.of (reciprocal X)).permanent ≤ (Xᴴ * X).permanent.re := by
  have h := posSemidef_conjTranspose_mul_self X
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have he (j) : reciprocal X i j = 0 := by
    have ht := reciprocal_upper X i j
    rw [hi.antisymm (packetP_nonneg h i),zero_mul,Real.sqrt_zero] at ht
    exact ht.antisymm (reciprocal_nn _ _ _)
  rw [perm_rows,Finset.sum_eq_zero (fun g _ => Finset.prod_eq_zero (Finset.mem_univ i) (he (g i)))]
  exact (Complex.nonneg_iff.mp (permanent_nonneg h)).1

end Motion
end Lieb
