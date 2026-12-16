module

public import LiebMasterReductionLean.Gibbs

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Minors
open Real
variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}

def mass (M : Matrix I I ℝ) (i : I) (g : Perm I) :=
  ∏ r ∈ Finset.univ.erase i, M r (g r)

def cofactor (M : Matrix I I ℝ) (i j : I) :=
  ∑ g : Perm I, if g i = j then mass M i g else 0

theorem nonneg (hn : ∀ i j, 0 ≤ M i j) (i j : I) : 0 ≤ cofactor M i j :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (Finset.prod_nonneg fun _ _ => hn _ _) le_rfl

theorem split_mass (M : Matrix I I ℝ) (i : I) (f : I → ℝ) :
    ∑ g : Perm I, f (g i) * mass M i g = ∑ j, f j * cofactor M i j := by
  simp only [cofactor,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm (f:=fun j g => if g i = j then f j * mass M i g else 0)]
  simp

theorem expand (M : Matrix I I ℝ) (i : I) :
    M.permanent = ∑ j, M i j * cofactor M i j := by
  rw [perm_rows,← split_mass]
  exact Finset.sum_congr rfl fun g _ =>
    (Finset.mul_prod_erase _ (fun r => M r (g r)) (Finset.mem_univ i)).symm

theorem swap_mass (hd : ∀ i, M i i = 1) {i j : I} (hij : i ≠ j)
    (g : Perm I) (hg : g i = j) :
    mass M i g = M j (g j) * mass M i (g * Equiv.swap i j) := by
  have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
  rw [mass,mass,← Finset.mul_prod_erase _ _ hj,← Finset.mul_prod_erase _ (fun r =>
    M r ((g * Equiv.swap i j) r)) hj,Perm.mul_apply,Equiv.swap_apply_right,hg,hd,one_mul]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
    (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1]

end Minors
end Lieb
