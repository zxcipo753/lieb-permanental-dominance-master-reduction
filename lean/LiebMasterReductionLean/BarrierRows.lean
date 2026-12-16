module

public import LiebMasterReductionLean.MinorBound
public import LiebMasterReductionLean.LevelsTop

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
variable {I : Type} [Fintype I] [DecidableEq I] {V N : Matrix I I ℝ}

theorem cofactor_step (hn : ∀ r k, 0 ≤ V r k) {i j : I} (h : i ≠ j)
    (hd : V j j = 1) (ht : ∀ k, j ≠ k → V j k = N j k) (he : ∀ k, 0 ≤ N j k) :
    cofactor V i j ≤ ∑ k, N j k * cofactor V i k := by
  rw [← split_mass,cofactor]
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun g : Perm I =>
    N j (g i) * mass V i g)]
  refine Finset.sum_le_sum fun g _ => ?_
  change _ ≤ N j ((g * Equiv.swap i j) i) * mass V i (g * Equiv.swap i j)
  split
  next hg =>
    have hne : j ≠ g j := fun e => h (g.injective (hg.trans e))
    rw [Perm.mul_apply,Equiv.swap_apply_left,← ht _ hne]
    have hj := Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ j⟩
    rw [mass,mass,← Finset.mul_prod_erase _ _ hj,← Finset.mul_prod_erase _
       (fun r => V r ((g * Equiv.swap i j) r)) hj,Perm.mul_apply,Equiv.swap_apply_right,
       hg,hd,one_mul]
    refine le_of_eq (congrArg (_ * ·) (Finset.prod_congr rfl ?_))
    intro r hr
    rw [Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
      (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1]
  exact mul_nonneg (he _) (Finset.prod_nonneg fun _ _ => hn _ _)

theorem same_cofactor {W : Matrix I I ℝ} {i : I} (h : ∀ r, r ≠ i → ∀ j, V r j = W r j) (j : I) :
    cofactor V i j = cofactor W i j := by
  unfold cofactor
  refine Finset.sum_congr rfl fun g _ => ?_
  split
  · exact Finset.prod_congr rfl fun r hr => h _ (Finset.mem_erase.mp hr).1 _
  rfl

/-- The boundary has weight one. Beyond it the weighted row sum is
at most a fixed fraction of the local weight. -/
structure Data (N : Matrix I I ℝ) (H : Finset I) (w : I → ℝ) (μ : ℝ) : Prop where
  sym : N.IsSymm
  nn : ∀ i j, 0 ≤ N i j
  diag : ∀ i, N i i = 0
  pos : 0 ≤ μ
  lt : μ < 1
  wn : ∀ i, 0 ≤ w i
  boundary : ∀ i ∈ H, w i = 1
  sub : ∀ i ∉ H, (N *ᵥ w) i ≤ μ*w i

end Barrier
end Lieb
