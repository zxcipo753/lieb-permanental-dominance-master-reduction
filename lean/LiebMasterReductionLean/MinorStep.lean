module

public import LiebMasterReductionLean.MinorWeights

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Minors
open Real
variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}

omit [Fintype I] in
theorem nonnegative (hn : ∀ i j, 0 ≤ M i j) (i j : I) : 0 ≤ (1+M) i j := by
  rw [Matrix.add_apply,Matrix.one_apply]
  exact add_nonneg (ite_nonneg zero_le_one le_rfl) (hn _ _)

omit [Fintype I] in
theorem unit (hd : ∀ i, M i i = 0) (i : I) : (1+M) i i = 1 := by simp [hd]

theorem step (hn : ∀ i j, 0 ≤ M i j) (hd : ∀ i, M i i = 0) {i j : I} (h : i ≠ j) :
    cofactor (1+M) i j ≤ ∑ k, M j k * cofactor (1+M) i k := by
  rw [← split_mass,cofactor]
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun g : Perm I =>
    M j (g i) * mass (1+M) i g)]
  refine Finset.sum_le_sum fun g _ => ?_
  change _ ≤ M j ((g * Equiv.swap i j) i) * mass (1+M) i (g * Equiv.swap i j)
  split
  next hg =>
    have he : j ≠ g j := fun e => h (g.injective (hg.trans e))
    rw [swap_mass (unit hd) h g hg,Perm.mul_apply,Equiv.swap_apply_left,Matrix.add_apply,
      Matrix.one_apply,ite_eq_right he,zero_add]
  exact mul_nonneg (hn _ _) (Finset.prod_nonneg fun _ _ => nonnegative hn _ _)

theorem expansion (M : Matrix I I ℝ) (i : I) :
    (1+M).permanent = cofactor (1+M) i i + ∑ j, M i j * cofactor (1+M) i j := by
  rw [expand _ i]
  simp [Matrix.add_apply,Matrix.one_apply,add_mul,ite_mul,Finset.sum_add_distrib]

theorem diagonal {b : ℕ} (V : Matrix (Fin (b+1)) (Fin (b+1)) ℝ) (i : Fin (b+1)) :
    cofactor V i i = (V.submatrix i.succAbove i.succAbove).permanent := by
  rw [cofactor,← Finset.sum_filter,perm_rows]
  symm
  refine Finset.sum_bij (fun g _ => Reveal.extendAway i g) ?_ ?_ ?_ ?_
  · exact fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reveal.extend_home i g⟩
  · exact fun _ _ _ _ he => Reveal.extend_inj i he
  · intro g hg
    obtain ⟨t,ht⟩ := Reveal.extend_surj i g (Finset.mem_filter.mp hg).2
    exact ⟨t,Finset.mem_univ _,ht⟩
  · intro g _
    refine Finset.prod_bij (fun r _ => i.succAbove r) (fun r _ =>
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne i r,Finset.mem_univ _⟩)
      (fun _ _ _ _ e => Fin.succAbove_right_injective e) ?_ ?_
    · intro r hr
      obtain ⟨s,h⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hr).1
      exact ⟨s,Finset.mem_univ _,h⟩
    · intro r _
      rw [Reveal.extend_off]
      rfl

end Minors
end Lieb
