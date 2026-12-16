module

public import LiebMasterReductionLean.BarrierBlock

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
variable {I : Type} [Fintype I] [DecidableEq I] {H : Finset I}

theorem joins (M : Matrix I I ℝ) (H : Finset I) :
    (∑ g ∈ Finset.univ.image (join H), ∏ i, M i (g i)) = part M H * part M Hᶜ := by
  rw [Finset.sum_image (join_injective H).injOn,part,part,perm_rows,perm_rows,
    Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_prod_compl H,Finset.prod_subtype H (p:=fun i => i ∈ H) (fun _ => Iff.rfl),
    Finset.prod_subtype Hᶜ (p:=fun i => i ∈ Hᶜ) (fun _ => Iff.rfl)]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by rw [join_left _ i.property]; rfl
  · exact Finset.prod_congr rfl fun i _ => by rw [join_right _ i.property]; rfl

theorem factor {M : Matrix I I ℝ} (hc : ∀ i ∈ H, ∀ j ∉ H, M i j = 0) :
    M.permanent = part M H * part M Hᶜ := by
  rw [perm_rows,← joins]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
  by_contra hn
  have hm (i) (hi : i ∈ H) : g i ∈ H := by
    by_contra he
    exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (hc i hi _ he))
  obtain ⟨p,hp⟩ := join_range g hm
  exact hg (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩)

theorem separated {M : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ M i j) (H : Finset I) :
    part M H * part M Hᶜ ≤ M.permanent := by
  rw [← joins,perm_rows]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun g _ _ => Finset.prod_nonneg fun i _ => hn i (g i)

omit [Fintype I] in
theorem part_nonneg {M : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ M i j) (H : Finset I) :
    0 ≤ part M H := by
  rw [part,perm_rows]
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hn _ _

end Barrier
end Lieb
