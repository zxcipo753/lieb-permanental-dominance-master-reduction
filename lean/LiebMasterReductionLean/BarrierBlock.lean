module

public import LiebMasterReductionLean.BarrierRows

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
variable {I : Type} [Fintype I] [DecidableEq I] {H : Finset I}

def part (M : Matrix I I ℝ) (H : Finset I) :=
  (M.submatrix (Subtype.val : ↥H → I) Subtype.val).permanent

def join (H : Finset I) (p : Perm ↥H × Perm ↥(Hᶜ : Finset I)) : Perm I :=
  Perm.ofSubtype p.1 * Perm.ofSubtype p.2

theorem join_left (p : Perm ↥H × Perm ↥(Hᶜ : Finset I)) {i : I} (hi : i ∈ H) :
    join H p i = p.1 ⟨i,hi⟩ := by
  rw [join,Perm.mul_apply,Perm.ofSubtype_apply_of_not_mem _ (by simpa using hi : i ∉ Hᶜ),
    Perm.ofSubtype_apply_of_mem _ hi]

theorem join_right (p : Perm ↥H × Perm ↥(Hᶜ : Finset I)) {i : I} (hi : i ∈ Hᶜ) :
    join H p i = p.2 ⟨i,hi⟩ := by
  rw [join,Perm.mul_apply,Perm.ofSubtype_apply_of_mem _ hi,
    Perm.ofSubtype_apply_of_not_mem _ (Finset.mem_compl.mp (p.2 ⟨i,hi⟩).property)]

theorem join_injective (H : Finset I) : Function.Injective (join H) := by
  intro p q he
  apply Prod.ext
  · ext i
    exact (join_left p i.property).symm.trans ((congrArg (fun f : Perm I => f i.val) he).trans
      (join_left q i.property))
  · ext i
    exact (join_right p i.property).symm.trans ((congrArg (fun f : Perm I => f i.val) he).trans
      (join_right q i.property))

theorem join_range (g : Perm I) (h : ∀ i ∈ H, g i ∈ H) :
    ∃ p, join H p = g := by
  have hi : H.image g = H := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
    (by rw [Finset.card_image_of_injective _ g.injective])
  have he (i : I) : g i ∈ H ↔ i ∈ H := by
    refine ⟨fun ht => ?_,h i⟩
    rw [← hi] at ht
    obtain ⟨j,hj,hg⟩ := Finset.mem_image.mp ht
    exact g.injective hg ▸ hj
  have hc (i : I) : g i ∈ Hᶜ ↔ i ∈ Hᶜ := by rw [Finset.mem_compl,Finset.mem_compl,he]
  refine ⟨⟨g.subtypePerm he,g.subtypePerm hc⟩,?_⟩
  ext i
  by_cases hit : i ∈ H
  · rw [join_left _ hit]; rfl
  rw [join_right _ (Finset.mem_compl.mpr hit)]; rfl

end Barrier
end Lieb
