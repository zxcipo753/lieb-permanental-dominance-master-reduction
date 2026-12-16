module
public import LiebMasterReductionLean.QuarterCases

/-! Complementary permutation bases for a group containing no three-cycle. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction.Half
variable {I : Type} [Fintype I] [DecidableEq I] {T : Subgroup (Perm I)}

private theorem meet {g h : Perm I} {i : I} (hg : g i ≠ i) (hh : h i ≠ i)
    (hx : ∀ j, j ≠ i → g j = j ∨ h j = j) :
    Perm.IsThreeCycle (g*h*(h*g)⁻¹) := by
  have a := (hx _ hg).resolve_left (fun e => hg (g.injective e))
  have b := (hx _ hh).resolve_right (fun e => hh (h.injective e))
  have c : h i ≠ g i := fun e => hg (h.injective (a.trans e.symm))
  suffices g*h*(h*g)⁻¹ = swap i (h i) * swap i (g i) by
    rw [this]
    exact Perm.isThreeCycle_swap_mul_swap_same hh.symm hg.symm c
  rw [mul_inv_eq_iff_eq_mul]
  ext j
  simp only [Perm.mul_apply]
  by_cases hj : j = i
  · rw [hj,b,a,swap_apply_right,swap_apply_left]
  have fix (t : I) (ht : t ≠ i) (htg : t ≠ g i) (hth : t ≠ h i) :
      swap i (h i) (swap i (g i) t) = t := by
    rw [swap_apply_of_ne_of_ne ht htg,swap_apply_of_ne_of_ne ht hth]
  rcases hx _ hj with hjg|hjh
  · rw [hjg]
    by_cases e : h j = i
    · rw [e,swap_apply_left,swap_apply_of_ne_of_ne hg c.symm]
    by_cases f : h j = j
    · rw [f,hjg,fix _ hj (fun he => hj (g.injective (hjg.trans he))) (fun he => hj (h.injective (f.trans he)))]
    have d := (hx _ e).resolve_right (fun he => f (h.injective he))
    rw [d,fix _ e (fun he => e (g.injective (d.trans he))) (h.injective.ne hj)]
  by_cases f : g j = j
  · rw [f,hjh,f,fix _ hj (fun he => hj (g.injective (f.trans he))) (fun he => hj (h.injective (hjh.trans he)))]
  rw [hjh]
  by_cases e : g j = i
  · rw [e,swap_apply_of_ne_of_ne hh c,swap_apply_right]
  have d := (hx _ e).resolve_left (fun he => f (g.injective he))
  rw [d,fix _ e (g.injective.ne hj) (fun he => e (h.injective (d.trans he)))]

def Base (T : Subgroup (Perm I)) (B : Finset I) : Prop :=
  ∀ g ∈ T, (∀ j ∈ B, g j = j) → g = 1

theorem half (ht : IsPreprimitive T I) (ha : ¬ alternatingGroup I ≤ T) :
    ∃ B : Finset I, Base T B ∧ 2*B.card ≤ Fintype.card I := by
  let S := Finset.univ.filter (Base T)
  have hu : Finset.univ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun g _ h =>
    Perm.ext fun j => h j (Finset.mem_univ _)⟩
  obtain ⟨B,hB,hm⟩ := Finset.exists_min_image S Finset.card ⟨_,hu⟩
  have hb := (Finset.mem_filter.mp hB).2
  have hc : Base T Bᶜ := by
    intro g hg hfix
    by_contra hn
    obtain ⟨i,hi,hi'⟩ : ∃ i ∈ B, g i ≠ i := by
      by_contra! h
      exact hn (hb g hg h)
    have hx : ¬ Base T (B.erase i) := by
      intro he
      exact (Finset.card_erase_lt_of_mem hi).not_ge
        (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    unfold Base at hx
    push Not at hx
    obtain ⟨f,hf,hfix',hne⟩ := hx
    have hi'' : f i ≠ i := by
      intro he
      apply hne
      apply hb _ hf
      intro j hj
      by_cases hj' : j = i
      · rwa [hj']
      exact hfix' _ (Finset.mem_erase.mpr ⟨hj',hj⟩)
    apply ha
    apply Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem ht
      (meet hi' hi'' ?_) (T.mul_mem (T.mul_mem hg hf) (T.inv_mem (T.mul_mem hf hg)))
    intro j hj
    by_cases he : j ∈ B
    · exact Or.inr (hfix' j (Finset.mem_erase.mpr ⟨hj,he⟩))
    exact Or.inl (hfix j (Finset.mem_compl.mpr he))
  have he := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
  rw [Finset.card_compl] at he
  exact ⟨B,hb,by omega⟩

end Lieb.Reduction.Half
