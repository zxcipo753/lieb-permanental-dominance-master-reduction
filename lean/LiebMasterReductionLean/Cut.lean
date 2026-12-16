module

public import LiebMasterReductionLean.Grading

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {T I J D : Type} [Fintype T] [Fintype I] [Fintype J] {A : Matrix D D ℂ}

theorem peel_axis [DecidableEq T] {M : Matrix T T ℂ} (hM : M.IsHermitian) (v : T → ℂ) (a : T)
    (hz : ∀ b, b ≠ a → M a b = 0) :
    let w := Function.update v a 0
    star v ⬝ᵥ M *ᵥ v = star (v a) * (M a a * v a) + star w ⬝ᵥ M *ᵥ w := by
  intro w
  have he : M.mulVec v a = M a a * v a := by
    exact Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
      (fun b _ hb => by simp [hz b hb])
  rw [dotProduct, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ (fun i => star w i * (M *ᵥ w) i) (Finset.mem_univ a),
    Pi.star_apply, Pi.star_apply, he, show w a = 0 from Function.update_self _ _ _,
    star_zero, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hia := (Finset.mem_erase.mp hi).1
  rw [Pi.star_apply, Pi.star_apply, show w i = v i from Function.update_of_ne hia _ _]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    by_cases hja : j = a
    · subst j
      change M i a * v a = M i a * w a
      rw [← hM.apply i a, hz i hia, star_zero, zero_mul, zero_mul]
    · rw [show w j = v j from Function.update_of_ne hja _ _]

theorem minor_univ (A : Matrix D D ℂ) (x : I → D) (y : J → D) :
    minorValue A x y Set.univ Set.univ = mixed A x y :=
  mixed_reindex A x y (Equiv.Set.univ I) (Equiv.Set.univ J)

omit [Fintype I] [Fintype J] in
theorem minor_empty (A : Matrix D D ℂ) (x : I → D) (y : J → D) :
    minorValue A x y ∅ ∅ = 1 := by
  have : Unique (↥(∅ : Set I) ≃ ↥(∅ : Set J)) :=
    ⟨⟨Equiv.equivOfIsEmpty _ _⟩, fun _ => Equiv.ext fun i => isEmptyElim i⟩
  simp [minorValue, mixed_sum]

theorem minor_proper (A : Matrix D D ℂ) (x : I → D) {s : Set I} (h : s ≠ Set.univ) :
    minorValue A x x s Set.univ = 0 := by
  apply mixed_zero
  obtain ⟨i, hi⟩ := not_forall.mp (mt Set.eq_univ_of_forall h)
  rw [Fintype.card_congr (Equiv.Set.univ I)]
  exact (Fintype.card_subtype_lt hi).ne

theorem minor_nonempty (A : Matrix D D ℂ) (x : I → D) {s : Set I} (h : s ≠ ∅) :
    minorValue A x x s ∅ = 0 := by
  apply mixed_zero
  rw [Fintype.card_eq_zero (α := ↥(∅ : Set I))]
  exact fun he => h (Set.isEmpty_coe_sort.mp (Fintype.card_eq_zero_iff.mp he))

theorem no_exchange_off (hA : A.PosSemidef) (x : I → D) (y : J → D)
    (z : Set I × Set J) (hz : z ≠ (∅,∅)) :
    exchangeKernel A x y (∅,∅) z = 0 := by
  change minorValue A x x z.1ᶜ (∅ : Set I)ᶜ *
    minorValue A y y (∅ : Set J)ᶜ z.2ᶜ = 0
  rw [Set.compl_empty, Set.compl_empty]
  by_cases h : z.1 = ∅
  · have h' : z.2 ≠ ∅ := fun he => hz (Prod.ext h he)
    have he := minor_proper A y (s := z.2ᶜ) (by simpa using h')
    have hs : minorValue A y y Set.univ z.2ᶜ = star (minorValue A y y z.2ᶜ Set.univ) :=
      (mixed_star hA.isHermitian _ _).symm
    rw [hs, he, star_zero, mul_zero]
  · rw [minor_proper A x (by simpa using h), zero_mul]

theorem full_exchange_off (hA : A.PosSemidef) (x : I → D) (y : J → D)
    (z : Set I × Set J) (hz : z ≠ (Set.univ,Set.univ)) :
    exchangeKernel A x y (Set.univ,Set.univ) z = 0 := by
  change minorValue A x x z.1ᶜ (Set.univ : Set I)ᶜ *
    minorValue A y y (Set.univ : Set J)ᶜ z.2ᶜ = 0
  rw [Set.compl_univ, Set.compl_univ]
  by_cases h : z.1 = Set.univ
  · have h' : z.2 ≠ Set.univ := fun he => hz (Prod.ext h he)
    have he := minor_nonempty A y (s := z.2ᶜ) (by simpa using h')
    have hs : minorValue A y y ∅ z.2ᶜ = star (minorValue A y y z.2ᶜ ∅) :=
      (mixed_star hA.isHermitian _ _).symm
    rw [hs, he, star_zero, mul_zero]
  · rw [minor_nonempty A x (by simpa using h), zero_mul]

/-- Product inequality for concatenated lists, including empty or repeated lists. -/
theorem cut (hA : A.PosSemidef) (x : I → D) (y : J → D) :
    mixed A x x * mixed A y y ≤ mixed A (Sum.elim x y) (Sum.elim x y) := by
  have hm := exchange_psd hA x y
  rw [exchange_identity hA.isHermitian, peel_axis hm.isHermitian _ _ (no_exchange_off hA x y)]
  refine le_add_of_le_of_nonneg ?_ (hm.dotProduct_mulVec_nonneg _)
  simp [crossVector, exchangeKernel, minor_empty, minor_univ]

/-- Keeping the full exchange in addition gives the two-block estimate. -/
theorem cut_with_cross [Nonempty I] (hA : A.PosSemidef) (x : I → D) (y : J → D) :
    mixed A x x * mixed A y y + mixed A x y * mixed A y x ≤
      mixed A (Sum.elim x y) (Sum.elim x y) := by
  have hm := exchange_psd hA x y
  have hne : ((Set.univ,Set.univ) : Set I × Set J) ≠ (∅,∅) :=
    fun h => Set.univ_nonempty.ne_empty (congrArg Prod.fst h)
  rw [exchange_identity hA.isHermitian, peel_axis hm.isHermitian _ _ (no_exchange_off hA x y),
    peel_axis hm.isHermitian _ _ (full_exchange_off hA x y), Function.update_of_ne hne]
  rw [← add_assoc]
  refine le_add_of_le_of_nonneg ?_ (hm.dotProduct_mulVec_nonneg _)
  simp [crossVector, exchangeKernel, minor_empty, minor_univ, mixed_star hA.isHermitian, mul_comm]

end Lieb
