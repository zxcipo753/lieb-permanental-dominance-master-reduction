module

public import LiebMasterReductionLean.Edges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

theorem alternating_injective {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective (fun g : A4 => (g.val i, g.val j)) := by
  intro g h he
  have hi : g.val i = h.val i := congrArg Prod.fst he
  have hj : g.val j = h.val j := congrArg Prod.snd he
  let k := (h⁻¹ * g : A4)
  have hki : k.val i = i := by simp [k,hi]
  have hkj : k.val j = j := by simp [k,hj]
  have hs : k.val.supportFinset ⊆ Finset.univ \ {i,j} := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rw [Perm.mem_supportFinset_iff] at hx
    rintro (rfl|rfl)
    · exact hx hki
    · exact hx hkj
  have hc : k.val.supportFinset.card ≤ 2 := by
    have hle := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hle
    simpa [hij] using hle
  have hk : k.val = 1 := by
    by_contra hn
    have heq := hc.antisymm (Perm.two_le_card_supportFinset_of_ne_one hn)
    have hsign : Perm.sign k.val = 1 := k.property
    rw [(Perm.card_supportFinset_eq_two.mp heq).sign_eq] at hsign
    exact (by decide : (-1 : ℤˣ) ≠ 1) hsign
  exact (inv_mul_eq_one.mp (show h⁻¹ * g = 1 from Subtype.ext hk)).symm

theorem pair_energy (C : Square 4) {i j : Fin 4} (hij : i ≠ j) :
    ∑ g : A4, (‖C i (g.val i)‖ * ‖C j (g.val j)‖) ^ 2 ≤ rowEnergy C i * rowEnergy C j := by
  let f (p : Fin 4 × Fin 4) := ‖C i p.1‖ ^ 2 * ‖C j p.2‖ ^ 2
  have he : rowEnergy C i * rowEnergy C j = ∑ p, f p := by
    rw [rowEnergy, rowEnergy, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [he]
  exact Finset.sum_le_sum_of_injOn _ (alternating_injective hij).injOn (Finset.subset_univ _)
    (fun _ _ => (mul_pow _ _ _).le)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem energy_nonneg {a : ℕ} (C : Square a) (i : Fin a) : 0 ≤ rowEnergy C i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pair_energy_sqrt (C : Square 4) {i j : Fin 4} (hij : i ≠ j) :
    Real.sqrt (∑ g : A4, (‖C i (g.val i)‖ * ‖C j (g.val j)‖) ^ 2) ≤
      Real.sqrt (rowEnergy C i) * Real.sqrt (rowEnergy C j) := by
  rw [← Real.sqrt_mul (energy_nonneg C i)]
  exact Real.sqrt_le_sqrt (pair_energy C hij)

/-- The order-four row bound in Section 4, including the unsigned
intermediate sum. No Gram assumption on the cross block is required. -/
theorem alternating_rows (C : Square 4) :
    ∑ g : A4, ‖term C g.val‖ ≤ ∏ r, Real.sqrt (rowEnergy C r) := by
  let f (g : A4) := ‖C 0 (g.val 0)‖ * ‖C 1 (g.val 1)‖
  let h (g : A4) := ‖C 2 (g.val 2)‖ * ‖C 3 (g.val 3)‖
  have he (g : A4) : ‖term C g.val‖ = f g * h g := by
    rw [term, norm_prod, Fin.prod_univ_four, mul_assoc _ _ ‖C 3 (g.val 3)‖]
  simp_rw [he]
  rw [Fin.prod_univ_four, mul_assoc _ _ (Real.sqrt (rowEnergy C 3))]
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ f h).trans (mul_le_mul
    (pair_energy_sqrt C (by decide : (0 : Fin 4) ≠ 1))
    (pair_energy_sqrt C (by decide : (2 : Fin 4) ≠ 3)) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem line_abs_le {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    (χ : H →* ℂ) (C : Matrix I I ℂ) : ‖lineSum χ C‖ ≤ ∑ g : H, ‖term C g.val‖ := by
  have h := (character_facts (lineRep χ)).2
  rw [line_character, Module.finrank_self, Nat.cast_one] at h
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i)

theorem alternating_line_rows (χ : A4 →* ℂ) (C : Square 4) :
    ‖lineSum χ C‖ ≤ ∏ r, Real.sqrt (rowEnergy C r) :=
  by
    refine (line_abs_le χ C).trans (le_trans (le_of_eq ?_) (alternating_rows C))
    congr 2
    exact Subsingleton.elim _ _

end Lieb
