module

public import LiebMasterReductionLean.EnergyKernel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs

theorem same_partner (i j k : Fin 4) (hj : j ≠ i) (hk : k ≠ i)
    (h₁ : j.val/2 = i.val/2) (h₂ : k.val/2 = i.val/2) : j = k := by omega

theorem injective {i j : Fin 4} (hij : i.val/2 ≠ j.val/2) :
    Function.Injective (fun g : D8 => (g.val i, g.val j)) := by
  intro g h he
  have hi : g.val i = h.val i := congrArg Prod.fst he
  have hj : g.val j = h.val j := congrArg Prod.snd he
  have ht (k l : Fin 4) (hl : g.val l = h.val l) (hs : k.val/2 = l.val/2) :
      g.val k = h.val k := by
    by_cases hkl : k = l
    · rwa [hkl]
    apply same_partner (g.val l) _ _ (g.val.injective.ne hkl)
    · rw [hl]; exact h.val.injective.ne hkl
    · exact (g.property k l).mpr hs
    rw [hl]
    exact (h.property k l).mpr hs
  apply Subtype.ext
  apply Perm.ext
  intro k
  by_cases hk : k.val/2 = i.val/2
  · exact ht k i hi hk
  exact ht k j hj (by omega)

theorem paired_energy (C : Square 4) {i j : Fin 4} (hij : i.val/2 ≠ j.val/2) :
    ∑ g : D8, (‖C i (g.val i)‖ * ‖C j (g.val j)‖) ^ 2 ≤ rowEnergy C i * rowEnergy C j := by
  let f (p : Fin 4 × Fin 4) := ‖C i p.1‖ ^ 2 * ‖C j p.2‖ ^ 2
  have he : rowEnergy C i * rowEnergy C j = ∑ p, f p := by
    rw [rowEnergy, rowEnergy, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [he]
  exact Finset.sum_le_sum_of_injOn _ (injective hij).injOn (Finset.subset_univ _)
    (fun _ _ => (mul_pow _ _ _).le)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))


theorem paired_sqrt (C : Square 4) {i j : Fin 4} (hij : i.val/2 ≠ j.val/2) :
    Real.sqrt (∑ g : D8, (‖C i (g.val i)‖ * ‖C j (g.val j)‖) ^ 2) ≤
      Real.sqrt (rowEnergy C i) * Real.sqrt (rowEnergy C j) := by
  rw [← Real.sqrt_mul (energy_nonneg C i)]
  exact Real.sqrt_le_sqrt (paired_energy C hij)

theorem rows (C : Square 4) : pairAbs C ≤ ∏ r, Real.sqrt (rowEnergy C r) := by
  let f (g : D8) := ‖C 0 (g.val 0)‖ * ‖C 2 (g.val 2)‖
  let h (g : D8) := ‖C 1 (g.val 1)‖ * ‖C 3 (g.val 3)‖
  have he (g : D8) : ‖term C g.val‖ = f g * h g := by
    rw [term, norm_prod, Fin.prod_univ_four]
    unfold f h
    ring
  unfold pairAbs
  simp_rw [he]
  rw [Fin.prod_univ_four,mul_right_comm _ (Real.sqrt (rowEnergy C 1)) (Real.sqrt (rowEnergy C 2)),
    mul_assoc _ _ (Real.sqrt (rowEnergy C 3))]
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ f h).trans (mul_le_mul
    (paired_sqrt C (i:=0) (j:=2) (by decide))
    (paired_sqrt C (i:=1) (j:=3) (by decide)) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end Pairs
end Lieb
