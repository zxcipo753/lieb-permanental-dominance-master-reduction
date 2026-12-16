module
public import LiebMasterReductionLean.OppositeQuotient

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise ComplexOrder
namespace Lieb.Reduction
variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {i j : Fin n}


theorem CoupledOrbits.fifteen (hc : CoupledOrbits H) (h : OrbitRestrictions H)
    (ho : OrbitProfile H) : 15 ≤ n := by
  by_contra! hn
  obtain ⟨i,j,he,hi,hh⟩ := hc.split hn
  have hj := ho.primitive j (by have := ho.size i; omega)
  have hi' := ho.primitive i (by omega)
  have h14 := hc.size
  by_cases h7 : Fintype.card (orbit H i) = 7
  · have hp : (Nat.card (orbit H i)).Prime := by rw [Nat.card_eq_fintype_card,h7]; decide
    obtain ⟨q,hs,_,hf⟩ := hc.opposite_quotient h he (prime_rigid i hp)
    have hq : (Nat.card (orbit H j)).Prime := by
      rw [Nat.card_eq_fintype_card,show Fintype.card (orbit H j) = 7 by omega]
      decide
    exact hf (prime_quotient_injective hq q hs (fun _ => (hc.images i).2 inferInstance))
  have hl := ho.size i
  have hrig : RigidImage (orbitAction H i).range ∧ 5 ∣ Nat.card (orbitAction H i).range := by
    rcases hl.eq_or_lt with h5|h6
    · have hp : (Nat.card (orbit H i)).Prime := by rw [Nat.card_eq_fintype_card,h5.symm]; decide
      have hd := (five_image_facts h5.symm (ho.five i h5.symm)).2
      refine ⟨prime_rigid i hp,?_⟩
      rcases hd with hd|hd <;> rw [hd] <;> decide
    obtain ⟨hr,hd,_⟩ := six_rigid (by omega) hi'
    exact ⟨hr,hd⟩
  obtain ⟨q,hs,_,hf⟩ := hc.opposite_quotient h he hrig.1
  apply hf
  apply long_prime_quotient hj Nat.prime_five _ _ q hs
    (fun _ => (hc.images i).2 inferInstance) hrig.2
  all_goals rw [Nat.card_eq_fintype_card]; omega

/-- This is the intransitive branch of the original joint comparison below 15.
It does not use the order induction hypothesis. -/
theorem joint_coupled_below_fifteen (hn : n < 15) (h : OrbitRestrictions H)
    (ho : OrbitProfile H) (hc : CoupledOrbits H) (χ : H → ℂ) (A : Square n) :
    immanant χ A ≤ A.permanent :=
  (hn.not_ge (hc.fifteen h ho)).elim

end Lieb.Reduction
