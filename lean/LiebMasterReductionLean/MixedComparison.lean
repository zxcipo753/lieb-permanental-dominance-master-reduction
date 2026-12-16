module
public import LiebMasterReductionLean.MixedBase

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise ComplexOrder
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable {i j : I}
private theorem flex_bound {A : Matrix I I ℂ} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (h : ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → (∀ (g : H) i, c (g.val i) = c i) →
      ∃ (k : ℕ) (b : Fin k → I), Determines H b ∧ 4 * ∑ j, c (b j) ≤ ∑ i, c i) :
    ∀ (d : DecidableEq I) (t : Fintype H),
      ∑ g ∈ @Finset.univ H t, ‖term A g.val‖ ≤ (@Matrix.permanent I d _ ℂ _ A).re := by
  let d₀ : DecidableEq I := inferInstance
  let t₀ : Fintype H := inferInstance
  intro d t
  have ed : d = d₀ := Subsingleton.elim _ _
  have et : t = t₀ := Subsingleton.elim _ _
  subst d t
  exact weighted_absolute hp hu h


theorem mixed_weight (he : (orbit H i)ᶜ = orbit H j)
    (h7 : Nat.card (orbit H i) = 7) (h8 : Nat.card (orbit H j) = 8)
    (x : orbit H i) (y z : orbit H j) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ (g : H) i, c (g.val i) = c i) :
    4 * ∑ k : Fin 3, c (![x.val,y.val,z.val] k) ≤ ∑ l, c l := by
  have hs (r : I) (t : orbit H r) : c t.val = c r := by
    obtain ⟨g,hg'⟩ := mem_orbit_iff.mp t.property
    exact (congrArg c hg'.symm).trans (hg g r)
  let e := ((Equiv.refl ↥(orbit H i)).sumCongr (show ↥(orbit H j) ≃ ↥(orbit H i)ᶜ from
    ⟨fun t => ⟨t.val,he.symm ▸ t.property⟩,fun t => ⟨t.val,he ▸ t.property⟩,
      fun _ => rfl,fun _ => rfl⟩)).trans
    (Equiv.Set.sumCompl (orbit H i))
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  change _ ≤ (∑ a : orbit H i, c a.val) + ∑ b : orbit H j, c b.val
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,h7,h8]
  push_cast
  linarith [hc i]

theorem mixed_comparison [DecidableEq I] (he : (orbit H i)ᶜ = orbit H j)
    (h7 : Nat.card (orbit H i) = 7) (h8 : Nat.card (orbit H j) = 8)
    (hr : RegularNormal (orbitAction H i).range)
    {q : (orbitAction H j).range →* (orbitAction H i).range}
    (hq : q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict)
    (hb : ∀ y : orbit H j, Function.Bijective fun u : q.ker => u.val.val y)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) {A : Matrix I I ℂ} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    immanant ρ.character A ≤ A.permanent := by
  obtain ⟨x,y,z,hd⟩ := mixed_base he h7 hr hq hb
  have hv : VectorAt H A := by
    apply vector_of_absolute hp
    refine flex_bound (H:=H) hp hu ?_ inferInstance inferInstance
    intro c hc hg
    exact ⟨3,![x.val,y.val,z.val],hd,mixed_weight he h7 h8 x y z c hc hg⟩
  exact (of_vector ρ hp hv).2

end Lieb.Reduction
