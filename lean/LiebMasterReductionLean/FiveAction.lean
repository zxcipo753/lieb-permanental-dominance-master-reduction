module

public import LiebMasterReductionLean.FiveCaseMain
public import LiebMasterReductionLean.FiveGiants

/-!
# Degree five and five-letter orbits

For a transitive nongiant action, use the order-five modulus certificate
after transporting the letters. This yields the stronger vector comparison,
so the orbit can be deleted even when coupled to other actions.
-/

@[expose] public section
noncomputable section
open Equiv Matrix MulAction Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem five_transport (hc : Fintype.card I = 5)
    (ht : ∀ i j : I, ∃ g : H, g.val i = j) (ha : ¬ alternatingGroup I ≤ H) :
    ∃ e : I ≃ Fin 5, ∀ g : H, e.permCongr g.val ∈ LiebSubgroup.F20Subgroup := by
  let e := Fintype.equivOfCardEq (hc.trans (Fintype.card_fin 5).symm)
  let K := H.map e.permCongrHom.toMonoidHom
  have hk (x y : Fin 5) : ∃ σ ∈ K, σ x = y := by
    obtain ⟨g,hg⟩ := ht (e.symm x) (e.symm y)
    exact ⟨e.permCongr g.val,⟨g.val,g.property,rfl⟩,by simp [hg]⟩
  obtain ⟨u,hu|hu⟩ := LiebSubgroup.transitive_five K hk
  · refine ⟨e.trans u,fun g => hu ⟨e.permCongr g.val,⟨g.val,g.property,rfl⟩,?_⟩⟩
    apply Perm.ext
    intro i
    change u (e.permCongr g.val (u⁻¹ i)) = (e.trans u).permCongr g.val i
    simp
  exfalso
  apply ha
  intro g hg
  have hm : e.permCongr g ∈ alternatingGroup (Fin 5) := by
    rw [Perm.mem_alternatingGroup,Perm.sign_permCongr]
    exact hg
  obtain ⟨v,hv,he⟩ := hu hm
  exact e.permCongr.injective (show e.permCongr v = _ from he) ▸ hv

theorem five_vector (hc : Fintype.card I = 5)
    (ht : ∀ i j : I, ∃ g : H, g.val i = j) (ha : ¬ alternatingGroup I ≤ H)
    {A : Matrix I I ℂ} (hp : A.PosSemidef) : VectorAt H A := by
  obtain ⟨e,he⟩ := five_transport hc ht ha
  obtain ⟨B,w,hb,hu,_,hw⟩ := normalize_all hp
  let f (g : H) : LiebSubgroup.F20Subgroup := ⟨_,he g⟩
  have hi : Function.Injective f := fun g k h => Subtype.ext
    (e.permCongr.injective (congrArg Subtype.val h))
  have hh : ∑ g : H, ‖term B g.val‖ ≤ B.permanent.re := by
    have hl := LiebSubgroup.F20_mod_le_per5 (hb.submatrix e.symm) (fun i => hu _)
    rw [show LiebSubgroup.permanent (B.submatrix e.symm e.symm) =
      B.permanent from (perm_rows _).symm.trans (perm_reindex B e.symm)] at hl
    refine le_trans ?_ hl
    refine sum_le_sum_of_injOn f hi.injOn (subset_univ _) ?_ (fun _ _ _ => norm_nonneg _)
    intro g _
    exact le_of_eq (congrArg norm (term_reindex B e.symm g.val).symm)
  apply vector_of_absolute hp
  have hv (g : H) : term A g.val = (↑((∏ i, w i)^2 : ℝ) : ℂ) * term B g.val := by
    rw [term,scaled_term (fun i => (w i:ℂ)) (fun i => (w i:ℂ)) hw,
      Complex.ofReal_pow,Complex.ofReal_prod,sq]
    rfl
  simp only [hv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (∏ i, w i)),
    ← mul_sum,normalized_permanent hw,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem Minimal.five_orbit (h : Minimal H) (i : I) (hc : Fintype.card (orbit H i) = 5) :
    alternatingGroup (orbit H i) ≤ (orbitAction H i).range := by
  by_contra ha
  exact h.no_vector_set _ ⟨i,mem_orbit_self i⟩ (orbit_invariant H i)
    (fun _ hp => five_vector hc (orbit_transitive H i) ha hp)

theorem Minimal.no_five {L : Subgroup (Perm (Fin 5))} (h : Minimal L) : False := by
  have ht (i j : Fin 5) : ∃ g : L, g.val i = j := by
    by_contra hn
    have hj : j ∉ orbit L i := fun he => hn (mem_orbit_iff.mp he)
    have h₁ := h.set_four _ ⟨i,mem_orbit_self i⟩ (orbit_invariant L i)
    have h₂ := h.set_four (orbit L i)ᶜ ⟨j,hj⟩ (fun g k => not_congr (orbit_invariant L i g k))
    rw [Fintype.card_compl_set,Fintype.card_fin] at h₂
    omega
  apply h.failure
  by_cases ha : alternatingGroup (Fin 5) ≤ L
  · exact upper_giant_five ha
  intro V _ _ _ ρ _ A hp
  exact (of_vector ρ hp (five_vector (Fintype.card_fin _) ht ha hp)).2

theorem Minimal.degree_ge_six {n : ℕ} [NeZero n] {L : Subgroup (Perm (Fin n))}
    (h : Minimal L) : 6 ≤ n := by
  rcases h.degree_ge_five.eq_or_lt with rfl|hn
  · exact h.no_five.elim
  exact hn

end Lieb.Reduction
