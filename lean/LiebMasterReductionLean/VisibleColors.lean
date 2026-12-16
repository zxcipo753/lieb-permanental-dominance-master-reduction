module

public import LiebMasterReductionLean.YoungCut

/-!
# Character sums on stabilizers of colorings

Expanding a matrix through a basis of its column space colors each row
by one of the basis elements. A summand can contribute only when the
character has nonzero average on every subgroup preserving its coloring.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset Module
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Crossing

variable {D : Type} [Fintype D] [DecidableEq D] {H : Subgroup (Perm D)}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ H V} {A : Matrix D D ℂ}

omit [DecidableEq D] in
theorem through_rank (A : Matrix D D ℂ) :
    ∃ (x : D → Fin A.rank → ℂ) (y : Fin A.rank → D → ℂ),
      ∀ i j, A i j = ∑ r, x i r * y r j := by
  let W := Submodule.span ℂ (Set.range A.col)
  let b : Basis (Fin A.rank) ℂ W := Module.finBasis ℂ W
  let v (j : D) : W := ⟨A.col j,Submodule.subset_span (Set.mem_range_self j)⟩
  refine ⟨fun i r => (b r).val i,fun r j => b.repr (v j) r,fun i j => ?_⟩
  have he := congrArg (fun u : W => u.val i) (b.sum_repr (v j))
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,mul_comm] at he
  exact he.symm

theorem sum_zero {K : Type} [Group K] [Fintype K] (p : K →* H)
    (hz : ∑ k, ρ.character (p k) = 0) (t : H → ℂ) (ht : ∀ g k, t (g * p k) = t g) :
    ∑ g, ρ.character g * t g = 0 := by
  have h (g : H) : spherical ρ p g = 0 := by
    have he := psd_edge (spherical_pos ρ p) 1 g
    have hh : spherical ρ p 1 = 0 := by simpa [spherical] using hz
    simp only [of_apply,mul_inv_cancel,inv_one,mul_one,hh,Complex.zero_re,zero_mul] at he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (spherical ρ p g)])
  have he (k : K) : (∑ g, ρ.character g * t g) = ∑ g, ρ.character (p k * g) * t g := by
    symm
    apply Fintype.sum_equiv (Equiv.mulRight (p k))
    intro g
    rw [Representation.char_mul_comm]
    exact congrArg (_ * ·) (ht g k).symm
  have hh := sum_congr (s₁:=univ) rfl (fun k _ => he k)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  unfold spherical at h
  simp only [← sum_mul,h,sum_const_zero,zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def Visible {R : Type} (H : Subgroup (Perm D)) (χ : H → ℂ) (c : D → R) :=
  ∀ (K : Type) [Group K] [Fintype K] (p : K →* H), (∀ k i, c ((p k).val i) = c i) →
    ∑ k, χ (p k) ≠ 0

theorem visible (hp : A.PosSemidef) (hf : ¬ immanant ρ.character A ≤ A.permanent) :
    ∃ c : D → Fin A.rank, Visible H ρ.character c := by
  by_contra hn
  obtain ⟨x,y,he⟩ := through_rank A
  have h (c : D → Fin A.rank) :
      ∑ g : H, ρ.character g * ∏ i, x i (c i) * y (c i) (g.val i) = 0 := by
    by_contra hne
    apply hn
    refine ⟨c,fun K _ _ p hc hz => hne (sum_zero p hz _ ?_)⟩
    intro g k
    rw [prod_mul_distrib,prod_mul_distrib]
    refine congrArg (_ * ·) ?_
    apply Fintype.prod_equiv (p k).val
    intro i
    rw [hc]
    rfl
  apply hf
  refine le_trans (le_of_eq ?_) (permanent_nonneg hp)
  rw [immanant,mul_eq_zero]
  right
  simp only [term,he,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  simp only [h,sum_const_zero]

omit [DecidableEq D] in
theorem young_preserves {r : ℕ} (hr : r ≤ 2) (c : D → Fin r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (e : I ⊕ J ≃ D),
      ∀ k i, c ((inclusion e k).val i) = c i := by
  let s := {i : D | (c i).val = 0}
  let e := Equiv.Set.sumCompl s
  refine ⟨↥s,↥(sᶜ : Set D),inferInstance,inferInstance,e,fun k i => ?_⟩
  have he (z) : e z ∈ s ↔ z ∈ left ↥s ↥(sᶜ : Set D) := by
    cases z with
    | inl j => exact iff_of_true j.property (Set.mem_range_self _)
    | inr j => exact iff_of_false j.property (by simp [left])
  have ht : (c ((inclusion e k).val i)).val = 0 ↔ (c i).val = 0 := by
    change e (k.val (e.symm i)) ∈ s ↔ i ∈ s
    rw [he,k.property,← he,e.apply_symm_apply]
  exact Fin.ext (by omega)

theorem rank_bound (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) (he : H = ⊤) : 3 ≤ A.rank := by
  subst H
  by_contra! hr
  obtain ⟨c,hc⟩ := visible hp hf
  obtain ⟨I,J,_,_,e,hp'⟩ := young_preserves (by omega) c
  exact hf (symmetric hi e (hc _ (inclusion e) hp') hp)

end Lieb.Reduction.Crossing
