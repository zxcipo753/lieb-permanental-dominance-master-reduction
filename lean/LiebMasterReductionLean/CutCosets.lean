module

public import LiebMasterReductionLean.WeightedCut

/-!
# Double cosets of a two-part Young subgroup

The number of letters crossing the cut is a complete double coset invariant.
Consequently positive functions constant on the double cosets have the
permanent bound.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Crossing

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]

def left (I J : Type) : Set (I ⊕ J) := Set.range Sum.inl

def young (I J : Type) : Subgroup (Perm (I ⊕ J)) where
  carrier := {g | ∀ x, g x ∈ left I J ↔ x ∈ left I J}
  one_mem' _ := Iff.rfl
  mul_mem' {g h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg (g⁻¹ x)).symm

theorem matching {s t : Set D} (hc : Fintype.card ↥s = Fintype.card ↥t) :
    ∃ u : Perm D, ∀ i, u i ∈ t ↔ i ∈ s := by
  let a := Fintype.equivOfCardEq hc
  let b : ↥(sᶜ : Set D) ≃ ↥(tᶜ : Set D) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,hc])
  let u := (Equiv.Set.sumCompl s).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.Set.sumCompl t))
  refine ⟨u,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := (Equiv.Set.sumCompl s).surjective i
  simp only [u,trans_apply,symm_apply_apply]
  cases j with
  | inl j => exact iff_of_true (a j).property j.property
  | inr j => exact iff_of_false (b j).property j.property

theorem image_card (g : Perm (I ⊕ J)) :
    Fintype.card ↥(Sum.inl ⁻¹' Set.range (g ∘ Sum.inl) : Set I) + count g = Fintype.card I := by
  let S := Set.range (g ∘ Sum.inl)
  let e : ↥S ≃ (Sum.inl ⁻¹' S : Set I) ⊕ (Sum.inr ⁻¹' S : Set J) :=
    Equiv.subtypeSum (p := (· ∈ S))
  let a : I ≃ ↥S := Equiv.ofInjective _ (g.injective.comp Sum.inl_injective)
  rw [count,rightSize,Nat.card_eq_fintype_card,← Fintype.card_sum]
  exact (Fintype.card_congr (a.trans e)).symm

theorem double_coset (g h : Perm (I ⊕ J)) (hc : count g = count h) :
    ∃ u v : young I J, h = u.val * g * v.val := by
  let S := Set.range (g ∘ Sum.inl)
  let T := Set.range (h ∘ Sum.inl)
  have hi : Fintype.card ↥(Sum.inl ⁻¹' S : Set I) =
      Fintype.card ↥(Sum.inl ⁻¹' T : Set I) := by
    have he := image_card g
    rw [hc] at he
    exact Nat.add_right_cancel (he.trans (image_card h).symm)
  have hj : Fintype.card ↥(Sum.inr ⁻¹' S : Set J) =
      Fintype.card ↥(Sum.inr ⁻¹' T : Set J) := by
    simp only [count,rightSize,Nat.card_eq_fintype_card] at hc
    exact hc
  obtain ⟨a,ha⟩ := matching hi
  obtain ⟨b,hb⟩ := matching hj
  let u := Equiv.sumCongr a b
  have hu : u ∈ young I J := by
    rintro (i|j) <;> simp [left,u]
  have he (x) : u x ∈ T ↔ x ∈ S := by
    cases x with
    | inl i => exact ha i
    | inr j => exact hb j
  have hm (w : Perm (I ⊕ J)) (x) : w x ∈ Set.range (w ∘ Sum.inl) ↔ x ∈ left I J := by
    simp [left,Set.mem_range]
  let v := g⁻¹ * u⁻¹ * h
  have hv : v ∈ young I J := by
    intro x
    rw [← hm g,← he,← hm h x]
    simp [v,T]
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,by change h = u*g*v; unfold v; group⟩

theorem count_inv (g : Perm (I ⊕ J)) : count g = count g⁻¹ := by
  apply Nat.add_left_cancel (n := Fintype.card ↥(Sum.inl ⁻¹' Set.range (g ∘ Sum.inl) : Set I))
  rw [image_card,← image_card g⁻¹]
  congr 1
  let p (g : Perm (I ⊕ J)) := (Sum.inl ⁻¹' Set.range (g ∘ Sum.inl) : Set I)
  have hx (w : Perm (I ⊕ J)) (i : ↥(p w)) :
      ∃ j : ↥(p w⁻¹), w (Sum.inl j.val) = Sum.inl i.val := by
    obtain ⟨j,hj⟩ := i.property
    refine ⟨⟨j,i.val,?_⟩,hj⟩
    change w⁻¹ (Sum.inl i.val) = Sum.inl j
    rw [← show w (Sum.inl j) = _ from hj]; simp
  have ht (w : Perm (I ⊕ J)) : Fintype.card ↥(p w) ≤ Fintype.card ↥(p w⁻¹) := by
    choose a ha using hx w
    exact Fintype.card_le_of_injective a fun i j hij => Subtype.ext (Sum.inl.inj
      ((ha i).symm.trans (hij.symm ▸ ha j)))
  symm
  exact le_antisymm (ht g) (by simpa only [inv_inv] using ht g⁻¹)

theorem radial_of_count {G : Type} [Group G] [Fintype G] {f : G → ℂ} (hf : Positive f)
    (c : G → ℕ) (he : ∀ g, c g = c g⁻¹) (hh : ∀ g h, c g = c h → f h = f g) :
    ∃ w : ℕ → ℂ, (∀ k, 0 ≤ w k) ∧ (∀ g, f 1 - f g = w (c g)) := by
  have hb (g) : 0 ≤ f 1 - f g := by
    have ha := hf.isHermitian.apply (1 : G) g
    have hd := hf.diag_nonneg (i := 1)
    have ht := psd_edge hf 1 g
    simp only [of_apply,inv_one,mul_one,one_mul,mul_inv_cancel] at ha hd ht
    rw [hh g _ (he g)] at ha
    apply sub_nonneg.mpr
    rw [Complex.le_def]
    exact ⟨(Complex.re_le_norm _).trans (by nlinarith [(Complex.nonneg_iff.mp hd).1]),
      by simpa [← (Complex.nonneg_iff.mp hd).2,Complex.star_def] using
        (show (f g).im = 0 by have := congrArg Complex.im ha; simp at this; linarith)⟩
  have hex (k : ℕ) : ∃ z : ℂ, 0 ≤ z ∧ ∀ g, c g = k → f 1 - f g = z := by
    by_cases h : ∃ g : G, c g = k
    · obtain ⟨g,rfl⟩ := h
      exact ⟨_,hb g,fun u hu => by rw [hh g u hu.symm]⟩
    exact ⟨0,le_rfl,fun g hg => (h ⟨g,hg⟩).elim⟩
  choose w hw he' using hex
  exact ⟨w,hw,fun g => he' _ g rfl⟩


theorem radial {f : Perm (I ⊕ J) → ℂ} (hf : Positive f)
    (hc : ∀ (u v : young I J) g, f (u.val*g*v.val) = f g) :
    ∃ w : ℕ → ℂ, (∀ k, 0 ≤ w k) ∧ (∀ g, f 1 - f g = w (count g)) := by
  have hh (g h) (he : count g = count h) : f h = f g := by
    obtain ⟨u,v,rfl⟩ := double_coset g h he
    exact hc u v g
  exact radial_of_count hf count count_inv hh

theorem compare [DecidableEq D] {A : Matrix D D ℂ} (hp : A.PosSemidef)
    (e : I ⊕ J ≃ D) {f : Perm (I ⊕ J) → ℂ} (hf : Positive f)
    (hc : ∀ (u v : young I J) g, f (u.val*g*v.val) = f g) :
    ∑ g, f g * term (A.submatrix e e) g ≤ f 1 * A.permanent := by
  obtain ⟨w,hw,h⟩ := radial hf hc
  have he : Sum.elim (e ∘ Sum.inl) (e ∘ Sum.inr) = ⇑e := by funext i; cases i <;> rfl
  have ht := weighted hp (e ∘ Sum.inl) (e ∘ Sum.inr) hw
  rw [he] at ht
  simp only [← h,sub_mul,sum_sub_distrib,← mul_sum,sub_nonneg] at ht
  rw [← perm_reindex A e,perm_rows]
  exact ht

end Lieb.Reduction.Crossing
