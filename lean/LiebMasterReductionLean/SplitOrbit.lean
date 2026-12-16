module

public import LiebMasterReductionLean.OrbitSupport
public import LiebMasterReductionLean.SchurAverage

/-!
# Removing an independently acting invariant set

Schur averaging gives a product formula for the normalized character.
Restricting the representation to each factor and invoking the smaller-degree
hypothesis twice then suffices, even for a matrix with nonzero cross blocks.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction

variable {G B C : Type} [Group G] [Group B] [Group C] [Fintype G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem character_prod (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible)
    (r : B × C ≃* G) (x : B) (y : C) :
    ρ.character (r (x,y)) =
      ρ.character (r (x,1)) * (ρ.character 1)⁻¹ * ρ.character (r (1,y)) := by
  have ht (u : G) :
      LinearMap.trace ℂ V (ρ (r (x,1)) * ρ (u⁻¹ * r (1,y) * u)) = ρ.character (r (x,y)) := by
    obtain ⟨⟨a,b⟩,rfl⟩ := r.surjective u
    rw [← map_mul]
    have he : r (x,1) * ((r (a,b))⁻¹ * r (1,y) * r (a,b)) =
        r (1,b⁻¹) * r (x,y) * (r (1,b⁻¹))⁻¹ := by
      simp only [← map_inv,← map_mul]
      congr 1
      ext <;> simp
    rw [he]
    exact Representation.char_conj ρ _ _
  have he := Inertia.average_character ρ hi (ρ (r (x,1))) (r (1,y))
  simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  simp only [mul_assoc] at he
  rw [mul_assoc]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := G)).ne') he

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {H : Subgroup (Perm K)}
    {L : Subgroup (Perm I)} {R : Subgroup (Perm J)}

theorem split_upper (e : I ⊕ J ≃ K) (r : L × R ≃* H)
    (he : ∀ (x : L) (y : R) z, (r (x,y)).val (e z) = e (sumCongr x.val y.val z))
    (hl : Upper L) (hr : Upper R) : Upper H := by
  intro W _ _ _ ρ hi A hp
  let σ : Representation ℂ L W := ρ.comp (r.toMonoidHom.comp (MonoidHom.inl L R))
  let τ : Representation ℂ R W := ρ.comp (r.toMonoidHom.comp (MonoidHom.inr L R))
  let M := A.submatrix e e
  let X := M.submatrix Sum.inl Sum.inl
  let Y := M.submatrix Sum.inr Sum.inr
  have hm := hp.submatrix e
  have hx : X.PosSemidef := hm.submatrix _
  have hy : Y.PosSemidef := hm.submatrix _
  have ht (x : L) (y : R) : term A (r (x,y)).val = term X x.val * term Y y.val := by
    rw [← term_sum M x.val y.val,term,term,← Equiv.prod_comp e (fun i => A i ((r (x,y)).val i))]
    simp_rw [he]
    rfl
  have heq : immanant ρ.character A = immanant σ.character X * immanant τ.character Y := by
    unfold immanant
    rw [← Equiv.sum_comp r.toEquiv (fun g => ρ.character g * term A g.val),
      Fintype.sum_prod_type,Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Representation.char_one σ, Representation.char_one τ, ← Representation.char_one ρ]
    change (ρ.character 1)⁻¹ * (ρ.character (r (x,y)) * term A (r (x,y)).val) =
      (ρ.character 1)⁻¹ * (ρ.character (r (x,1)) * term X x.val) *
        ((ρ.character 1)⁻¹ * (ρ.character (r (1,y)) * term Y y.val))
    rw [ht,character_prod ρ hi r x y]
    ring
  rw [heq,← perm_reindex A e]
  exact (mul_le_mul (upper_all hl hx σ) (upper_all hr hy τ) (immanant_nonneg τ hy)
    (permanent_nonneg hx)).trans (cut_sum hm)

/-- Both parts are nonempty. A minimal failure cannot have all pairs of actions. -/
theorem Minimal.no_split [Nonempty I] [Nonempty J] (h : Minimal H)
    (e : I ⊕ J ≃ K) {p : H →* Perm I} {q : H →* Perm J}
    (he : ∀ (g : H) z, g.val (e z) = e (sumCongr (p g) (q g) z))
    (hs : ∀ g : H, ∃ k : H, q k = 1 ∧ p k = p g) : False := by
  let f := p.rangeRestrict.prod q.rangeRestrict
  have hf : Function.Bijective f := by
    constructor
    · intro g k h₁
      exact faithful_parts e he _ _ (congrArg (fun x => x.1.val) h₁)
        (congrArg (fun x => x.2.val) h₁)
    · rintro ⟨⟨_,x,rfl⟩,⟨_,y,rfl⟩⟩
      obtain ⟨k,hk,hk'⟩ := hs (x * y⁻¹)
      refine ⟨k * y,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change p (k * y) = p x
        rw [map_mul,hk',map_mul,map_inv,inv_mul_cancel_right]
      · change q (k * y) = q y
        rw [map_mul,hk,one_mul]
  let r := MulEquiv.ofBijective f hf
  apply h.failure
  apply split_upper e r.symm
  · intro x y z
    have hh : f (r.symm (x,y)) = (x,y) := r.apply_symm_apply _
    have hp : p (r.symm (x,y)) = x.val := congrArg (fun a => a.1.val) hh
    have hq : q (r.symm (x,y)) = y.val := congrArg (fun a => a.2.val) hh
    rw [he,hp,hq]
  · apply h.degree I
    rw [← Fintype.card_congr e, Fintype.card_sum]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  · apply h.degree J
    rw [← Fintype.card_congr e, Fintype.card_sum]
    exact Nat.lt_add_of_pos_left Fintype.card_pos

theorem Minimal.proper_support (h : Minimal H) {s : Set K} (hn : s.Nonempty)
    (hc : sᶜ.Nonempty) (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) :
    ∃ g : H, ∀ k : H, (∀ i ∉ s, k.val i = i) → action H s hs k ≠ action H s hs g := by
  have : Nonempty s := hn.to_subtype
  have : Nonempty ↥sᶜ := hc.to_subtype
  by_contra! h₁
  refine h.no_split (Equiv.Set.sumCompl s) (p := action H s hs)
    (q := action H sᶜ (fun g i => not_congr (hs g i))) ?_ ?_
  · rintro g (x|y) <;> rfl
  · intro g
    obtain ⟨k,hk,he⟩ := h₁ g
    exact ⟨k,Perm.ext fun i => Subtype.ext (hk i.val i.property),he⟩

end Lieb.Reduction
