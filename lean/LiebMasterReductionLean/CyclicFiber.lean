module

public import LiebMasterReductionLean.Twist
public import LiebMasterReductionLean.ClassTransfer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Deletion across a cyclic common quotient

Write the two commuting kernels as M and N. A lift t of a generator of
G/(MN) acts by conjugation on N. A twisted average over N implements that
conjugation in the failing representation while commuting with M and t.
Thus one may average the first permutation term over its conjugacy class
without changing the joint sum.
-/

@[expose] public section
noncomputable section
open Equiv Module Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction
open Inertia

variable {G I J : Type} [Group G] [Fintype G]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {p : G →* Perm I} {q : G →* Perm J}

theorem cyclic_lift (hc : IsCyclic (G ⧸ (p.ker ⊔ q.ker))) :
    ∃ t : G, ∀ g : G, ∃ (a : p.ker) (b : q.ker) (k : ℕ), a.val * b.val * t^k = g := by
  let N := p.ker ⊔ q.ker
  let π := QuotientGroup.mk' N
  obtain ⟨x,hx⟩ := IsCyclic.exists_monoid_generator (α := G ⧸ N)
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective N x
  refine ⟨t,fun g => ?_⟩
  obtain ⟨k,hk⟩ := hx (π g)
  have he : g * (t^k)⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (g * (t^k)⁻¹) = 1
    rw [map_mul,map_inv,map_pow,show π t ^ k = π g from hk,mul_inv_cancel]
  obtain ⟨a,ha,b,hb,heq⟩ := Subgroup.mem_sup_of_normal_right.mp he
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,k,by change a*b*t^k = g; rw [heq,inv_mul_cancel_right]⟩

omit [FiniteDimensional ℂ V] in
private theorem twist_action (ρ : Representation ℂ G V)
    (hf : ∀ g h, p g = p h → q g = q h → g = h)
    {t : G} (ht : ∀ g : G, ∃ (a : p.ker) (b : q.ker) (k : ℕ), a.val * b.val * t^k = g)
    (x : q.ker) (g : G) :
    ∃ g', ρ g * Inertia.twist ρ t x = Inertia.twist ρ t x * ρ g' ∧
      p g' = p (t*g*t⁻¹) ∧ q g' = q g := by
  obtain ⟨a,b,k,rfl⟩ := ht g
  have ha := MonoidHom.mem_ker.mp a.property
  have hb := MonoidHom.mem_ker.mp b.property
  have hcomm (n : q.ker) : Commute a.val n.val := by
    apply hf <;> simp [ha,MonoidHom.mem_ker.mp n.property]
  refine ⟨a.val * (MulAut.conjNormal t b).val * t^k,?_,?_,?_⟩
  · have h₀ : Commute (ρ t) (Inertia.twist ρ t x) := twist_commutes ρ t x
    rw [map_mul,map_mul,map_pow,mul_assoc,(h₀.pow_left k).eq,← mul_assoc,
      mul_assoc (ρ a.val),twist_intertwines,← mul_assoc,twist_centralizer ρ t x hcomm]
    simp only [map_mul,map_pow,mul_assoc]
  · simp only [MulAut.conjNormal_apply,map_mul,map_inv,map_pow,ha,one_mul,mul_assoc]
    rw [((Commute.refl (p t)).inv_left.pow_right k).eq]
  · simp [MulAut.conjNormal_apply,hb]

/- An independent conjugation preserving the character can be iterated. -/
omit [Fintype G] in
private theorem conjugate_power (χ : G → ℂ) {t : G}
    (h : ∀ g : G, ∃ g', χ g' = χ g ∧ p g' = p (t*g*t⁻¹) ∧ q g' = q g)
    (k : ℕ) (g : G) :
    ∃ g', χ g' = χ g ∧ p g' = p (t^k*g*(t^k)⁻¹) ∧ q g' = q g := by
  induction k with
  | zero => exact ⟨g,rfl,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨g',h₁,h₂,h₃⟩ := ih
    obtain ⟨u,h₄,h₅,h₆⟩ := h g'
    refine ⟨u,h₄.trans h₁,h₅.trans ?_,h₆.trans h₃⟩
    rw [map_mul,map_mul,h₂,← map_mul,← map_mul,pow_succ']
    group

theorem independent_conjugation (ρ : Representation ℂ G V) (hi : ρ.IsIrreducible)
    (hf : ∀ g h, p g = p h → q g = q h → g = h)
    {t : G} (ht : ∀ g : G, ∃ (a : p.ker) (b : q.ker) (k : ℕ), a.val * b.val * t^k = g)
    (x : q.ker) (hx : Inertia.twist ρ t x ≠ 0) (u g : G) :
    ∃ g', ρ.character g' = ρ.character g ∧ p g' = p (u*g*u⁻¹) ∧ q g' = q g := by
  have h := twist_action ρ hf ht x
  have hb := full_range ρ hi hx (fun v => (h v).imp fun _ hv => hv.1)
  have hh (v : G) : ∃ v', ρ.character v' = ρ.character v ∧
      p v' = p (t*v*t⁻¹) ∧ q v' = q v := by
    obtain ⟨v',hv,hv'⟩ := h v
    exact ⟨v',char_of_intertwines ρ hb hv,hv'⟩
  obtain ⟨a,b,k,rfl⟩ := ht u
  obtain ⟨v,h₁,h₂,h₃⟩ := conjugate_power ρ.character hh k g
  refine ⟨b.val*v*b.val⁻¹,(Representation.char_conj ρ _ _).trans h₁,?_,?_⟩
  · rw [map_mul,map_mul,h₂]
    simp [MonoidHom.mem_ker.mp a.property,mul_assoc]
  · simp [MonoidHom.mem_ker.mp b.property,h₃]


variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem joint_of_conjugation (ρ : Representation ℂ G V)
    (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (hl : Upper p.range) (hr : Upper (residual p q).range)
    (hc : ∀ u g : G, ∃ g', ρ.character g' = ρ.character g ∧
      p g' = p (u*g*u⁻¹) ∧ q g' = q g)
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (ρ.character 1)⁻¹ * (∑ g, ρ.character g * (term A (p g) * term B (q g))) ≤
      A.permanent * B.permanent := by
  let f (g : G) := ρ.character g * term B (q g)
  have hp : Positive ρ.character := (character_facts ρ).1
  have ht : ∑ g, f g * term A (p g) ≤ (∑ g, if p g = 1 then f g else 0) * A.permanent := by
    apply class_transfer p hl ha (hp.product (positive_term hb q))
    intro u
    choose r h₁ h₂ h₃ using hc u
    have hi : Function.Injective r := by
      intro x y he
      apply hf
      · have h := (h₂ x).symm.trans ((congrArg p he).trans (h₂ y))
        simpa only [map_mul,mul_right_cancel_iff,mul_left_cancel_iff] using h
      · exact (h₃ x).symm.trans ((congrArg q he).trans (h₃ y))
    apply Fintype.sum_equiv (Equiv.ofBijective r (Finite.injective_iff_bijective.mp hi))
    intro g
    change f g * _ = f (r g) * term A (p (r g))
    simp only [f,h₁,h₂,h₃]
  have hn : 0 ≤ (ρ.character 1)⁻¹ := by
    rw [Representation.char_one]; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  simp only [f,mul_assoc,mul_comm (term B _) (term A _)] at ht
  refine (mul_le_mul_of_nonneg_left ht hn).trans ?_
  rw [← mul_assoc,mul_comm A.permanent]
  exact mul_le_mul_of_nonneg_right (kernel_upper ρ hf hr hb) (permanent_nonneg ha)

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  {H : Subgroup (Perm K)}

/-- A minimal failure cannot be a subdirect product with cyclic common quotient.
The action on either side can be intransitive. -/
theorem Minimal.noncyclic [Nonempty I] [Nonempty J] (h : Minimal H)
    (e : I ⊕ J ≃ K) {p : H →* Perm I} {q : H →* Perm J}
    (he : ∀ (g : H) z, g.val (e z) = e (sumCongr (p g) (q g) z)) :
    ¬ IsCyclic (H ⧸ (p.ker ⊔ q.ker)) := by
  intro hc
  obtain ⟨t,ht⟩ := cyclic_lift hc
  apply h.failure
  intro W _ _ _ σ hi C hp
  by_contra hx
  obtain ⟨U,_,_,_,τ,m,hτ,hm,h₁,h₂⟩ := homogeneous q.ker h hi hp hx
  obtain ⟨x,hx'⟩ := exists_twist σ τ hτ m hm h₂ t (h₁ t)
  have hf := faithful_parts e he
  have hh := independent_conjugation σ hi hf ht x hx'
  have ih := h.degree
  rw [← Fintype.card_congr e] at ih
  have hl : Upper p.range := ih I (by rw [Fintype.card_sum]
                                      exact Nat.lt_add_of_pos_right Fintype.card_pos) _
  let B := C.submatrix e e
  have hb := hp.submatrix e
  have ht' (g : H) : term C g.val = term B (Equiv.sumCongr (p g) (q g)) := by
    rw [term,term,← Equiv.prod_comp e (fun r => C r (g.val r))]
    simp_rw [he]
    rfl
  apply hx
  rw [immanant,← perm_reindex C e]
  simp_rw [ht',term_sum]
  exact (joint_of_conjugation σ hf hl (lower_degree ih _) hh
    (hb.submatrix Sum.inl) (hb.submatrix Sum.inr)).trans (cut_sum hb)

theorem Minimal.noncyclic_part (h : Minimal H) {s : Set K} (hn : s.Nonempty)
    (hc : sᶜ.Nonempty) (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) :
    ¬ IsCyclic (H ⧸ ((action H s hs).ker ⊔
      (action H sᶜ (fun g i => not_congr (hs g i))).ker)) := by
  have : Nonempty s := hn.to_subtype
  have : Nonempty ↥sᶜ := hc.to_subtype
  exact h.noncyclic (Equiv.Set.sumCompl s) (fun g z => by cases z <;> rfl)

end Lieb.Reduction
