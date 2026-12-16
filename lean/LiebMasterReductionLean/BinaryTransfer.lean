module

public import LiebMasterReductionLean.CyclicFiber

/-!
# A weighted comparison on a common quotient of order two

The two mixed products of a term with a deficit and the product of both
deficits twisted by the nontrivial sign are positive after class averaging.
Adding these inequalities charges the nonidentity coset three times.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Binary

variable {G I J : Type} [Group G] [Fintype G] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {p : G →* Perm I} {q : G →* Perm J}

def Good (p : G →* Perm I) (a : Perm I → ℂ) : Prop :=
  Positive (fun g : p.range => ∑ u : p.range, a (u*g*u⁻¹).val)

theorem good_term (p : G →* Perm I) {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    Good p (term A) := by
  have ht := positive_term ha p.range.subtype
  have h := posSemidef_sum Finset.univ (fun (u : p.range) _ => ht.submatrix (MulAut.conj u))
  unfold Good Positive
  convert h using 1
  ext i j
  simp only [Matrix.sum_apply,of_apply,submatrix_apply,← map_inv,← map_mul]
  rfl

def delta (A : Matrix I I ℂ) (g : Perm I) := if g = 1 then A.permanent else 0

theorem good_gap (hl : Upper p.range) {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    Good p (fun g => delta A g - term A g) := by
  have he (u g : p.range) : (u*g*u⁻¹).val = 1 ↔ g = 1 := by
    rw [← Subgroup.coe_one (H := p.range),Subtype.val_inj,mul_inv_eq_one,mul_eq_left]
  unfold Good
  simp only [delta,he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_ite,mul_zero]
  convert class_positive hl ha using 1
  ext g
  by_cases h : g = 1 <;> simp only [classTerm,h,ite_true,ite_false] <;>
    congr 6 <;> exact Subsingleton.elim _ _

def Independent (p : G →* Perm I) (q : G →* Perm J) (χ : G → ℂ) : Prop :=
  ∀ u g : G, ∃ g', χ g' = χ g ∧ p g' = p (u*g*u⁻¹) ∧ q g' = q g

variable {χ : G → ℂ}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem remove_average (a : Perm I → ℂ) (b : Perm J → ℂ)
    (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (hc : Independent p q χ) (u : p.range) :
    ∑ g, χ g * a (u*p.rangeRestrict g*u⁻¹).val * b (q g) =
      ∑ g, χ g * a (p g) * b (q g) := by
  obtain ⟨v,rfl⟩ := p.rangeRestrict_surjective u
  choose r h₁ h₂ h₃ using hc v
  have hi : Function.Injective r := by
    intro x y he
    apply hf
    · have h := (h₂ x).symm.trans ((congrArg p he).trans (h₂ y))
      simpa only [map_mul,mul_right_cancel_iff,mul_left_cancel_iff] using h
    · exact (h₃ x).symm.trans ((congrArg q he).trans (h₃ y))
  apply Fintype.sum_equiv (Equiv.ofBijective r (Finite.injective_iff_bijective.mp hi))
  intro g
  change _ = χ (r g) * a (p (r g)) * b (q (r g))
  simp only [h₁,h₂,h₃,map_mul,map_inv]
  rfl

theorem joint {a : Perm I → ℂ} {b : Perm J → ℂ}
    (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (hc : Independent p q χ) (hd : Independent q p χ)
    (hp : Positive χ) (ha : Good p a) (hb : Good q b) :
    0 ≤ ∑ g, χ g * a (p g) * b (q g) := by
  have h := ((hp.product (Positive.pull ha p.rangeRestrict)).product
    (Positive.pull hb q.rangeRestrict)).total
  let c (y : Perm J) := ∑ u : q.range, b (u.val*y*u.val⁻¹)
  change 0 ≤ ∑ g, χ g * (∑ u : p.range, a (u*p.rangeRestrict g*u⁻¹).val) * c (q g) at h
  simp only [Finset.mul_sum,Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  simp only [remove_average a c hf hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have h₁ : (0:ℂ) < Fintype.card p.range := Nat.cast_pos.mpr Fintype.card_pos
  have h₂ : (0:ℂ) < Fintype.card q.range := Nat.cast_pos.mpr Fintype.card_pos
  have ht : 0 ≤ ∑ g, χ g * c (q g) * a (p g) := by
    simp_rw [mul_right_comm (χ _) (c _)]
    exact (mul_le_mul_iff_right₀ h₁).mp ((mul_zero _).le.trans h)
  unfold c at ht
  simp only [Finset.mul_sum,Finset.sum_mul] at ht
  rw [Finset.sum_comm] at ht
  have he (u : q.range) : (∑ g, χ g * b (u.val*q g*u.val⁻¹) * a (p g)) =
      ∑ g, χ g * b (q g) * a (p g) :=
    remove_average b a (fun g h hq hp => hf g h hp hq) hd u
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  simp_rw [mul_right_comm (χ _) (a _)]
  exact (mul_le_mul_iff_right₀ h₂).mp ((mul_zero _).le.trans ht)

omit [Fintype G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Independent.twisted (hc : Independent p q χ) (s : G → ℂ)
    (he : ∀ g h, q g = q h → s g = s h) :
    Independent p q (fun g => χ g * s g) := by
  intro u g
  obtain ⟨v,hv,hp,hq⟩ := hc u g
  exact ⟨v,congrArg₂ (· * ·) hv (he v g hq),hp,hq⟩

theorem weighted (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (hc : Independent p q χ) (hd : Independent q p χ)
    (hp : Positive χ) {s : G → ℂ} (hs : Positive s) (hs1 : s 1 = 1)
    (hsp : ∀ g h, p g = p h → s g = s h) (hsq : ∀ g h, q g = q h → s g = s h)
    (hl : Upper p.range) (hr : Upper q.range)
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∑ g, (2 - s g) * (χ g * (term A (p g) * term B (q g))) ≤
      χ 1 * (A.permanent * B.permanent) := by
  have h₁ := joint hf hc hd hp (good_gap hl ha) (good_term q hb)
  have h₂ := joint hf hc hd hp (good_term p ha) (good_gap hr hb)
  have h₃ := joint hf (hc.twisted s hsq) (hd.twisted s hsp) (hp.product hs)
    (good_gap hl ha) (good_gap hr hb)
  apply sub_nonneg.mp
  refine (add_nonneg (add_nonneg h₁ h₂) h₃).trans_eq ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have hz : χ 1 * (A.permanent * B.permanent) =
      ∑ g, if g = 1 then χ g * (A.permanent * B.permanent) else 0 := by simp
  rw [hz]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h₄ (h : p g = 1) : s g = 1 := (hsp g 1 (h.trans (map_one p).symm)).trans hs1
  have h₅ (h : q g = 1) : s g = 1 := (hsq g 1 (h.trans (map_one q).symm)).trans hs1
  unfold delta
  by_cases h : g = 1
  · subst g
    simp only [map_one,hs1,ite_true]
    ring
  have hn (h₆ : p g = 1) : q g ≠ 1 := fun h₇ => h
    (hf g 1 (h₆.trans (map_one p).symm) (h₇.trans (map_one q).symm))
  by_cases h₆ : p g = 1
  · simp only [h,hn h₆,h₄ h₆,h₆,ite_false,ite_true]
    ring
  by_cases h₇ : q g = 1
  · simp only [h,h₆,h₅ h₇,h₇,ite_false,ite_true]
    ring
  simp only [h,h₆,h₇,ite_false]
  ring

end Lieb.Reduction.Binary
