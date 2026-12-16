module

public import LiebMasterReductionLean.Homogeneous

/-!
# Implementing conjugation on one normal factor
-/

@[expose] public section
noncomputable section
open Equiv Module
open scoped ComplexOrder Classical
namespace Lieb.Inertia

variable {G : Type} [Group G] [Fintype G] {N : Subgroup G} [N.Normal]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)

/-- Average over the twisted conjugacy class of k in N. -/
def twist (t : G) (k : N) : End ℂ V :=
  ∑ n : N, ρ (n.val * k.val * (MulAut.conjNormal t n).val⁻¹)

omit [FiniteDimensional ℂ V] in
theorem twist_intertwines (t : G) (k a : N) :
    ρ a.val * twist ρ t k = twist ρ t k * ρ (MulAut.conjNormal t a).val := by
  rw [twist,Finset.sum_mul,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft a)
  intro n
  change _ = ρ ((a*n : N).val * k.val * (MulAut.conjNormal t (a*n)).val⁻¹) * _
  rw [map_mul (MulAut.conjNormal t : MulAut N),Subgroup.coe_mul,Subgroup.coe_mul,
    _root_.mul_inv_rev,← map_mul,← map_mul]
  simp [mul_assoc]

omit [FiniteDimensional ℂ V] in
theorem twist_commutes (t : G) (k : N) :
    ρ t * twist ρ t k = twist ρ t k * ρ t := by
  rw [twist,Finset.sum_mul,Finset.mul_sum]
  apply Fintype.sum_equiv ((MulAut.conjNormal t : MulAut N).toEquiv.trans
    (Equiv.mulRight k⁻¹))
  intro n
  change _ = ρ ((MulAut.conjNormal t n * k⁻¹ : N).val * k.val *
    (MulAut.conjNormal t (MulAut.conjNormal t n * k⁻¹)).val⁻¹) * _
  rw [← map_mul,← map_mul]
  simp only [MulAut.conjNormal_apply,Subgroup.coe_mul,Subgroup.coe_inv]
  congr 1
  group

omit [FiniteDimensional ℂ V] in
theorem twist_centralizer (t : G) (k : N) {m : G} (h : ∀ a : N, Commute m a.val) :
    ρ m * twist ρ t k = twist ρ t k * ρ m := by
  rw [twist,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← map_mul,← map_mul]
  exact congrArg ρ (h (n*k*(MulAut.conjNormal t n)⁻¹)).eq

omit [FiniteDimensional ℂ V] in
theorem exists_twist {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ N W) (hi : σ.IsIrreducible) (m : ℕ) (hm : 0 < m)
    (hσ : ∀ a : N, ρ.character a.val = (m : ℂ) * σ.character a)
    (t : G) (ht : translate σ.character t = σ.character) :
    ∃ k : N, twist ρ t k ≠ 0 := by
  have hc : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hc
  have h₁ := Representation.char_orthonormal σ σ
  rw [ite_eq_left ⟨Representation.Equiv.refl σ⟩] at h₁
  have hn : (∑ n : N, σ.character n * σ.character n⁻¹) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h₁
    exact zero_ne_one h₁
  let c := (m : ℂ) * (Fintype.card N : ℂ) * (σ.character 1)⁻¹
  have hc' : c ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) (inv_ne_zero (degree_pos σ hi).ne')
  have hsum (n : N) :
      ∑ k : N, LinearMap.trace ℂ V (ρ (n.val*k.val*(MulAut.conjNormal t n).val⁻¹) *
        ρ k.val⁻¹) = c * (σ.character n * σ.character n⁻¹) := by
    let a : N := (MulAut.conjNormal t n)⁻¹
    have ha : σ.character a = σ.character n⁻¹ := by
      simpa only [translate,map_inv] using congrFun ht n⁻¹
    have he (k : N) : LinearMap.trace ℂ V
        (ρ (n.val*k.val*(MulAut.conjNormal t n).val⁻¹) * ρ k.val⁻¹) =
        (m : ℂ) * LinearMap.trace ℂ W (σ a * σ (k⁻¹*n*k)) := by
      rw [← map_mul,← map_mul]
      change ρ.character (n*k*a*k⁻¹ : N).val = (m:ℂ) * σ.character (a * (k⁻¹*n*k))
      rw [hσ,Representation.char_mul_comm σ k⁻¹,Representation.char_mul_comm σ (k⁻¹*n*k)]
      simp [mul_assoc]
    simp_rw [he]
    rw [← Finset.mul_sum,average_character σ hi]
    change _ * (_ * σ.character a * _ * _) = _
    rw [ha]
    unfold c
    ring
  by_contra! hz
  have he : ∑ k : N, LinearMap.trace ℂ V (twist ρ t k * ρ k.val⁻¹) = 0 := by simp [hz]
  simp only [twist,Finset.sum_mul,map_sum] at he
  rw [Finset.sum_comm] at he
  simp only [hsum,← Finset.mul_sum] at he
  exact mul_ne_zero hc' hn he


/- A nonzero operator whose range is invariant for an irreducible
representation on a finite dimensional space is invertible. -/
omit [Fintype G] in
theorem full_range (hi : ρ.IsIrreducible) {U : End ℂ V} (hn : U ≠ 0)
    (hu : ∀ g, ∃ g', ρ g * U = U * ρ g') : Function.Bijective U := by
  let R : Subrepresentation ρ :=
    { toSubmodule := U.range
      apply_mem_toSubmodule := by
        rintro g _ ⟨x,rfl⟩
        obtain ⟨g',hg'⟩ := hu g
        exact ⟨ρ g' x,LinearMap.congr_fun hg'.symm x⟩ }
  have he : R ≠ ⊥ := fun h => hn (LinearMap.range_eq_bot.mp
    (congrArg Subrepresentation.toSubmodule h))
  have hs := LinearMap.range_eq_top.mp (show U.range = ⊤ from
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top R).resolve_left he))
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem char_of_intertwines {U : End ℂ V} (hu : Function.Bijective U)
    {g g' : G} (he : ρ g * U = U * ρ g') : ρ.character g' = ρ.character g := by
  let e := LinearEquiv.ofBijective U hu
  let D := e.symm.toLinearMap
  have h₁ : D * U = 1 := LinearMap.ext fun x => e.symm_apply_apply x
  have h₂ : U * D = 1 := LinearMap.ext fun x => e.apply_symm_apply x
  have ht := congrArg (fun X => LinearMap.trace ℂ V (D * X)) he
  rw [← mul_assoc D U,h₁,one_mul,LinearMap.trace_mul_comm,mul_assoc,h₂,mul_one] at ht
  exact ht.symm

end Lieb.Inertia
