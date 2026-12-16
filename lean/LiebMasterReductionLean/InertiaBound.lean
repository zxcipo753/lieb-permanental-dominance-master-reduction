module

public import LiebMasterReductionLean.InertiaTrace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
open Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem transport (u : H) (f : H → ℂ) (A : Matrix I I ℂ) :
    ∑ g : H, f (u⁻¹*g*u) * term A g.val =
      ∑ g : H, f g * term (A.submatrix u.val u.val) g.val := by
  rw [← Equiv.sum_comp (MulAut.conj u).toEquiv (fun g : H => f (u⁻¹*g*u) * term A g.val)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change f (u⁻¹*(u*g*u⁻¹)*u) * term A (u*g*u⁻¹).val = _
  rw [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  congr 1
  have he : u.val.symm.permCongr (u*g*u⁻¹).val = g.val := by
    ext i
    simp
  rw [← term_reindex A u.val (u*g*u⁻¹).val,he]

theorem recover (ρ : Representation ℂ H V) (hi : ρ.IsIrreducible) (P : End ℂ V)
    (A : Matrix I I ℂ) :
    (∑ u : H, ∑ g : H, LinearMap.trace ℂ V (P * ρ (u⁻¹*g*u)) * term A g.val) =
      ((Fintype.card H : ℂ) * LinearMap.trace ℂ V P) * immanant ρ.character A := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,average_character ρ hi,immanant,mul_assoc,← Finset.mul_sum]

/-- A system of imprimitivity gives descent even when the representation
on a single component is reducible. -/
theorem descend [Nonempty I] (hm : Minimal H) (ρ : Representation ℂ H V)
    (hi : ρ.IsIrreducible) {T : Subgroup H} (ht : T ≠ ⊤)
    (P : End ℂ V) (he : P*P = P) (hn : P ≠ 0)
    (hc : ∀ n : T, P * ρ n.val = ρ n.val * P)
    (hz : ∀ g : H, g ∉ T → P * ρ g * P = 0)
    {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    immanant ρ.character A ≤ A.permanent := by
  have ha (u : H) : ∑ g : H, LinearMap.trace ℂ V (P * ρ (u⁻¹*g*u)) * term A g.val ≤
      LinearMap.trace ℂ V P * A.permanent := by
    rw [transport u (fun g => LinearMap.trace ℂ V (P * ρ g))]
    exact (projected hm ht ρ P he hc hz (hp.submatrix u.val)).trans_eq
      (by rw [perm_reindex])
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun u _ => ha u
  rw [recover ρ hi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at hh
  have htr : 0 < LinearMap.trace ℂ V P := by
    rw [image_rank ρ P he T.subtype hc]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => hn (LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp h)))
  have hm' := mul_pos (Nat.cast_pos.mpr Fintype.card_pos : (0:ℂ) < Fintype.card H) htr
  exact (mul_le_mul_iff_right₀ hm').mp hh

end Inertia
end Lieb
