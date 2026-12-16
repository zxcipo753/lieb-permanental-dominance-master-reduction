module

public import LiebMasterReductionLean.SixKernel

/-! A kernel of order two acts freely. Any three letters in distinct
pairs then form a base, so the remaining base size is exactly three. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {u : I ≃ Fin 6 × Fin 2} {p : H →* Perm (Fin 6)}

theorem two_free (ht : ∀ x y, ∃ g : H, g.val x = y) (hk : Nat.card p.ker = 2)
    {g : H} (hg : p g = 1) {i : I} (hi : g.val i = i) : g = 1 := by
  by_contra hn
  let a : p.ker := ⟨g,MonoidHom.mem_ker.mpr hg⟩
  have ha : a ≠ 1 := fun h => hn (congrArg Subtype.val h)
  have hu : ({a,1} : Finset p.ker) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card,hk]
    simp [ha]
  apply hn
  apply Subtype.ext
  apply Perm.ext
  intro j
  obtain ⟨x,rfl⟩ := ht i j
  let b : p.ker := ⟨x⁻¹ * g * x,MonoidHom.mem_ker.mpr (by simp [hg])⟩
  have hb : b ∈ ({a,1} : Finset p.ker) := hu.symm ▸ Finset.mem_univ b
  rw [Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with he|he
  · have he' : x⁻¹ * g * x = g := congrArg Subtype.val he
    have hc : g * x = x * g := by rw [mul_assoc,inv_mul_eq_iff_eq_mul] at he'; exact he'
    change (g * x).val i = x.val i
    rw [hc,Subgroup.coe_mul,Perm.mul_apply,hi]
  have he' : x⁻¹ * g * x = 1 := congrArg Subtype.val he
  rw [mul_assoc,inv_mul_eq_one] at he'
  exact (hn (mul_right_cancel (show g * x = 1 * x by rw [one_mul]; exact he'.symm))).elim

theorem six_base (ht : ∀ x y, ∃ g : H, g.val x = y)
    (hp : ∀ g j, (u (g.val j)).1 = p g (u j).1)
    (hpr : IsPreprimitive p.range (Fin 6)) (ha : ¬ alternatingGroup (Fin 6) ≤ p.range)
    (hk : Nat.card p.ker = 2) (b : Fin 3 → I)
    (hb : Function.Injective fun i => (u (b i)).1) : Determines H b := by
  intro x y hxy
  let g := y⁻¹ * x
  have hf (i : Fin 3) : g.val (b i) = b i := by
    change y.val⁻¹ (x.val (b i)) = b i
    rw [show x.val (b i) = y.val (b i) from congrFun hxy i]
    exact y.val.symm_apply_apply _
  have he : p g = 1 := by
    by_contra hn
    have hl := six_motion hpr ha ⟨g,rfl⟩ hn
    have hs : Finset.univ.image (fun i => (u (b i)).1) ⊆ (p g).supportFinsetᶜ := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_compl,Perm.mem_supportFinset_iff,not_not,← hp,hf]
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hb,Finset.card_univ,Fintype.card_fin,
      Finset.card_compl,Fintype.card_fin] at hc
    omega
  exact (inv_mul_eq_one.mp (show y⁻¹ * x = 1 from two_free ht hk he (hf 0))).symm

def SixPairCover (H : Subgroup (Perm I)) : Prop :=
  ∃ (u : I ≃ Fin 6 × Fin 2) (p : H →* Perm (Fin 6)),
    (∀ g j, (u (g.val j)).1 = p g (u j).1) ∧
    IsPreprimitive p.range (Fin 6) ∧ ¬ alternatingGroup (Fin 6) ≤ p.range ∧
    (Nat.card p.range = 60 ∨ Nat.card p.range = 120) ∧ Nat.card p.ker = 2 ∧
    (Nat.card H = 120 ∨ Nat.card H = 240) ∧
    (∀ b : Fin 3 → I, (Function.Injective fun i => (u (b i)).1) → Determines H b) ∧
    (∀ b : Fin 2 → I, ¬ Determines H b)

theorem Minimal.small_pair_cover [Nonempty I] (h : Minimal H) (hs : SignedBlocks)
    (ht : ∀ x y, ∃ g : H, g.val x = y) (hc : Fintype.card I < 14)
    (hn : ¬ IsPreprimitive H I) : Fintype.card I = 12 ∧ SixPairCover H := by
  obtain ⟨hd,u,p,hp,hpr,ha,ho,hk,_⟩ := h.small_pair_action hs ht hc hn
  have he := h.six_kernel ht hp hpr ha hk
  refine ⟨hd,u,p,hp,hpr,ha,ho,he,?_,six_base ht hp hpr ha he,?_⟩
  · rw [← Subgroup.card_ker_mul_card_range p,he]
    omega
  intro b hb
  have := h.large_base ht hb
  omega

end Lieb.Reduction
