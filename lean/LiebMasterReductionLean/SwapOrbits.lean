module

public import LiebMasterReductionLean.SwapClasses
public import LiebMasterReductionLean.SmallBase

/-!
# Transpositions in a least failure

A swap class must fill the entire action, or there must be at least
five classes of size at least five in its orbit.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {a b : ℕ} {i : I} {u : orbit H i ≃ Fin b × Fin a} {p : H →* Perm (Fin b)}

omit [DecidableEq I] [Fintype I] in
theorem blocks_transitive [NeZero a]
    (hp : ∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1) (j k : Fin b) :
    ∃ g : H, p g j = k := by
  obtain ⟨⟨_,g,rfl⟩,hg⟩ := orbit_transitive H i (u.symm (j,0)) (u.symm (k,0))
  change orbitAction H i g _ = _ at hg
  have he := hp g (u.symm (j,0))
  rw [hg,u.apply_symm_apply,u.apply_symm_apply] at he
  exact ⟨g,he.symm⟩

theorem Minimal.no_short_orbit (h : Minimal H) [NeZero a]
    (hp : ∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1) (hb : 2 ≤ b)
    (hs : b ≤ 2 ∨ b ≤ 4 ∧ 5 ≤ a) : False := by
  let s := orbit H i
  let q := action H sᶜ (fun g k => not_congr (orbit_invariant H i g k))
  let e := (Equiv.sumCongr u.symm (Equiv.refl ↥sᶜ)).trans (Equiv.Set.sumCompl s)
  obtain ⟨N,hN,r,hr⟩ := h.on_letters e
  let t := p.comp r.symm.toMonoidHom
  have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  obtain ⟨j,k,hjk⟩ := exists_pair_ne (Fin b)
  obtain ⟨g,hg⟩ := blocks_transitive hp j k
  have hn : ∃ z, t z ≠ 1 := by
    refine ⟨r g,fun he => hjk ?_⟩
    simp [t] at he
    rw [← hg,he]; rfl
  have : Nonempty (Transfer.Letters a b ↥sᶜ) := ⟨Sum.inl (j,0)⟩
  refine Transfer.exclude_short hN ?_ hn (Nat.pos_of_ne_zero (NeZero.ne a)) hs
  intro z
  obtain ⟨v,rfl⟩ := r.surjective z
  obtain ⟨τ,hτ⟩ := shear (u.permCongr (orbitAction H i v)) (p v) (fun j k => by
    rw [Equiv.permCongr_apply,hp,u.apply_symm_apply])
  rw [hr,show t (r v) = p v by simp [t]]
  refine ⟨τ,q v,Perm.ext ?_⟩
  intro x
  rw [Equiv.permCongr_apply,Equiv.symm_symm]
  apply e.symm_apply_eq.mpr
  cases x with
  | inl z =>
    rw [← hτ]
    change v.val (u.symm z).val = (u.symm (u (orbitAction H i v (u.symm z)))).val
    rw [u.symm_apply_apply]
    rfl
  | inr z => rfl

theorem Minimal.no_small_swaps (h : Minimal H) (hs : SignedBlocks) [NeZero a] [NeZero b]
    (hp : ∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1)
    (hu : ∀ j k : orbit H i, (u j).1 = (u k).1 ↔ swap j.val k.val ∈ H)
    (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : 2 ≤ b) : False := by
  let s := orbit H i
  let q := action H sᶜ (fun g k => not_congr (orbit_invariant H i g k))
  let e := (Equiv.sumCongr u.symm (Equiv.refl ↥sᶜ)).trans (Equiv.Set.sumCompl s)
  refine h.no_supported_blocks hs ha hb e p q (blocks_transitive hp 0) ?_ ?_
  · intro g
    obtain ⟨τ,hτ⟩ := shear (u.permCongr (orbitAction H i g)) (p g) (fun j k => by
      rw [Equiv.permCongr_apply,hp,u.apply_symm_apply])
    refine ⟨τ,Perm.ext ?_⟩
    intro x
    rw [Equiv.permCongr_apply,Equiv.symm_symm]
    apply e.symm_apply_eq.mpr
    cases x with
    | inl z =>
      rw [← hτ]
      change g.val (u.symm z).val = (u.symm (u (orbitAction H i g (u.symm z)))).val
      rw [u.symm_apply_apply]
      rfl
    | inr z => rfl
  · intro τ _
    let v := sumCongr (prodShear (1 : Perm (Fin b)) τ) (1 : Perm ↥sᶜ)
    have hv : e.permCongr v ∈ H := by
      apply supported_swaps
      intro x
      obtain ⟨j,rfl⟩ := e.surjective x
      rw [permCongr_apply,e.symm_apply_apply]
      cases j with
      | inr z =>
        change swap (e (Sum.inr z)) (e (Sum.inr z)) ∈ H
        rw [swap_self]; exact H.one_mem
      | inl z =>
        apply (hu (u.symm (z.1,τ z.1 z.2)) (u.symm z)).mp
        rw [u.apply_symm_apply,u.apply_symm_apply]
    exact ⟨⟨_,hv⟩,e.permCongr.symm_apply_apply v⟩

theorem Minimal.swap_alternative (h : Minimal H) (hs : SignedBlocks) (i j : I)
    (hne : i ≠ j) (hh : swap i j ∈ H) :
    H = ⊤ ∨ ∃ (a b : ℕ) (u : orbit H i ≃ Fin b × Fin a), 5 ≤ a ∧ 5 ≤ b ∧
      ∀ x y, (u x).1 = (u y).1 ↔ swap x.val y.val ∈ H := by
  obtain ⟨a,b,u,p,ha,hb,hp,hu⟩ := swap_coordinates H i
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have ha' : 2 ≤ a := by
    by_contra! hlt
    have : Subsingleton (Fin a) := Fintype.card_le_one_iff_subsingleton.mp (by simp; omega)
    let x : orbit H i := ⟨i,mem_orbit_self i⟩
    let y : orbit H i := ⟨j,⟨⟨swap i j,hh⟩,swap_apply_left i j⟩⟩
    exact hne (congrArg Subtype.val (u.injective (Prod.ext ((hu x y).mpr hh) (Subsingleton.elim _ _))))
  rcases hb.eq_or_lt with hb|hb
  · have : Subsingleton (Fin b) := Fintype.card_le_one_iff_subsingleton.mp (by simp; omega)
    have hall (x y : orbit H i) : swap x.val y.val ∈ H :=
      (hu x y).mp (Subsingleton.elim _ _)
    have he (k : I) : k ∈ orbit H i := by
      by_contra hk
      obtain ⟨g,hg⟩ := h.proper_support ⟨i,mem_orbit_self i⟩ ⟨k,hk⟩ (orbit_invariant H i)
      let s := orbit H i
      let e := Equiv.Set.sumCompl s
      let v := sumCongr (orbitAction H i g) (1 : Perm ↥sᶜ)
      have hv : e.permCongr v ∈ H := by
        apply supported_swaps
        intro z
        obtain ⟨x,rfl⟩ := e.surjective z
        rw [permCongr_apply,e.symm_apply_apply]
        cases x with
        | inl x => exact hall _ x
        | inr x =>
          change swap x.val x.val ∈ H
          rw [swap_self]; exact H.one_mem
      have hv' (x) : e.permCongr v (e x) = e (v x) := by
        rw [permCongr_apply,e.symm_apply_apply]
      apply hg ⟨_,hv⟩
      · exact fun z hz => hv' (Sum.inr ⟨z,hz⟩)
      exact Perm.ext fun x => Subtype.ext (hv' (Sum.inl x))
    exact Or.inl (top_unique (fun g _ => supported_swaps g (fun z =>
      hall ⟨_,he (g z)⟩ ⟨_,he z⟩)))
  have ha₅ : 5 ≤ a := by
    by_contra! hlt
    exact h.no_small_swaps hs hp hu (by omega) hb
  have hb₅ : 5 ≤ b := by
    by_contra! hlt
    exact h.no_short_orbit hp hb (Or.inr ⟨by omega,ha₅⟩)
  exact Or.inr ⟨a,b,u,ha₅,hb₅,hu⟩

end Lieb.Reduction
