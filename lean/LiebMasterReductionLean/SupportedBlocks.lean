module

public import LiebMasterReductionLean.TransitiveBlocks

/-!
# Passing from an orbit partition to the simultaneous permutation image
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {a b : ℕ} [NeZero a] [NeZero b] {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

def togetherHom (p : H →* Perm (Fin b)) (q : H →* Perm J) : H →* Perm (Fin b ⊕ J) where
  toFun g := sumCongr (p g) (q g)
  map_one' := by rw [map_one,map_one]; exact Perm.ext fun x => by cases x <;> rfl
  map_mul' := by intro g h; rw [map_mul,map_mul]; exact Perm.ext fun x => by cases x <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [NeZero b] in
theorem component_image (p : H →* Perm (Fin b)) (q : H →* Perm J) :
    ∃ c : Components (togetherHom p q).range, ∀ g : H,
      c.top ((togetherHom p q).rangeRestrict g) = p g ∧
      c.side ((togetherHom p q).rangeRestrict g) = q g := by
  let r := (togetherHom p q).rangeRestrict
  have hr := (togetherHom p q).rangeRestrict_surjective
  have hp : r.ker ≤ p.ker := by
    intro g hg
    have he := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
    exact MonoidHom.mem_ker.mpr (Perm.ext fun i => Sum.inl_injective (β := J)
      (DFunLike.congr_fun he (Sum.inl i)))
  have hq : r.ker ≤ q.ker := by
    intro g hg
    have he := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
    exact MonoidHom.mem_ker.mpr (Perm.ext fun i => Sum.inr_injective (α := Fin b)
      (DFunLike.congr_fun he (Sum.inr i)))
  let t := MonoidHom.liftOfSurjective r hr ⟨p,hp⟩
  let s := MonoidHom.liftOfSurjective r hr ⟨q,hq⟩
  have ht : t.comp r = p := MonoidHom.liftOfRightInverse_comp ..
  have hs : s.comp r = q := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨⟨t,s,?_⟩,fun g => ⟨DFunLike.congr_fun ht g,DFunLike.congr_fun hs g⟩⟩
  intro u
  obtain ⟨g,rfl⟩ := hr u
  rw [← MonoidHom.comp_apply,← MonoidHom.comp_apply,ht,hs]
  rfl

theorem Minimal.no_supported_blocks (hm : Minimal H) (hb : SignedBlocks)
    (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb' : 2 ≤ b) (e : (Fin b × Fin a) ⊕ J ≃ I)
    (p : H →* Perm (Fin b)) (q : H →* Perm J)
    (ht : ∀ j, ∃ g, p g 0 = j)
    (he : ∀ g, ∃ τ : Word a b, e.symm.permCongr g.val = sumCongr (prodShear (p g) τ) (q g))
    (hk : ∀ τ : Word a b, (∏ i, Perm.sign (τ i)) = 1 →
      ∃ g : H, e.symm.permCongr g.val = sumCongr (prodShear 1 τ) 1) : False := by
  obtain ⟨N,hN,r,hr⟩ := hm.on_letters e
  obtain ⟨c,hc⟩ := component_image p q
  let f := (togetherHom p q).rangeRestrict
  have ht' (j : Fin b) : ∃ g, c.top g 0 = j := by
    obtain ⟨g,hg⟩ := ht j
    exact ⟨f g,by rw [show c.top (f g) = p g from (hc g).1,hg]⟩
  have hh (g : H) : ∃ τ : Word a b, (r g).val = (c.coordinates a (f g,τ)).val := by
    obtain ⟨τ,hτ⟩ := he g
    refine ⟨τ,?_⟩
    change _ = sumCongr (prodShear (c.top (f g)) τ) (c.side (f g))
    rw [hr,hτ,show c.top (f g) = p g from (hc g).1,show c.side (f g) = q g from (hc g).2]
  have h : N ≤ c.liftGroup a := by
    intro g hg
    obtain ⟨x,hx⟩ := r.surjective ⟨g,hg⟩
    obtain ⟨τ,hτ⟩ := hh x
    rw [hx] at hτ
    exact ⟨f x,τ,hτ⟩
  refine c.exclude_transitive h hb hN hb' ?_ ?_ ht' ha
  · intro y
    obtain ⟨g,rfl⟩ := (togetherHom p q).rangeRestrict_surjective y
    obtain ⟨τ,hτ⟩ := hh g
    exact ⟨r g,by rw [MonoidHom.comp_apply,show Subgroup.inclusion h (r g) =
      c.coordinates a (f g,τ) from Subtype.ext hτ,c.project_apply]⟩
  · intro k hk' hsign
    obtain ⟨⟨g,τ⟩,rfl⟩ := (c.coordinates a).surjective k
    rw [c.project_apply] at hk'
    subst g
    rw [c.total_apply] at hsign
    obtain ⟨u,hu⟩ := hk τ hsign
    change sumCongr (prodShear (c.top 1) τ) (c.side 1) ∈ N
    rw [map_one,map_one,← hu,← hr]
    exact (r u).property

end Lieb.Reduction
