module

public import LiebMasterReductionLean.ParityDichotomy

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

variable {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)

include h in
theorem realize_pair (ha : 2 ≤ a)
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H) (i j : Fin b) :
    ∃ n, c.kernelSigns (Subgroup.inclusion h) n = pair i j := by
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  choose w hw using Perm.sign_surjective (Fin a)
  let τ : Word a b := fun r => w (pair i j r)
  let g := c.coordinates a (1,τ)
  have hp : c.project a g = 1 := c.project_apply _ _
  have ht : c.pattern g = pair i j := by
    funext k
    rw [show g = c.coordinates a (1,τ) by rfl,pattern_apply]
    exact hw _
  have hu : c.total a g = 1 := by rw [← pattern_total,ht,pair_total]
  let k : H := ⟨g.val,he g hp hu⟩
  exact ⟨⟨k,hp⟩,ht⟩

theorem movers (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h))) (ht : Movers c.top) :
    Movers ((c.top.comp (c.project a)).comp (Subgroup.inclusion h)) := by
  intro i j hij
  obtain ⟨k,g,hi,hk⟩ := ht i j hij
  obtain ⟨u,rfl⟩ := hs g
  exact ⟨k,u,hi,hk⟩

theorem parity_alternatives (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H) :
    H = c.liftGroup a ∨ ∃ ε : G →* ℤˣ, H = paritySubgroup (c.tieSign a ε) :=
  dichotomy h hs he

theorem tied_even (ε : G →* ℤˣ) {g : paritySubgroup (c.tieSign a ε)}
    (hg : c.tiedProjection a ε g = 1) : c.total a (parityInclusion (c.tieSign a ε) g) = 1 := by
  have he := tied_total g
  change c.project a (parityInclusion (c.tieSign a ε) g) = 1 at hg
  change c.total a (parityInclusion (c.tieSign a ε) g) *
    ε (c.project a (parityInclusion (c.tieSign a ε) g)) = 1 at he
  rwa [hg,map_one,mul_one] at he

end Components
end Lieb
