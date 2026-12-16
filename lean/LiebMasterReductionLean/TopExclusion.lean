module

public import LiebMasterReductionLean.ShortTops

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Transfer
open Reduction
variable {a b d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  {H N : Subgroup (Perm (Letters a b J))}
  [Nonempty (Letters a b J)] {p : H →* Perm (Fin b)}

/-- Eliminate the orbit on its actual set of top permutations. Only the
strict order decrease is used for the residual trace comparison. -/
theorem exclusion (h : Minimal H) (ha : ∀ g : H, Acts g.val (p g)) (hn : ∃ g, p g ≠ 1)
    (ht : ∀ d (X : Lists d a b), amount X p.range ≤ (Xᴴ * X).permanent.re) :
    False := by
  have hh := h.order (base_strict hn)
  apply h.failure
  intro W _ _ _ σ _ C hp
  obtain ⟨d,X,he⟩ := factor (show (orbitGram C).PosSemidef from hp.submatrix _)
  exact apply_top σ p hh ha hp X he.symm (ht d X)

theorem card_range (T : Subgroup (Perm (Fin b))) {n : ℕ} (h : Nat.card T ≤ n) :
    Fintype.card T ≤ n := by simpa only [Nat.card_eq_fintype_card] using h

theorem exclude_motion (h : Minimal H) (ha : ∀ g : H, Acts g.val (p g)) (hn : ∃ g, p g ≠ 1)
    (hs : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k)
    (hm : ∀ g : H, p g ≠ 1 → 3*k ≤ (p g).supportFinset.card+1)
    (hc : Nat.card p.range ≤ (1+a)^k) : False := by
  refine exclusion h ha hn (fun _ X => Motion.of_minimum hs hk ?_ ?_ X)
  · rintro ⟨_,g,rfl⟩ hg
    exact hm g hg
  · exact card_range _ hc

theorem exclude_short (h : Minimal H) (ha : ∀ g : H, Acts g.val (p g)) (hn : ∃ g, p g ≠ 1)
    (hs : 1 ≤ a) (hb : b ≤ 2 ∨ (b ≤ 4 ∧ 5 ≤ a)) : False :=
  exclusion h ha hn (fun _ => Motion.short hs hb p.range)

theorem necessary_order (h : Minimal H) (ha : ∀ g : H, Acts g.val (p g)) (hn : ∃ g, p g ≠ 1)
    (hs : 1 ≤ a) : 1+a < Nat.card p.range := by
  by_contra! he
  refine exclude_motion h ha hn hs (k:=1) le_rfl ?_ (by simpa using he)
  intro g hg
  have ht := Perm.two_le_card_supportFinset_of_ne_one hg
  omega

end Transfer
end Lieb
