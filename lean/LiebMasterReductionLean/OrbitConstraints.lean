module

public import LiebMasterReductionLean.UnsignedAll
public import LiebMasterReductionLean.VectorThree
public import LiebMasterReductionLean.LinkedRemoval
public import LiebMasterReductionLean.EdgeAll

/-!
# Orbit restrictions on a least counterexample

The two-pair inequality removes an invariant union of paired quartets even if
the action on the complement is coupled to it. For a general system of cells,
transport the top action along an arbitrary naming of the letters and bound
its moving terms using their individual support sizes.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {J : Type} [Fintype J] [DecidableEq J] {a b : ℕ}

/-- The complement can be empty. There is no upper bound on the number of quartets. -/
theorem Minimal.no_dihedral (h : Minimal H) (hb : 1 ≤ b)
    (e : (Fin b × Fin 4) ⊕ J ≃ I) {p : H →* Perm (Fin b × Fin 4)} {q : H →* Perm J}
    (he : ∀ (g : H) x, g.val (e x) = e (Equiv.sumCongr (p g) (q g) x))
    (hr : ∀ g : H, ∃ w : PairWords b, mapPairs w = p g) : False := by
  have : NeZero b := ⟨by omega⟩
  apply h.failure
  intro W _ _ _ σ _ A hp
  refine delete_parts h.degree e he σ hp (vector_dihedral (hp.submatrix _) ?_
    (unsigned_two_pair b hb _ (hp.submatrix _)).2.2.2)
  rintro ⟨_,g,rfl⟩
  exact hr g

/-- A failure forces the sum of the inverse motion budgets to exceed one. -/
theorem Minimal.motion_obstruction (h : Minimal H) (ha : 1 ≤ a)
    (e : Transfer.Letters a b J ≃ I) (p : H →* Perm (Fin b))
    (he : ∀ g : H, Transfer.Acts (e.symm.permCongr g.val) (p g))
    (hn : ∃ g, p g ≠ 1) :
    1 < ∑ g ∈ Motion.rest p.range,
      (Motion.budget a ((g.val.supportFinset.card + 1) / 3))⁻¹ := by
  have : Nonempty (Transfer.Letters a b J) := by
    obtain ⟨g,hg⟩ := hn
    have hb := Perm.two_le_card_supportFinset_of_ne_one hg
    have ht := (p g).supportFinset.card_le_univ
    rw [Fintype.card_fin] at ht
    exact ⟨Sum.inl (⟨0,by omega⟩,⟨0,by omega⟩)⟩
  obtain ⟨N,hN,r,hr⟩ := h.on_letters e
  let q := p.comp r.symm.toMonoidHom
  have hq : q.range = p.range := by
    ext σ
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨r.symm g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨r g,by simp [q]⟩
  have hact (g : N) : Transfer.Acts g.val (q g) := by
    obtain ⟨k,rfl⟩ := r.surjective g
    simpa only [hr, q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using he k
  have hne : ∃ g, q g ≠ 1 := by
    obtain ⟨g,hg⟩ := hn
    exact ⟨r g,by simpa [q] using hg⟩
  by_contra! hs
  apply Transfer.exclusion hN hact hne
  intro d X
  rw [hq]
  refine Motion.by_motion ha X (fun g => (g.val.supportFinset.card + 1) / 3) ?_ hs
  intro g hg
  have := Perm.two_le_card_supportFinset_of_ne_one (Motion.rest_ne hg)
  omega

/-- A minimal failure has at least four letters. -/
theorem Minimal.degree_ge_four [Nonempty I] (h : Minimal H) : 4 ≤ Fintype.card I := by
  by_contra! hs
  apply h.failure
  intro W _ _ _ σ _ A hp
  exact (dominance_three σ hp (by omega)).2

private theorem large_degree_budget (hb : 11 ≤ b) : b ≤ 2 ^ ((b + 1) / 3) := by
  have aux (k : ℕ) (hk : 4 ≤ k) : 3 * k + 1 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  exact le_trans (by omega) (aux ((b + 1) / 3) (by omega))

private theorem rest_cost (T : Subgroup (Perm (Fin b))) (k : ℕ) (hk : 1 ≤ k)
    (hc : Nat.card T ≤ 2 ^ k) :
    ∑ _g ∈ Motion.rest T, (Motion.budget 1 k)⁻¹ ≤ 1 := by
  rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one (Motion.budget_pos le_rfl hk)]
  rw [Motion.rest,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    Motion.budget,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [Nat.card_eq_fintype_card] at hc
  refine sub_le_sub ?_ le_rfl
  norm_num
  exact_mod_cast hc

/-- A semiregular action on a nonempty invariant set of at least eleven letters
is impossible, even when the action on the complement has a kernel. -/
theorem Minimal.no_large_semiregular (h : Minimal H) (hb : 11 ≤ b)
    (e : Fin b ⊕ J ≃ I) {p : H →* Perm (Fin b)} {q : H →* Perm J}
    (he : ∀ (g : H) x, g.val (e x) = e (Equiv.sumCongr (p g) (q g) x))
    (hf : ∀ g : H, p g ≠ 1 → ∀ i, p g i ≠ i) : False := by
  let i : Fin b := ⟨0,by omega⟩
  have hi : Function.Injective (fun g : p.range => g.val i) := by
    rintro ⟨_,g,rfl⟩ ⟨_,k,rfl⟩ hgi
    change p g i = p k i at hgi
    apply Subtype.ext
    change p g = p k
    by_contra hn
    have hh : p (k⁻¹ * g) ≠ 1 := by rw [map_mul,map_inv]; exact fun h => hn (inv_mul_eq_one.mp h).symm
    apply hf _ hh i
    rw [map_mul,map_inv,Perm.mul_apply,hgi]; simp
  have hc : Fintype.card p.range ≤ b :=
    (Fintype.card_le_of_injective _ hi).trans_eq (Fintype.card_fin b)
  have hn : ∃ g, p g ≠ 1 := by
    obtain ⟨g,hg⟩ := h.moved (e (Sum.inl i))
    exact ⟨g,fun hg' => hg (by rw [he,hg']; rfl)⟩
  let u := (Equiv.sumCongr (Equiv.prodUnique (Fin b) (Fin 1)) (Equiv.refl J)).trans e
  have ha (g : H) : Transfer.Acts (u.symm.permCongr g.val) (p g) := by
    refine ⟨1,q g,Perm.ext fun x => ?_⟩
    rw [Equiv.permCongr_apply,Equiv.symm_symm]
    apply u.symm_apply_eq.mpr
    cases x with
    | inl x => exact he g (.inl x.1)
    | inr j => exact he g (.inr j)
  apply (h.motion_obstruction (a := 1) le_rfl u p ha hn).not_ge
  let k := (b + 1) / 3
  have hk : 1 ≤ k := by unfold k; omega
  have hm (g : p.range) (hg : g ∈ Motion.rest p.range) : g.val.supportFinset.card = b := by
    obtain ⟨_,g,rfl⟩ := g
    have hu : (p g).supportFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun j => Perm.mem_supportFinset_iff.mpr
        (hf g (Motion.rest_ne hg) j)
    change (p g).supportFinset.card = b
    rw [hu,Finset.card_univ,Fintype.card_fin]
  calc
    _ = ∑ _g ∈ Motion.rest p.range, (Motion.budget 1 k)⁻¹ :=
      Finset.sum_congr rfl fun g hg => by rw [hm g hg]
    _ ≤ 1 := rest_cost p.range k hk (by
      rw [Nat.card_eq_fintype_card]
      exact hc.trans (large_degree_budget hb))

end Lieb.Reduction
