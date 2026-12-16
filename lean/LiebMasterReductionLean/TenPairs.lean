module

public import LiebMasterReductionLean.FivePairOrder

/-! Under signed blocks a transitive least failure cannot have five pairs. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
open PairTransport
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)} {i : I}

omit [Fintype I] [DecidableEq I] in
theorem outside_trivial (ht : ∀ x y, ∃ g : H, g.val x = y) (i : I) :
    (outside H i).ker = ⊤ := by
  apply top_unique
  intro g _
  apply MonoidHom.mem_ker.mpr
  exact Perm.ext fun j => False.elim (j.property (mem_orbit_iff.mpr (ht i j.val)))

theorem Minimal.pair_nongiant (h : Minimal H) (hs : SignedBlocks)
    (ht : ∀ x y, ∃ g : H, g.val x = y)
    {b : ℕ} (hb : 5 ≤ b) {u : orbit H i ≃ Fin b × Fin 2} {p : H →* Perm (Fin b)}
    (hp : ∀ g k, (u (orbitAction H i g k)).1 = p g (u k).1) :
    ¬ alternatingGroup (Fin b) ≤ p.range := by
  intro ha
  apply h.no_pair_top hs hb hp
  unfold Covers
  rwa [outside_trivial ht,Subgroup.map_top]

theorem Minimal.no_five_pairs (h : Minimal H) (hs : SignedBlocks)
    (ht : ∀ x y, ∃ g : H, g.val x = y)
    {u : orbit H i ≃ Fin 5 × Fin 2} {p : H →* Perm (Fin 5)}
    (hp : ∀ g k, (u (orbitAction H i g k)).1 = p g (u k).1) : False := by
  have ht' := blocks_transitive hp
  have hd := order_five_top (T:=p.range) (fun j k => by
    obtain ⟨g,hg⟩ := ht' j k
    exact ⟨p.rangeRestrict g,hg⟩) (h.pair_nongiant hs ht le_rfl hp)
  obtain ⟨s,hsg,hinj,_,he⟩ := h.pair_obstruction hs le_rfl hp
  rw [outside_trivial ht] at he
  rcases five_code hsg ht' with hu|hl
  · have hi : Function.Injective (fun x : p.ker => s x.val 0) := by
      intro x y hxy
      have px := MonoidHom.mem_ker.mp x.property
      have py := MonoidHom.mem_ker.mp y.property
      have ho := hinj x.val y.val (px.trans py.symm) (funext fun j =>
        (hu _ (Subgroup.mem_top _) px j 0).trans
          (hxy.trans (hu _ (Subgroup.mem_top _) py 0 j)))
      apply Subtype.ext
      apply Subtype.ext
      exact Perm.ext fun j => congrArg Subtype.val
        (DFunLike.congr_fun ho (⟨j,mem_orbit_iff.mpr (ht i j)⟩ : orbit H i))
    have hk : Nat.card p.ker ∣ 2 := by
      have hl := Nat.card_le_card_of_injective _ hi
      rw [Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at hl
      have hpos := Nat.card_pos (α:=p.ker)
      rcases (show Nat.card p.ker = 1 ∨ Nat.card p.ker = 2 by omega) with h|h <;> rw [h]
      decide
    apply h.no_ten_small i
    · rw [Fintype.card_congr u,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    rw [← Subgroup.card_ker_mul_card_range p]
    exact Nat.mul_dvd_mul hk hd
  exact he fun v hv => hl (show v ∈ parity5.ker from MonoidHom.mem_ker.mpr hv)

theorem Minimal.ten_primitive (h : Minimal H) (hs : SignedBlocks)
    (ht : ∀ x y, ∃ g : H, g.val x = y) (hc : Fintype.card I = 10) :
    IsPreprimitive H I := by
  have : IsPretransitive H I := ⟨ht⟩
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let i := Classical.arbitrary I
  let e : I →ₑ[(orbitAction H i).rangeRestrict] (orbit H i) :=
    { toFun := fun j => ⟨j,mem_orbit_iff.mpr (ht i j)⟩
      map_smul' := fun _ _ => rfl }
  have he : Function.Bijective e :=
    ⟨fun _ _ h => congrArg Subtype.val h, fun j => ⟨j.val,rfl⟩⟩
  have hc' : Fintype.card (orbit H i) = 10 :=
    (Fintype.card_congr (Equiv.ofBijective e he)).symm.trans hc
  apply (isPreprimitive_congr (orbitAction H i).rangeRestrict_surjective he).mpr
  have : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  constructor
  intro B hB
  by_contra hn
  obtain ⟨ha,_,hm⟩ := block_bounds hB hn
  have hb := (h.all_blocks i B hB hn).1
  have := Nat.mul_le_mul_left B.ncard hb
  have := Nat.mul_le_mul_right (orbit (orbitAction H i).range B).ncard ha
  have ha' : B.ncard = 2 := by omega
  have hb' : (orbit (orbitAction H i).range B).ncard = 5 := by omega
  have hpart := (h.all_blocks i B hB hn).2
  rw [ha',hb'] at hpart
  obtain ⟨u,p,hp,_⟩ := hpart
  exact h.no_five_pairs hs ht hp

end Lieb.Reduction
