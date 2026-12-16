module

public import LiebMasterReductionLean.BlockLabel
public import LiebMasterReductionLean.VectorProperty
public import LiebMasterReductionLean.VectorThree
public import LiebMasterReductionLean.SolvableFrameInductionClosure

@[expose] public section
noncomputable section
open Equiv MulAction Matrix LiebSolvable
open scoped Classical Pointwise ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem small_top {a b : ℕ} (hb : 2 ≤ b) (hb' : b ≤ 4) (hle : b ≤ a + 1)
    (L : Subgroup (Perm (Fin a))) (hL : HasPropertyP L) :
    HasPropertyP (wreathSubgroup L b) := by
  interval_cases b
  · exact hasPropertyP_wreath_S2 (by omega) L hL
  · exact hasPropertyP_wreath_S3 (by omega) L hL
  · exact hasPropertyP_wreath_S4 (by omega) L hL

theorem vector_block [IsPretransitive H I] {B : Set I} (hB : IsBlock H B)
    (hn : B.Nonempty) {a b : ℕ} (ha : B.ncard = a) (hb : (orbit H B).ncard = b)
    (hL : HasPropertyP (⊤ : Subgroup (Perm (Fin a))))
    (hl : 2 ≤ b) (hu : b ≤ 4) (hle : b ≤ a + 1)
    {A : Matrix I I ℂ} (hp : A.PosSemidef) : VectorAt H A := by
  obtain ⟨e,he⟩ := block_label hB hn ha hb
  refine vector_of_property e ?_ (small_top hl hu hle _ hL) hp
  intro g
  obtain ⟨σ,τ,hg⟩ := he g
  exact ⟨σ,fun i => ⟨τ i,Subgroup.mem_top _⟩,fun i j => DFunLike.congr_fun hg (i,j)⟩

omit [DecidableEq I] in
theorem block_bounds [IsPretransitive H I] {B : Set I} (hB : IsBlock H B)
    (hnt : ¬ IsTrivialBlock B) :
    2 ≤ B.ncard ∧ 2 ≤ (orbit H B).ncard ∧
      B.ncard * (orbit H B).ncard = Fintype.card I := by
  have ht : B.Nontrivial := Set.not_subsingleton_iff.mp (fun h => hnt (.inl h))
  have ha := Set.one_lt_ncard_iff_nontrivial.mpr ht
  have hc := hB.ncard_block_mul_ncard_orbit_eq ht.nonempty
  refine ⟨ha,?_,hc.trans Nat.card_eq_fintype_card⟩
  by_contra! hb
  exact hnt (.inr (hB.eq_univ_of_card_lt (hc ▸ show B.ncard * (orbit H B).ncard <
    B.ncard * 2 from Nat.mul_lt_mul_of_pos_left hb (by omega))))

theorem vector_imprimitive_six [IsPretransitive H I] (hc : Fintype.card I = 6)
    (ht : ¬ IsPreprimitive H I) {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    VectorAt H A := by
  by_contra hn
  apply ht
  constructor
  intro B hB
  by_contra hnt
  obtain ⟨ha,hb,hm⟩ := block_bounds hB hnt
  rw [hc] at hm
  have h1 := Nat.mul_le_mul_left B.ncard hb
  have h2 := Nat.mul_le_mul_right (orbit H B).ncard ha
  have h3 : B.ncard ≤ 3 := by omega
  have he : B.Nonempty := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  apply hn
  refine vector_block hB he rfl rfl ?_ hb (by omega) (by omega) hp
  intro C hC
  exact (vectorAt_iff_gram _ _).mp (vector_three hC _ (by simpa using h3))

end Lieb.Reduction
