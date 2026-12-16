module

public import LiebMasterReductionLean.MasterCases
public import LiebMasterReductionLean.SixBase

/-! Below fourteen, separate primitive actions from the double covers
on twelve letters. Below twelve, the primitive test suffices. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction

def PrimitiveTests (d : ℕ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n → n < d →
    IsPreprimitive H (Fin n) → (n = 6 → ¬ Group.IsSolvable H) →
    (n = 6 → ¬ alternatingGroup (Fin n) ≤ H → Nat.card H = 60 ∨ Nat.card H = 120) →
    Upper H

def DoubleCoverTest : Prop :=
  ∀ H : Subgroup (Perm (Fin 12)), TransitiveLetters H → SixPairCover H → Upper H

theorem upper_pair_cutoff (hb : SignedBlocks) {d : ℕ} (hd : d ≤ 14) :
    UpperBelow d ↔ PrimitiveTests d ∧ (12 < d → DoubleCoverTest) := by
  constructor
  · intro h
    constructor
    · intro n _ H _ hn _ _ _
      exact h _ (by simpa using hn) H
    intro hn H _ _
    exact h _ (by simpa using hn) H
  rintro ⟨hp,hw⟩ I _ _ _ hc G
  change Upper G
  by_contra hf
  have hfail : ¬ Dominance := fun h => hf (fun V _ _ _ ρ hi A ha => (h I G V ρ hi A ha).2)
  obtain ⟨J,_,_,_,N,hm⟩ := minimal_failure hfail
  have hn : Fintype.card J < d := by
    by_contra! hh
    exact hf (hm.degree _ (hc.trans_le hh) G)
  obtain ⟨H,hH,_⟩ := hm.on_letters (Fintype.equivFin J).symm
  obtain ⟨ht,_⟩ := (hH.cases_fin hb).resolve_right (fun h => (hn.trans_le hd).not_ge h.size)
  by_cases hpr : IsPreprimitive H (Fin (Fintype.card J))
  · exact hH.failure (hp _ _ hH.degree_ge_six hn hpr
      (fun h hs => hH.failure (upper_six_solvable ((Fintype.card_fin _).trans h) hs))
      (fun h => six_top_order ((Fintype.card_fin _).trans h) hpr))
  obtain ⟨h12,ha⟩ := hH.small_pair_cover hb ht (by simpa using hn.trans_le hd) hpr
  rw [Fintype.card_fin] at h12
  have aux (n : ℕ) (K : Subgroup (Perm (Fin n))) (he : n = 12) (ht : TransitiveLetters K)
      (ha : SixPairCover K) : Upper K := by
    subst n
    exact hw (by omega) K ht ha
  exact hH.failure (aux _ H h12 ht ha)

theorem upper_below_twelve_iff (hb : SignedBlocks) :
    UpperBelow 12 ↔ PrimitiveTests 12 := by
  simpa using upper_pair_cutoff hb (d:=12) (by decide)

theorem upper_below_fourteen_covers (hb : SignedBlocks) :
    UpperBelow 14 ↔ PrimitiveTests 14 ∧ DoubleCoverTest := by
  simpa using upper_pair_cutoff hb (d:=14) le_rfl

end Lieb.Reduction
