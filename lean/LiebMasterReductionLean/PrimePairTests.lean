module
public import LiebMasterReductionLean.PrimePairAction

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

def FullOrderTwo (p : ℕ) : Prop :=
  ∀ d : Fin (p-1), 0 < d.val → ¬ 2 ^ d.val ≡ 1 [MOD p]

theorem full_order_examples :
    FullOrderTwo 5 ∧ FullOrderTwo 11 ∧ FullOrderTwo 13 ∧ FullOrderTwo 19 ∧
    FullOrderTwo 29 ∧ FullOrderTwo 37 := by
  unfold FullOrderTwo
  decide +kernel

theorem Minimal.primitive_full_order [Nonempty I] [DecidableEq I] (h : Minimal H)
    (hs : SignedBlocks) (ht : ∀ x y, ∃ g : H, g.val x = y) (hc : Fintype.card I = 2*p)
    (hb : 5 ≤ p) (hp : p.Prime) (hf : FullOrderTwo p) : IsPreprimitive H I := by
  by_contra hn
  obtain ⟨_,_,_,_,_,d,k,hl,hk,hd,hm,_⟩ := h.double_prime_action hs ht hc hb hp hn
  exact hf ⟨d,hd⟩ (show 0 < d by omega) hm

def SevenPairAction (H : Subgroup (Perm I)) : Prop :=
  ∃ (u : I ≃ Fin 7 × Fin 2) (p : H →* Perm (Fin 7)),
    (∀ g j, (u (g.val j)).1 = p g (u j).1) ∧
    IsPreprimitive p.range (Fin 7) ∧ ¬ alternatingGroup (Fin 7) ≤ p.range ∧
    Nat.card p.ker = 16

omit [Fintype I] in
theorem PrimePairAction.seven (h : PrimePairAction H 7) : SevenPairAction H := by
  obtain ⟨u,p,hu,ht,hg,d,k,hl,hk,hd,hm,he⟩ := h
  have hv : ∀ r : Fin 6, 7 < 2*(r.val+1) → 2^r.val ≡ 1 [MOD 7] → r.val = 3 := by decide
  have hd' : d = 3 := hv ⟨d,hd⟩ (show 7 < 2*(d+1) by omega) hm
  have hk' : k = 4 := by omega
  exact ⟨u,p,hu,ht,hg,by rw [he,hk']; decide⟩

def SevenPairTest : Prop :=
  ∀ H : Subgroup (Perm (Fin 14)), TransitiveLetters H → SevenPairAction H → Upper H

theorem upper_below_fifteen_iff (hb : SignedBlocks) :
    UpperBelow 15 ↔ PrimitiveTests 15 ∧ SevenPairTest := by
  constructor
  · intro h
    constructor
    · intro n _ H _ hn _ _ _
      exact h _ (by simpa using hn) H
    intro H _ _
    exact h _ (by simp) H
  rintro ⟨hp,hw⟩ I _ _ _ hc G
  change Upper G
  by_contra hf
  have hfail : ¬ Dominance := fun h => hf (fun V _ _ _ ρ hi A ha => (h I G V ρ hi A ha).2)
  obtain ⟨J,_,_,_,N,hm⟩ := minimal_failure hfail
  have hn : Fintype.card J < 15 := by
    by_contra! hh
    exact hf (hm.degree _ (hc.trans_le hh) G)
  obtain ⟨H,hH,_⟩ := hm.on_letters (Fintype.equivFin J).symm
  have ht : TransitiveLetters H := hH.transitive_below_fifteen hb (by simpa using hn)
  by_cases hpr : IsPreprimitive H (Fin (Fintype.card J))
  · exact hH.failure (hp _ _ hH.degree_ge_six hn hpr
      (fun h hs => hH.failure (upper_six_solvable ((Fintype.card_fin _).trans h) hs))
      (fun h => six_top_order ((Fintype.card_fin _).trans h) hpr))
  have he : Fintype.card J = 14 := by
    have := mt (hH.primitive_fourteen hb) hpr
    omega
  have ha := (hH.double_prime_action hb ht (b:=7) (by simp [he])
    (by decide) (by decide) hpr).seven
  have aux (n : ℕ) (K : Subgroup (Perm (Fin n))) (he : n = 14) (ht : TransitiveLetters K)
      (ha : SevenPairAction K) : Upper K := by
    subst n
    exact hw K ht ha
  exact hH.failure (aux _ H he ht ha)

end Lieb.Reduction
