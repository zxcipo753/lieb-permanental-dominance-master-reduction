module
public import LiebMasterReductionLean.PrimePairTests

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

omit [Fintype I] in
theorem regular_of_commuting (ht : IsPreprimitive H I) (i : I) (hn : ¬ NoCommutingNormals H) :
    RegularNormal H := by
  unfold NoCommutingNormals at hn
  push Not at hn
  obtain ⟨A,B,hA,hB,hc,ha,hb⟩ := hn
  have := transitive_normal (H:=H) inferInstance A ha
  have := transitive_normal (H:=H) inferInstance B hb
  refine ⟨A,hA,i,?_,fun j => exists_smul_eq A i j⟩
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply Perm.ext
  intro j
  obtain ⟨b,rfl⟩ := exists_smul_eq B i j
  change (x.val*b.val).val i = (y.val*b.val).val i
  rw [(hc _ x.property _ b.property).eq,(hc _ y.property _ b.property).eq]
  exact congrArg b.val.val he

theorem prime_no_commuting [DecidableEq I] [IsPretransitive H I] (i : I)
    (hp : (Nat.card I).Prime) (hl : 8 < Fintype.card I)
    (hb : ∀ k (b : Fin k → I), Determines H b → Fintype.card I < 4*k) :
    NoCommutingNormals H := by
  by_contra hn
  have hr := regular_of_commuting (IsPreprimitive.of_prime_card hp) i hn
  rw [Nat.card_eq_fintype_card] at hp
  obtain ⟨k,b,hd,hk⟩ := regular_base_of_index hr hp.two_le (by
    intro m hm h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega)
  have := hb _ b hd
  have h2 := Nat.pow_le_pow_right hp.pos (show 2 ≤ k by omega)
  rw [sq] at h2
  exact (Nat.mul_lt_mul_of_pos_left (by omega : 1 < Fintype.card I) hp.pos).not_ge
    (by simpa using h2.trans hk)

end Lieb.Reduction
