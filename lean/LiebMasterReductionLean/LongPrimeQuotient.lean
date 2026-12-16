module
public import LiebMasterReductionLean.PrimeTwoMore

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

/-- A proper noncyclic quotient of a primitive permutation group cannot have a
prime divisor strictly larger than half the degree and at least two below it. -/
theorem long_prime_quotient {Q : Type} [Group Q] (ht : IsPreprimitive H I)
    (hp : p.Prime) (hl : p+2 ≤ Nat.card I) (hu : Nat.card I < 2*p)
    (f : H →* Q) (hs : Function.Surjective f) (hq : ¬ IsCyclic Q)
    (hd : p ∣ Nat.card Q) : Function.Injective f := by
  generalize he : Nat.card I = n at hl hu
  induction n, hl using Nat.le_induction generalizing I with
  | base => exact prime_two_more ht hp he (by omega) hs hq hd
  | succ n hn ih =>
    have : Finite Q := Finite.of_surjective f hs
    by_contra hf
    have hk := transitive_normal (H:=H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hf)
    have dv : p ∣ Nat.card H := by
      rw [← Subgroup.card_ker_mul_card_of_surjective hs]
      exact dvd_mul_of_dvd_right hd _
    have hm := long_prime_step ht hp (by omega) (by omega) dv
    apply long_prime_not_regular (N:=f.ker) hp (by omega) (by omega) dv
    apply free_normal hk
    intro i x hx hi
    obtain ⟨ht',q,hs',he'⟩ := point_descent hm hs hk i
    let J := ofStabilizer H i
    let L := toPermHom (stabilizer H i) J
    let a : stabilizer H i := ⟨x,mem_stabilizer_iff.mpr hi⟩
    have hc : Nat.card J = n := by rw [nat_card_ofStabilizer_eq,he]; omega
    have hq' : Function.Injective q := ih ht' q hs' hc (by omega)
    have hz : L a = 1 := congrArg Subtype.val (hq' ((he' a).trans (hx.trans (map_one q).symm)))
    apply Subtype.ext
    apply Perm.ext
    intro j
    by_cases h : j = i
    · subst j; exact hi
    exact congrArg Subtype.val (DFunLike.congr_fun hz (⟨j,h⟩ : J))

end Lieb.Reduction
