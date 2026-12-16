module

public import LiebMasterReductionLean.SolvableOrbit

/-!
# Abelian normal subgroups in quasiprimitive orbit images

The subgroup of elements killed by the least prime divisor of the orbit
size is characteristic in a regular abelian normal subgroup. It must
be transitive, so the regular subgroup has prime exponent.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

omit [Fintype I] [DecidableEq I] in
theorem transitive_normal (hq : IsQuasiPreprimitive H I)
    (N : Subgroup H) [N.Normal] (hn : N ≠ ⊥) : IsPretransitive N I := by
  apply hq.isPretransitive_of_normal
  intro he
  apply hn
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Perm.ext
  intro j
  have hj : j ∈ fixedPoints N I := he.symm ▸ Set.mem_univ _
  exact mem_fixedPoints.mp hj ⟨g,hg⟩

omit [DecidableEq I] in
theorem prime_exponent [Nontrivial I] (hq : IsQuasiPreprimitive H I)
    (N : Subgroup H) [N.Normal] (hn : N ≠ ⊥) (ha : IsMulCommutative N) :
    ∀ x : N, x ^ (Fintype.card I).minFac = 1 := by
  let p := (Fintype.card I).minFac
  have hp : Nat.Prime p := Nat.minFac_prime (ne_of_gt Fintype.one_lt_card)
  have : Fact p.Prime := ⟨hp⟩
  let i := Classical.arbitrary I
  have := transitive_normal hq N hn
  have hb := transitive_abelian_regular N ha i (fun j => exists_smul_eq N i j)
  have he : Nat.card N = Fintype.card I :=
    (Nat.card_congr (Equiv.ofBijective _ hb)).trans Nat.card_eq_fintype_card
  let K : Subgroup H :=
    { carrier := {x | x ∈ N ∧ x ^ p = 1}
      one_mem' := ⟨N.one_mem,one_pow _⟩
      inv_mem' := fun {x} hx => ⟨N.inv_mem hx.1,by rw [inv_pow,hx.2,inv_one]⟩
      mul_mem' := fun {x y} hx hy => ⟨N.mul_mem hx.1 hy.1,by
        have hc : Commute x y := congrArg Subtype.val (isMulCommutative_iff.mp ha
          ⟨x,hx.1⟩ ⟨y,hy.1⟩)
        rw [hc.mul_pow,hx.2,hy.2,one_mul]⟩ }
  have : K.Normal := ⟨fun x hx g =>
    ⟨Subgroup.Normal.conj_mem x hx.1 g,by
      change (MulAut.conj g x)^p = 1
      rw [← map_pow,hx.2,map_one]⟩⟩
  have hk : K ≠ ⊥ := by
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=N) p (by rw [he]; exact Nat.minFac_dvd _)
    have hx' : x.val ∈ K :=
      ⟨x.property,congrArg Subtype.val (show x^p = 1 from hx ▸ pow_orderOf_eq_one x)⟩
    intro he
    rw [he] at hx'
    rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.mp hx'),orderOf_one] at hx
    exact hp.ne_one hx.symm
  have := transitive_normal hq K hk
  intro x
  obtain ⟨y,hy⟩ := exists_smul_eq K i (x.val.val i)
  have he' : (⟨y.val,y.property.1⟩ : N) = x := hb.1 hy
  rw [← he']
  exact Subtype.ext y.property.2

def AffineDegree (d : ℕ) := d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 16

theorem affine_arithmetic {d p k m : ℕ} (hp : p.Prime) (hd : 4 ≤ d) (he : d = p^m)
    (hk : p^k ≤ d) (hl : 3*d < 16*(k+1)) : AffineDegree d := by
  have hk' : k ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hk.trans_eq he)
  have hu := regular_bound ((Nat.pow_le_pow_left hp.two_le k).trans hk) hl
  have hm : m < 5 := by
    by_contra! hh
    have h₁ := (Nat.pow_le_pow_left hp.two_le 5).trans
      (Nat.pow_le_pow_right hp.pos hh)
    omega
  unfold AffineDegree
  interval_cases m
  · simp at he; omega
  · rw [pow_one] at he
    have hp' := hp.two_le
    have h : p ≤ 10 := by omega
    interval_cases p <;> first | omega | exact False.elim ((by decide : ¬ Nat.Prime _) hp)
  · have h : p ≤ 3 := by
      by_contra! h
      have hh : 16 ≤ p^2 := Nat.pow_le_pow_left h 2
      omega
    have := hp.two_le
    interval_cases p <;> omega
  · have h : p ≤ 2 := by
      by_contra! h
      have hh : 27 ≤ p^3 := Nat.pow_le_pow_left h 3
      omega
    rw [le_antisymm h hp.two_le] at he
    omega
  · have h : p ≤ 2 := by
      by_contra! h
      have hh : 81 ≤ p^4 := Nat.pow_le_pow_left h 4
      omega
    rw [le_antisymm h hp.two_le] at he
    omega

theorem Minimal.affine_orbit (h : Minimal H) (i : I)
    (hq : IsQuasiPreprimitive (orbitAction H i).range (orbit H i))
    (N : Subgroup (orbitAction H i).range) [N.Normal] (hn : N ≠ ⊥)
    (ha : IsMulCommutative N) : AffineDegree (Fintype.card (orbit H i)) := by
  have hd := h.set_four _ ⟨i,mem_orbit_self i⟩ (orbit_invariant H i)
  have : Nontrivial (orbit H i) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let p := (Fintype.card (orbit H i)).minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have := transitive_normal hq N hn
  let j : orbit H i := ⟨i,mem_orbit_self i⟩
  have hb := transitive_abelian_regular N ha j (fun l => exists_smul_eq N j l)
  have hr : RegularNormal (orbitAction H i).range := ⟨N,inferInstance,j,hb⟩
  obtain ⟨k,b,hb',hk⟩ := regular_base_of_index hr hp.two_le (fun _ => Nat.minFac_le_of_dvd)
  have hg : IsPGroup p N := isPGroup_iff_pow_pow_eq_one.mpr fun x =>
    ⟨1,by rw [pow_one]; exact prime_exponent hq N hn ha x⟩
  obtain ⟨m,hm⟩ := hg.exists_card_eq
  have he : Nat.card N = Fintype.card (orbit H i) :=
    (Nat.card_congr (Equiv.ofBijective _ hb)).trans Nat.card_eq_fintype_card
  exact affine_arithmetic hp hd (he.symm.trans hm) hk (h.large_orbit_base i hb')

theorem Minimal.solvable_degrees (h : Minimal H) (i : I)
    (hq : IsQuasiPreprimitive (orbitAction H i).range (orbit H i))
    (hs : Group.IsSolvable (orbitAction H i).range) :
    AffineDegree (Fintype.card (orbit H i)) := by
  have : Nontrivial (orbitAction H i).range := by
    rcases subsingleton_or_nontrivial (orbitAction H i).range with h'|h'
    · exact (h.orbit_nonabelian i (isMulCommutative_iff.mpr fun _ _ => Subsingleton.elim _ _)).elim
    exact h'
  obtain ⟨N,_,hn,ha⟩ := last_derived hs
  exact h.affine_orbit i hq N hn ha

end Lieb.Reduction
