module

public import LiebMasterReductionLean.SmallBase

/-!
# Regular normal subgroups

Fixing the origin and a generating set of the regular group determines
the conjugation action and hence the permutation on every letter.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

theorem generators_by_index (G : Type) [Group G] [Finite G] {p : ℕ}
    (hp : 2 ≤ p) (hdvd : ∀ d, 2 ≤ d → d ∣ Nat.card G → p ≤ d) :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ p^S.card ≤ Nat.card G := by
  let C (S : Finset G) := Subgroup.closure (S : Set G)
  have hb (S : Finset G) : Nat.card (C S) ≤ Nat.card G :=
    Nat.card_le_card_of_injective _ (C S).subtype_injective
  let P (k : ℕ) := ∃ S : Finset G, S.card = k ∧ p^k ≤ Nat.card (C S)
  obtain ⟨S,hS,hc⟩ := Nat.findGreatest_spec (P := P) (n := Nat.card G)
    (Nat.zero_le _) (show P 0 from ⟨∅,rfl,by rw [pow_zero]; exact Nat.card_pos⟩)
  rw [← hS] at hc
  refine ⟨S,?_,hc.trans (hb S)⟩
  by_contra hn
  obtain ⟨g,hg⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hn)
  let T := insert g S
  have hlt : C S < C T := by
    refine lt_of_le_not_ge (Subgroup.closure_mono (by simp [T])) ?_
    exact fun h => hg.2 (h (Subgroup.subset_closure (by simp [T])))
  have hd : p ≤ (C S).relIndex (C T) := by
    refine hdvd _ ?_ ((Subgroup.relIndex_dvd_card _ _).trans (C T).card_subgroup_dvd_card)
    have h₀ : 0 < (C S).relIndex (C T) := Nat.card_pos
    have h₁ : (C S).relIndex (C T) ≠ 1 := mt Subgroup.relIndex_eq_one.mp hlt.not_ge
    omega
  have ht : T.card = S.card+1 := Finset.card_insert_of_notMem
    (fun h => hg.2 (Subgroup.subset_closure h))
  have hT : p^T.card ≤ Nat.card (C T) := by
    rw [ht,pow_succ',← Subgroup.relIndex_mul_card (C S) (C T),inf_eq_left.mpr hlt.le]
    exact Nat.mul_le_mul hd hc
  have hx := Nat.le_findGreatest (P := P) (n := Nat.card G)
    ((Nat.lt_two_pow_self (n := T.card)).le.trans ((Nat.pow_le_pow_left hp T.card).trans (hT.trans (hb T)))) (show P T.card from ⟨T,rfl,hT⟩)
  omega

theorem short_generators (G : Type) [Group G] [Finite G] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ 2^S.card ≤ Nat.card G :=
  generators_by_index _ le_rfl (fun _ hd _ => hd)

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

def RegularNormal (H : Subgroup (Perm I)) : Prop :=
  ∃ (N : Subgroup H) (_ : N.Normal) (i : I), Function.Bijective fun g : N => g.val.val i

omit [DecidableEq I] in
theorem regular_base_of_index (h : RegularNormal H) {p : ℕ}
    (hp : 2 ≤ p) (hdvd : ∀ d, 2 ≤ d → d ∣ Fintype.card I → p ≤ d) :
    ∃ (k : ℕ) (b : Fin (k+1) → I), Determines H b ∧ p^k ≤ Fintype.card I := by
  obtain ⟨N,hN,i,hi⟩ := h
  have hcard : Nat.card N = Fintype.card I :=
    (Nat.card_congr (Equiv.ofBijective _ hi)).trans Nat.card_eq_fintype_card
  obtain ⟨S,hs,hc⟩ := generators_by_index N hp (by rwa [hcard])
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v (k : Fin S.card) := (e k).val.val.val i
  let b : Fin (S.card+1) → I := Fin.cons i v
  refine ⟨S.card,b,?_,hc.trans_eq hcard⟩
  intro g h he
  let u := h⁻¹ * g
  have hf (k) : u.val (b k) = b k := by
    change h.val⁻¹ (g.val (b k)) = b k
    rw [show g.val (b k) = h.val (b k) from congrFun he k]
    exact h.val.symm_apply_apply _
  have hu : u.val i = i := hf 0
  let f := (MulAut.conjNormal u : MulAut N).toMonoidHom
  have ht : f = MonoidHom.id N := by
    apply MonoidHom.eq_of_eqOn_dense hs
    intro x hx
    obtain ⟨k,hk⟩ := e.surjective ⟨x,hx⟩
    have hv : b k.succ = x.val.val i := by simp [b,v,hk]
    have h₁ := hf k.succ
    rw [hv] at h₁
    apply hi.1
    change u.val (x.val.val (u.val⁻¹ i)) = x.val.val i
    rw [show u.val⁻¹ i = i from u.val.symm_apply_eq.mpr hu.symm]
    exact h₁
  apply (inv_mul_eq_one.mp (show h⁻¹ * g = 1 from ?_)).symm
  apply Subtype.ext
  apply Perm.ext
  intro j
  obtain ⟨x,rfl⟩ := hi.2 j
  have hx : u * x.val * u⁻¹ = x.val := congrArg Subtype.val (DFunLike.congr_fun ht x)
  have hx' : u * x.val = x.val * u := by rw [← mul_inv_eq_iff_eq_mul]; exact hx
  change (u * x.val).val i = x.val.val i
  rw [hx']
  change x.val.val (u.val i) = _
  rw [hu]

omit [DecidableEq I] in
theorem regular_base (h : RegularNormal H) :
    ∃ (k : ℕ) (b : Fin (k+1) → I), Determines H b ∧ 2^k ≤ Fintype.card I :=
  regular_base_of_index h le_rfl (fun _ hd _ => hd)

theorem regular_bound {d k : ℕ} (hk : 2^k ≤ d) (hd : 3*d < 16*(k+1)) : d ≤ 26 := by
  have h (m : ℕ) (hm : 5 ≤ m) : 16*(m+1) ≤ 3*2^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  by_cases hn : 5 ≤ k
  · exact (hd.not_ge ((h _ hn).trans (Nat.mul_le_mul_left 3 hk))).elim
  omega

theorem Minimal.regular_orbit_bound (h : Minimal H) (i : I)
    (hr : RegularNormal (orbitAction H i).range) : Fintype.card (orbit H i) ≤ 26 := by
  obtain ⟨k,b,hb,hk⟩ := regular_base hr
  exact regular_bound hk (h.large_orbit_base i hb)

end Lieb.Reduction
