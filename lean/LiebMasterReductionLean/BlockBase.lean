module
public import LiebMasterReductionLean.PairLift

/-! A base in the induced action on one block gives a base of the same
relative size on the entire orbit. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)}

def DeterminesBlock (H : Subgroup (Perm I)) (B : Set I) {k : ℕ} (a : Fin k → B) :=
  ∀ g : H, g • B = B → (∀ j, g.val (a j).val = (a j).val) → ∀ x ∈ B, g.val x = x

theorem block_base [IsPretransitive H I] {B : Set I} (hB : IsBlock H B)
    {k : ℕ} (hk : 0 < k) {a : Fin k → B} (ha : DeterminesBlock H B a) :
    ∃ z : Fin (k*(orbit H B).ncard) → I, Determines H z := by
  let J := Fin (orbit H B).ncard
  let t := (Fintype.equivFinOfCardEq (show Fintype.card (orbit H B) = (orbit H B).ncard from
    Set.fintypeCard_eq_ncard _)).symm
  choose s hs using fun i => mem_orbit_iff.mp (t i).property
  let f (x : Fin k × J) : I := (s x.2).val (a x.1).val
  let e : Fin (k*(orbit H B).ncard) ≃ Fin k × J := finProdFinEquiv.symm
  refine ⟨f ∘ e,?_⟩
  intro x y he
  let g := y⁻¹ * x
  have fixed (i : J) (j : Fin k) : ((s i)⁻¹ * g * s i).val (a j).val = (a j).val := by
    have h := congrFun he (e.symm (j,i))
    change x.val (f (e (e.symm (j,i)))) = y.val (f (e (e.symm (j,i)))) at h
    rw [e.apply_symm_apply] at h
    change (s i).val⁻¹ (y.val⁻¹ (x.val (f (j,i)))) = _
    rw [h,show y.val⁻¹ (y.val (f (j,i))) = f (j,i) from y.val.symm_apply_apply _]
    exact (s i).val.symm_apply_apply _
  let j : Fin k := ⟨0,hk⟩
  have stab (i : J) : ((s i)⁻¹ * g * s i) • B = B := by
    have h : ((s i)⁻¹ * g * s i) • B = (1 : H) • B :=
      hB.smul_eq_smul_of_nonempty ⟨(a j).val,⟨_,(a j).property,fixed i j⟩,
        ⟨_,(a j).property,one_smul _ _⟩⟩
    rwa [one_smul] at h
  have hg : g = 1 := by
    apply Subtype.ext
    apply Perm.ext
    intro z
    obtain ⟨w,hw⟩ := exists_smul_eq H (a j).val z
    obtain ⟨i,hi⟩ := t.surjective ⟨w • B,mem_orbit_iff.mpr ⟨w,rfl⟩⟩
    have hz : z ∈ s i • B := by
      rw [hs,hi]
      exact ⟨_,(a j).property,hw⟩
    obtain ⟨v,hv,rfl⟩ := hz
    have eq := ha _ (stab i) (fixed i) v hv
    change (s i).val⁻¹ (g.val ((s i).val v)) = v at eq
    exact (s i).val.symm_apply_eq.mp eq
  exact (inv_mul_eq_one.mp hg).symm

variable [DecidableEq I]
theorem Minimal.block_base_bound (h : Minimal H) (i : I) {B : Set (orbit H i)}
    (hB : IsBlock (orbitAction H i).range B) {k : ℕ} (hk : 0 < k) {a : Fin k → B}
    (ha : DeterminesBlock (orbitAction H i).range B a) : B.ncard < 4*k := by
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  obtain ⟨_,hz⟩ := block_base hB hk ha
  have hc := hB.ncard_block_mul_ncard_orbit_eq (show B.Nonempty from
    ⟨_,(a ⟨0,hk⟩).property⟩)
  rw [Nat.card_eq_fintype_card] at hc
  have he := h.quarter_orbit_base i hz
  rw [← hc,← mul_assoc] at he
  exact lt_of_mul_lt_mul_right he (Nat.zero_le _)

end Lieb.Reduction
