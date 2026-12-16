module
public import LiebMasterReductionLean.BaseHalf

/-! Minimum determining coordinates of a binary subgroup are freely assignable. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction.Half
open SignCode PairTransport
variable {b : ℕ}

def Reads (C : Subgroup (Bits b)) (D : Finset (Fin b)) :=
  ∀ v ∈ C, (∀ i ∈ D, v i = 1) → v = 1

theorem information (C : Subgroup (Bits b)) :
    ∃ D, Reads C D ∧ 2^D.card ≤ Nat.card C := by
  let S := Finset.univ.filter (Reads C)
  have hu : Finset.univ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v _ h =>
    funext fun i => h i (Finset.mem_univ _)⟩
  obtain ⟨D,hD,hm⟩ := Finset.exists_min_image S Finset.card ⟨_,hu⟩
  have hd := (Finset.mem_filter.mp hD).2
  refine ⟨D,hd,?_⟩
  have lift (i : ↥D) : ∃ w : C, w.val i ≠ 1 ∧ ∀ j : ↥D, j ≠ i → w.val j = 1 := by
    have hx : ¬ Reads C (D.erase i.val) := by
      intro he
      exact (Finset.card_erase_lt_of_mem i.property).not_ge
        (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    unfold Reads at hx
    push Not at hx
    obtain ⟨v,hv,hfix,hne⟩ := hx
    refine ⟨⟨v,hv⟩,?_,fun j hj => hfix _ (Finset.mem_erase.mpr
      ⟨fun e => hj (Subtype.ext e),j.property⟩)⟩
    intro h
    apply hne
    apply hd v hv
    intro j hj
    by_cases e : j = i.val
    · subst j
      exact h
    exact hfix _ (Finset.mem_erase.mpr ⟨e,hj⟩)
  choose w hw using lift
  let f : C → (↥D → ℤˣ) := fun v j => v.val j
  have hs : Function.Surjective f := by
    intro v
    let t (i : ↥D) : C := if v i = 1 then 1 else w i
    refine ⟨∏ i, t i,?_⟩
    funext j
    change (C.subtype (∏ i, t i)) j = v j
    rw [map_prod,Finset.prod_apply,Finset.prod_eq_single j]
    · by_cases e : v j = 1
      · simp [t,e]
      rw [show t j = w j by simp [t,e]]
      exact ((Int.units_eq_one_or _).resolve_left (hw j).1).trans
        ((Int.units_eq_one_or _).resolve_left e).symm
    · intro i _ h
      unfold t
      split
      · rfl
      exact (hw i).2 j h.symm
    simp
  have hc := Nat.card_le_card_of_surjective _ hs
  rwa [Nat.card_eq_fintype_card (α := ↥D → ℤˣ),Fintype.card_fun,
    Fintype.card_units_int,Fintype.card_coe] at hc

variable {G : Type} [Group G] {p : G →* Perm (Fin b)} {s : G → Bits b}

theorem separate (hs : Signs p s) (ht : IsPreprimitive p.range (Fin b))
    (hn : ¬ Uniform p s ⊤) {i j : Fin b}
    (he : ∀ v ∈ code p s hs ⊤, v i = v j) : i = j := by
  let C := code p s hs ⊤
  let col (i : Fin b) : C → ℤˣ := fun v => v.val i
  have act (x : p.range) (k l : Fin b) (h : col k = col l) : col (x • k) = col (x • l) := by
    obtain ⟨_,g,rfl⟩ := x
    funext v
    obtain ⟨w,hw,hw'⟩ := shuffle hs v.property (Subgroup.mem_top g⁻¹)
    have e := congrFun h ⟨w,hw⟩
    have hv (a : Fin b) : w a = v.val (p g a) := by
      simpa only [map_inv,show (p g)⁻¹ (p g a) = a from (p g).symm_apply_apply _] using hw' (p g a)
    exact (hv k).symm.trans (e.trans (hv l))
  let B (k : Fin b) := {l | col k = col l}
  have hb (x : p.range) (k : Fin b) : x • B k = B (x • k) := by
    ext l
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact act x _ _ ha
    intro h
    refine ⟨x⁻¹ • l,?_,smul_inv_smul x l⟩
    change col k = col (x⁻¹ • l)
    simpa only [inv_smul_smul] using act x⁻¹ _ _ (show col (x • k) = col l from h)
  have hi : IsBlock p.range (B i) := by
    rw [isBlock_iff_smul_eq_smul_of_nonempty]
    intro x y
    rw [hb,hb]
    rintro ⟨a,ha,ha'⟩
    have e : col (x • i) = col (y • i) := Eq.trans ha (Eq.symm ha')
    simp only [B,e]
  rcases ht.isTrivialBlock_of_isBlock hi with h|h
  · exact h (show i ∈ B i from rfl) (show j ∈ B i from funext fun v => he _ v.property)
  exfalso
  apply hn
  intro g hg pg k l
  have e (a : Fin b) : col i = col a := show a ∈ B i from h.symm ▸ Set.mem_univ _
  exact congrFun ((e k).symm.trans (e l)) ⟨s g,g,hg,pg,rfl⟩

end Lieb.Reduction.Half
