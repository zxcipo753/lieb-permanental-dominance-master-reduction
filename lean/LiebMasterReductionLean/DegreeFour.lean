module

public import LiebMasterReductionLean.GiantLines
public import LiebMasterReductionLean.CellShifts

/-!
# Four letters

Transitivity and the exclusion of 2-groups leave A₄ and S₄. In either
case the normal translations are killed. On S₄ the reflection then
kills the rotations. This leaves only the linear character bounds.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Module MulAction
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {n : ℕ} {H : Subgroup (Perm (Fin n))}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ H V} {A : Square n}

theorem no_commuting_giant
    (hn : 4 ≤ n) (ha : alternatingGroup (Fin n) ≤ H) (hi : ρ.IsIrreducible)
    (hp : A.PosSemidef) (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (hc : ∀ x y, ρ (x*y) = ρ (y*x)) : False := by
  have : Nontrivial V := irreducible_nontrivial hi
  have hs (g : H) : ∃ c : ℂ, ρ g = c • (1 : End ℂ V) :=
    Inertia.schur ρ hi (ρ g) fun m => by rw [← map_mul,← map_mul,hc]
  choose c he using hs
  let χ : H →* ℂ :=
    { toFun := c
      map_one' := Inertia.scalar_injective (V := V) (by rw [← he,map_one,one_smul])
      map_mul' := fun g k => Inertia.scalar_injective (V := V)
        (by rw [← he,map_mul,he g,he k,smul_mul_assoc,one_mul,smul_smul]) }
  have ht (g : H) : ρ.character g = ρ.character 1 * χ g := by
    rw [Representation.char_one,Representation.character,he,map_smul,LinearMap.trace_one,
      smul_eq_mul,mul_comm]
    rfl
  apply hf
  refine le_trans (le_of_eq ?_) (giant_line_le hn ha hp χ)
  rw [immanant,Finset.mul_sum,lineSum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [ht g,mul_assoc,inv_mul_cancel_left₀ (Inertia.degree_pos ρ hi).ne']

theorem Minimal.not_nilpotent [NeZero n] (h : Minimal H) : ¬ Group.IsNilpotent H := by
  intro hn
  exact h.orbit_not_nilpotent 0 (Group.nilpotent_of_surjective _
    (orbitAction H 0).rangeRestrict_surjective)

theorem Minimal.giant_four {L : Subgroup (Perm (Fin 4))} (h : Minimal L) : A4 ≤ L := by
  have hd : 4 ∣ Nat.card L := by
    have hu : orbit L (0:Fin 4) = Set.univ := by
      have hl := h.set_four _ ⟨0,mem_orbit_self (0:Fin 4)⟩ (orbit_invariant L 0)
      have hs : Function.Surjective (Subtype.val : orbit L (0:Fin 4) → Fin 4) :=
        (Fintype.bijective_iff_injective_and_card _ |>.mpr
          ⟨Subtype.val_injective,le_antisymm (Fintype.card_le_of_injective _ Subtype.val_injective)
            (by simpa using hl)⟩).2
      exact Set.eq_univ_of_forall fun j => by obtain ⟨x,rfl⟩ := hs j; exact x.property
    have he := card_orbit_mul_card_stabilizer_eq_card_group L (0:Fin 4)
    rw [hu] at he
    simp at he
    rw [Nat.card_eq_fintype_card,← he]
    exact dvd_mul_right _ _
  have hx := L.card_mul_index
  rw [Nat.card_eq_fintype_card (α := Perm _),Fintype.card_perm,Fintype.card_fin] at hx
  change Nat.card L * L.index = 24 at hx
  apply Perm.alternatingGroup_le_of_index_le_two
  by_contra! hn
  have ht : Nat.card L * 3 ≤ 24 := hx ▸ Nat.mul_le_mul_left _ hn
  have hh : Nat.card L = 4 ∨ Nat.card L = 8 := by have := Nat.card_pos (α := L); omega
  apply h.not_nilpotent
  exact (IsPGroup.of_card_dvd_pow (p:=2) (n:=3) (G:=L) (by rcases hh with h|h <;> rw [h] <;> decide)).isNilpotent

section Four
variable {L : Subgroup (Perm (Fin 4))}

theorem Minimal.no_four (h : Minimal L) : False := by
  have ha := h.giant_four
  apply h.failure
  intro W _ _ _ τ hi C hp
  by_contra hf
  let d := Cell.four
  let N := (Cell.shifts d).comap L.subtype
  have hk (g : L) (hg : Cell.shift g.val) : τ g = 1 := by
    obtain ⟨y,hy,he⟩ := d.moved g.val hg
    let a : L := ⟨d.rot 1,ha (d.pos 1)⟩
    let b : N := ⟨⟨y,ha hy.1⟩,hy⟩
    rw [← show a*b.val*a⁻¹*b.val⁻¹ = g from Subtype.ext he]
    exact Inertia.abelian_commutator h hi hp hf
      (fun x z : N => Subtype.ext (Subtype.ext (d.abelian _ _ x.property z.property))) a b
  let r (i : Fin 3) : L := ⟨d.rot i,ha (d.pos i)⟩
  have hr (g : L) (hg : Cell.even g.val) : ∃ i, τ g = τ (r i) := by
    obtain ⟨i,y,hy,he⟩ := d.split g.val hg
    let b : L := ⟨y,ha hy.1⟩
    refine ⟨i,?_⟩
    rw [show g = r i * b from Subtype.ext he,map_mul,hk b hy,mul_one]
  have hc (x y : L) (hx : Cell.even x.val) (hy : Cell.even y.val) :
      τ (x*y) = τ (y*x) := by
    obtain ⟨i,hi'⟩ := hr x hx
    obtain ⟨j,hj⟩ := hr y hy
    rw [map_mul,map_mul,hi',hj,← map_mul,← map_mul,show r i * r j = r j * r i from
      Subtype.ext (d.commute _ _)]
  apply no_commuting_giant (by decide) ha hi hp hf
  rcases giant_dichotomy ha with he | he
  · exact fun x y => hc x y (show x.val ∈ A4 from he.le x.property)
      (show y.val ∈ A4 from he.le y.property)
  let M := A4.comap L.subtype
  obtain ⟨ξ,hξ,hg⟩ := Inertia.commuting_scalar h hi hp hf
    (fun x y : M => hc x.val y.val x.property y.property)
  let f : L := ⟨d.flip,by rw [he]; exact Subgroup.mem_top _⟩
  have hrot (i : Fin 3) : τ (r i) = 1 := by
    let u : M := ⟨r i,d.pos i⟩
    have ht : (MulAut.conjNormal f u * u⁻¹ : M).val = r i := Subtype.ext (d.reflect i)
    rw [← ht,hξ,map_mul,hg,← map_mul,mul_inv_cancel,map_one,one_smul]
  intro x y
  have hh : Cell.even ((x*y)*(y*x)⁻¹).val := by
    simp only [Cell.even,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv]
    rw [mul_comm (Perm.sign y.val),mul_inv_cancel]
  obtain ⟨i,hi'⟩ := hr _ hh
  have ht := hi'.trans (hrot i)
  rw [← inv_mul_cancel_right (x*y) (y*x),map_mul,ht,one_mul]

end Four

theorem Minimal.degree_ge_five [Nonempty (Fin n)] (h : Minimal H) : 5 ≤ n := by
  have hd := h.degree_ge_four
  rw [Fintype.card_fin] at hd
  rcases hd.eq_or_lt with rfl|hn
  · exact h.no_four.elim
  exact hn

end Lieb.Reduction
