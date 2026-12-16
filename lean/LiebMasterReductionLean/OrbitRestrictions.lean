module

public import LiebMasterReductionLean.DegreeFour
public import LiebMasterReductionLean.GiantOrbit
public import LiebMasterReductionLean.KleinFiber
public import LiebMasterReductionLean.StandardGiant
public import LiebMasterReductionLean.AffineDegree
public import LiebMasterReductionLean.SwapOrbits

/-!
# Restrictions on the action and representation in a least failure
-/

@[expose] public section
noncomputable section
open Equiv MulAction Matrix Module
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {n : ℕ} {H : Subgroup (Perm (Fin n))}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ H V}

theorem quotient_size {Q : Type} [Group Q] [Finite Q] (hc : ¬ IsCyclic Q)
    (hk : ¬ IsKleinFour Q) : 6 ≤ Nat.card Q := by
  by_contra! hn
  by_cases h : Nat.card Q = 4
  · exact hk ⟨h,(not_isCyclic_iff_exponent_eq_prime Nat.prime_two h).mp hc⟩
  have hp := Nat.card_pos (α := Q)
  have hq : Nat.card Q ∣ 2 ∨ Nat.card Q ∣ 3 ∨ Nat.card Q ∣ 5 := by
    generalize Nat.card Q = d at *
    interval_cases d <;> first | decide | contradiction
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply hc
  rcases hq with h|h|h <;> exact isCyclic_of_card_dvd_prime h

theorem giant_faithful (hn : 5 ≤ n) (ha : alternatingGroup (Fin n) ≤ H)
    (hc : ¬ ∀ x y, ρ (x*y) = ρ (y*x)) : Function.Injective ρ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hn' : 5 ≤ Nat.card (Fin n) := by simpa using hn
  rcases giant_dichotomy ha with rfl|rfl
  · have : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup hn'
    have hh : ρ.ker = ⊥ ∨ ρ.ker = ⊤ := Subgroup.Normal.eq_bot_or_eq_top _
    apply ρ.ker_eq_bot_iff.mp
    apply hh.resolve_right
    intro he
    have ht (x) : ρ x = 1 := MonoidHom.mem_ker.mp (he.symm ▸ Subgroup.mem_top x)
    exact hc (fun x y => (ht _).trans (ht _).symm)
  · let f := ρ.comp Subgroup.topEquiv.symm.toMonoidHom
    have hi : Function.Injective f := by
      by_contra hh
      have hl := Perm.alternatingGroup_le_of_normal hn'
        ((Subgroup.nontrivial_iff_ne_bot f.ker).mpr (mt f.ker_eq_bot_iff.mp hh))
      apply hc
      intro x y
      have ht : ((x*y)*(y*x)⁻¹).val ∈ alternatingGroup (Fin n) := by
        change Perm.sign ((x*y)*(y*x)⁻¹).val = 1
        simp only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv]
        rw [mul_comm (Perm.sign y.val),mul_inv_cancel]
      have he : ρ ((x*y)*(y*x)⁻¹) = 1 := MonoidHom.mem_ker.mp (hl ht)
      rw [← inv_mul_cancel_right (x*y) (y*x),map_mul,he,one_mul]
    exact fun x y he => Subtype.ext (hi (a₁ := x.val) (a₂ := y.val) he)

/-- All invariant splits, including unions of orbits, have noncyclic common
quotient of order at least six. -/
structure OrbitRestrictions (H : Subgroup (Perm (Fin n))) : Prop where
  nonnilpotent : ¬ Group.IsNilpotent H
  orbit_images : ∀ i, ¬ Group.IsNilpotent (orbitAction H i).range
  generation : ∀ (i : Fin n) (N : Subgroup H) [N.Normal], stabilizer H i ≤ N → N = ⊤
  bases : ∀ (i : Fin n) (k : ℕ) (b : Fin k → orbit H i), Determines (orbitAction H i).range b →
    3*Fintype.card (orbit H i) < 16*k
  regular : ∀ i, RegularNormal (orbitAction H i).range → Fintype.card (orbit H i) ≤ 26
  solvable : ∀ i, IsQuasiPreprimitive (orbitAction H i).range (orbit H i) →
    Group.IsSolvable (orbitAction H i).range → AffineDegree (Fintype.card (orbit H i))
  affine : ∀ i, IsQuasiPreprimitive (orbitAction H i).range (orbit H i) →
    ∀ (N : Subgroup (orbitAction H i).range) [N.Normal], N ≠ ⊥ → IsMulCommutative N →
      AffineDegree (Fintype.card (orbit H i))
  swaps : ∀ i j : Fin n, i ≠ j → swap i j ∈ H →
    H = ⊤ ∨ ∃ (a b : ℕ) (u : orbit H i ≃ Fin b × Fin a), 5 ≤ a ∧ 5 ≤ b ∧
      ∀ x y, (u x).1 = (u y).1 ↔ swap x.val y.val ∈ H
  giants : ∀ i : Fin n, (orbit H i)ᶜ.Nonempty → 5 ≤ Nat.card (orbit H i) →
    alternatingGroup (orbit H i) ≤ (orbitAction H i).range →
    ∃ j, Disjoint (orbit H i) (orbit H j) ∧
      Fintype.card (orbitAction H i).range < Fintype.card (orbitAction H j).range
  splits : ∀ (s : Set (Fin n)), s.Nonempty → sᶜ.Nonempty →
    ∀ hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s,
      let Q := H ⧸ ((action H s hs).ker ⊔ (action H sᶜ (fun g i => not_congr (hs g i))).ker)
      ¬ IsCyclic Q ∧ 6 ≤ Nat.card Q

theorem Minimal.restrictions [NeZero n] (h : Minimal H) (hb : SignedBlocks) :
    OrbitRestrictions H := by
  refine ⟨h.not_nilpotent,h.orbit_not_nilpotent,h.normal_over_stabilizer,
    fun i _ _ hb => h.large_orbit_base i hb,h.regular_orbit_bound,h.solvable_degrees,
    fun i hq N _ hn ha => h.affine_orbit i hq N hn ha,
    h.swap_alternative hb,h.giant_larger hb,?_⟩
  intro s hn hc hs
  have h₁ := h.noncyclic_part hn hc hs
  exact ⟨h₁,quotient_size h₁ (h.no_klein_part hn hc hs)⟩

def HomogeneousRestriction (ρ : Representation ℂ H V) : Prop :=
  ∀ (N : Subgroup H) [N.Normal],
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
      (τ : Representation ℂ N U) (m : ℕ), τ.IsIrreducible ∧ 0 < m ∧
        (∀ g : H, Inertia.translate τ.character g = τ.character) ∧
        (∀ a : N, ρ.character a.val = (m : ℂ) * τ.character a)

theorem normalized_upper {A B : Square n} {w : Fin n → ℝ} (he : Rescaling A B w)
    (hb : immanant ρ.character B ≤ B.permanent) : immanant ρ.character A ≤ A.permanent := by
  have ht (g : H) : term A g.val = (↑((∏ i, w i)^2 : ℝ) : ℂ) * term B g.val := by
    rw [term,scaled_term (fun i => (w i:ℂ)) (fun i => (w i:ℂ)) he]
    rw [Complex.ofReal_pow,Complex.ofReal_prod,sq]
    rfl
  rw [normalized_permanent he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb
    (Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩))
  simp only [immanant,ht,Finset.mul_sum,mul_left_comm]

end Lieb.Reduction
