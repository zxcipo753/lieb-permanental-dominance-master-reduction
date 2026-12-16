module

public import LiebMasterReductionLean.FiveAction
public import LiebMasterReductionLean.DegreeBudget
public import LiebMasterReductionLean.AxisWitness

/-!
# Necessary conditions on one normalized witness

Every nonempty invariant set must fail its vector comparison on the
actual principal submatrix. In particular the modulus sum on that image
must exceed the corresponding principal permanent.
-/

@[expose] public section
noncomputable section
open Equiv MulAction Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {n : ℕ} [NeZero n] {H : Subgroup (Perm (Fin n))}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ H V}

structure Witness (H : Subgroup (Perm (Fin n))) (χ : H → ℂ) (A : Square n) : Prop where
  psd : A.PosSemidef
  unit : ∀ i, A i i = 1
  diagonal : OrbitDiagonal H A
  range : ∀ i, NoAxis A i
  singular : A.det = 0
  rank : 2 ≤ A.rank
  giant : alternatingGroup (Fin n) ≤ H → 3 ≤ A.rank
  visible : ∃ c : Fin n → Fin A.rank, Crossing.Visible H χ c
  budget : χ 1 ^ 2 * A.permanent < (Nat.card H : ℂ)
  vector : ∀ (s : Set (Fin n)), s.Nonempty →
    ∀ hs : ∀ (g : H) i, g.val i ∈ s ↔ i ∈ s,
      ¬ VectorAt (action H s hs).range (A.submatrix (Subtype.val : s → Fin n) Subtype.val)
  modulus : ∀ (s : Set (Fin n)), s.Nonempty →
    ∀ hs : ∀ (g : H) i, g.val i ∈ s ↔ i ∈ s,
      let B := A.submatrix (Subtype.val : s → Fin n) Subtype.val
      B.permanent.re < ∑ g : (action H s hs).range, ‖term B g.val‖

theorem Minimal.witness (h : Minimal H) (hi : ρ.IsIrreducible)
    {A : Square n} (hp : A.PosSemidef) (hx : ¬ immanant ρ.character A ≤ A.permanent) :
    ∃ B : Square n, Witness H ρ.character B ∧ ¬ immanant ρ.character B ≤ B.permanent := by
  obtain ⟨B,hb,hu,hr,hd,ht,ho,hf⟩ := h.axis_witness hi hp hx
  have hv (s : Set (Fin n)) (hn : s.Nonempty) (hs : ∀ (g : H) i, g.val i ∈ s ↔ i ∈ s) :
      ¬ VectorAt (action H s hs).range (B.submatrix (Subtype.val : s → Fin n) Subtype.val) :=
    fun he => hf (delete_set h.degree hn hs ρ hb he)
  have hc : B.permanent < immanant ρ.character B := by
    have hh := immanant_nonneg ρ hb
    have hp' := permanent_nonneg hb
    rw [← real_cast hp',← real_cast hh] at hf ⊢
    exact Complex.real_lt_real.mpr (lt_of_not_ge (mt Complex.real_le_real.mpr hf))
  have hg : 5 ≤ Fintype.card (Fin n) := by simpa using h.degree_ge_five
  refine ⟨B,⟨hb,hu,ho,hr,hd,ht,Crossing.giant_rank hi hb hf hg,Crossing.visible hb hf,
    ?_,hv,?_⟩,hf⟩
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hc (pow_pos (Inertia.degree_pos ρ hi) 2))
      (degree_bound hi hb hu)
  intro s hn hs
  apply lt_of_not_ge
  intro he
  apply hv s hn hs
  apply vector_of_absolute (hb.submatrix _)
  convert he using 1
  congr 3
  exact Subsingleton.elim _ _

end Lieb.Reduction
