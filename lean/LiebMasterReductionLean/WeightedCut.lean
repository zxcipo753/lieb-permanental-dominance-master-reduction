module

public import LiebMasterReductionLean.SchurAverage
public import LiebMasterReductionLean.Cut

/-!
# Nonnegativity at every crossing number of a cut

The two Laplace expansions retain a weight on the number of columns on
the right assigned to the left rows. The exchange kernel is block diagonal
in this number, so any nonnegative weights give a nonnegative sum.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Crossing

variable {I J D : Type} [Fintype I] [Fintype J]

def rightSize (s : Set (I ⊕ J)) := Nat.card ↥(Sum.inr ⁻¹' s : Set J)
def count (g : Perm (I ⊕ J)) := rightSize (Set.range (g ∘ Sum.inl))

theorem split (A : Matrix D D ℂ) (x : I → D) (y : J → D) (w : ℕ → ℂ) :
    ∑ g : Perm (I ⊕ J), w (count g) * term (A.submatrix (Sum.elim x y) (Sum.elim x y)) g =
      ∑ s : Set (I ⊕ J), w (rightSize s) * (mixed A x (restrictList (Sum.elim x y) s) *
        mixed A y (restrictList (Sum.elim x y) sᶜ)) := by
  let e : Assignment I J (I ⊕ J) ≃ Perm (I ⊕ J) := Equiv.ofBijective joinAssignment join_bijective
  rw [← Equiv.sum_comp e,Fintype.sum_sigma]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type,mixed_sum,mixed_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have he : count (e ⟨s,g,h⟩) = rightSize s := congrArg rightSize (join_range ⟨s,g,h⟩)
  rw [he,term,Fintype.prod_sum_type]
  rfl

theorem laplace {A : Matrix D D ℂ} (hA : A.IsHermitian) (x : I → D) (y : J → D)
    (w : ℕ → ℂ) :
    ∑ g : Perm (I ⊕ J), w (count g) * term (A.submatrix (Sum.elim x y) (Sum.elim x y)) g =
      ∑ p : Set I, ∑ q : Set J, ∑ r : Set I, ∑ u : Set J,
        w (Nat.card ↥q) * ((minorValue A x x rᶜ pᶜ * minorValue A x y r q) *
          (minorValue A y x u p * minorValue A y y uᶜ qᶜ)) := by
  rw [split,← Equiv.sum_comp (joinedSets I J),Fintype.sum_prod_type,sum_sets_compl]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  change w (Nat.card ↥q) * (mixed A x (restrictList (Sum.elim x y) (joinSet pᶜ q)) *
    mixed A y (restrictList (Sum.elim x y) (joinSet pᶜ q)ᶜ)) = _
  have hc : (joinSet pᶜ q)ᶜ = joinSet p qᶜ := by
    ext z
    cases z <;> simp [joinSet]
  rw [hc,mixed_join,mixed_join,mixed_split_columns hA,mixed_split_columns hA,
    sum_sets_compl,sum_mul_sum]
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum,compl_compl]
  rfl

theorem weighted_psd {T : Type} [Fintype T] {M : Matrix T T ℂ} (hp : M.PosSemidef)
    (f : T → ℕ) (hz : ∀ i j, f i ≠ f j → M i j = 0) {w : ℕ → ℂ} (hw : ∀ k, 0 ≤ w k) :
    (Matrix.of fun i j => w (f j) * M i j).PosSemidef := by
  apply psd_of_parts _ f (fun i j h => by simp [hz i j h])
  · intro n
    convert (hp.submatrix (Subtype.val : {i // f i = n} → T)).smul (hw n) using 1
    ext i j
    simp [j.property]
  · apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : f i = f j
    · have he : star (w (f j)) = w (f j) := by
        rw [← real_cast (hw (f j)),Complex.star_def,Complex.conj_ofReal]
      simp [h,he,hp.isHermitian.apply]
    simp [hz i j h,hz j i (Ne.symm h)]

theorem weighted {A : Matrix D D ℂ} (hp : A.PosSemidef) (x : I → D) (y : J → D)
    {w : ℕ → ℂ} (hw : ∀ k, 0 ≤ w k) :
    0 ≤ ∑ g : Perm (I ⊕ J), w (count g) * term (A.submatrix (Sum.elim x y) (Sum.elim x y)) g := by
  let f (z : Set I × Set J) := Nat.card ↥z.2
  have hz (i j : Set I × Set J) (h : f i ≠ f j) : exchangeKernel A x y i j = 0 := by
    apply mul_eq_zero_of_right
    apply mixed_zero
    rw [Fintype.card_compl_set,Fintype.card_compl_set]
    simp only [f,Nat.card_eq_fintype_card] at h
    have h₁ : Fintype.card ↥i.2 ≤ Fintype.card J :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h₂ : Fintype.card ↥j.2 ≤ Fintype.card J :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    omega
  refine ((weighted_psd (exchange_psd hp x y) f hz hw).dotProduct_mulVec_nonneg
    (crossVector A x y)).trans_eq ?_
  symm
  rw [laplace hp.isHermitian]
  simp only [dotProduct,mulVec,mul_sum,Fintype.sum_prod_type,Pi.star_apply,
    exchangeKernel,of_apply,crossVector,minorValue,mixed_star hp.isHermitian,f]
  refine sum_congr rfl fun p _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

end Lieb.Reduction.Crossing
