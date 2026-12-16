module

public import LiebMasterReductionLean.DensityBasis

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Marginal
open Tilt
variable {d m n : ℕ} {I J D : Type} [Fintype I] [Fintype J]

def slot (z : I × J) : Set I × Set J := ({z.1},{z.2})

omit [Fintype I] [Fintype J] in
theorem slot_inj : Function.Injective (slot (I:=I) (J:=J)) :=
  fun _ _ h => Prod.ext (Set.singleton_injective (congrArg Prod.fst h))
    (Set.singleton_injective (congrArg Prod.snd h))

theorem slot_off (A : Matrix D D ℂ) (x : I → D) (y : J → D) (z : I × J)
    (w : Set I × Set J) (hw : w ∉ Set.range slot) :
    exchangeKernel A x y (slot z) w = 0 := by
  change minorValue A x x w.1ᶜ {z.1}ᶜ * minorValue A y y {z.2}ᶜ w.2ᶜ = 0
  by_cases h : Fintype.card (↥(w.1ᶜ : Set I)) = Fintype.card (↥({z.1}ᶜ : Set I))
  · obtain ⟨i,hi⟩ := comp_one _ _ h
    refine mul_eq_zero_of_right _ (mixed_zero _ _ _ fun e => ?_)
    obtain ⟨j,hj⟩ := comp_one z.2 w.2 e.symm
    exact hw ⟨(i,j),Prod.ext hi.symm hj.symm⟩
  exact mul_eq_zero_of_left (mixed_zero _ _ _ h) _

def oneSwap (B : Square (m+1)) (C : Matrix (Fin (m+1)) (Fin (n+1)) ℂ)
    (Y : Square (n+1)) : ℂ :=
  ((omitted B)ᵀ * C * (omitted Y)ᵀ * Cᴴ).trace

theorem oneSwap_sum (B : Square (m+1)) (C : Matrix (Fin (m+1)) (Fin (n+1)) ℂ)
    (Y : Square (n+1)) :
    oneSwap B C Y = ∑ p, ∑ q, ∑ r, ∑ u,
      star (C p q) * (omitted B r p * omitted Y q u * C r u) := by
  simp only [oneSwap, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply,
    conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
  ring

theorem cut_first {A : Matrix D D ℂ} (hA : A.PosSemidef)
    (x : Fin (m+1) → D) (y : Fin (n+1) → D) :
    mixed A x x * mixed A y y +
      oneSwap (A.submatrix x x) (A.submatrix x y) (A.submatrix y y) ≤
    mixed A (Sum.elim x y) (Sum.elim x y) := by
  have hm := exchange_psd hA x y
  let w := Function.update (crossVector A x y) (∅,∅) 0
  have hc := subform_bound hm w slot slot_inj (slot_off A x y)
  have he (z : Fin (m+1) × Fin (n+1)) : w (slot z) = A (x z.1) (y z.2) := by
    have hne : slot z ≠ (∅,∅) := by simp [slot]
    unfold w
    rw [Function.update_of_ne hne]
    exact single_minor' A x y z.1 z.2
  rw [exchange_identity hA.isHermitian, peel_axis hm.isHermitian _ _ (no_exchange_off hA x y)]
  refine add_le_add (le_of_eq ?_) (le_trans (le_of_eq ?_) hc)
  · simp [crossVector, exchangeKernel, minor_empty, minor_univ]
  simp only [oneSwap_sum, dotProduct, mulVec, Pi.star_apply, Function.comp_apply, he,
    Fintype.sum_prod_type, Finset.mul_sum, submatrix_apply]
  simp only [slot, exchangeKernel, of_apply, comp_minor]
where
  single_minor' (A : Matrix D D ℂ) (x : Fin (m+1) → D) (y : Fin (n+1) → D)
      (i : Fin (m+1)) (j : Fin (n+1)) :
      minorValue A x y {i} {j} = A (x i) (y j) := by
    rw [minorValue, ← mixed_reindex _ _ _ (Equiv.Set.singleton.{1} i).symm
      (Equiv.Set.singleton.{1} j).symm, mixed_eq,
      permanent_eq_elem_of_subsingleton _ PUnit.unit]
    rfl

/-- The first exchange of two lists of different sizes is the trace of
the product of their unnormalized one-slot densities. -/
theorem density_cut (X : ArrayM d m) (Y : ArrayM d n) :
    (Xᴴ*X).permanent * (Yᴴ*Y).permanent + (density X * density Y).trace ≤
      ((X.fromCols Y)ᴴ * X.fromCols Y).permanent := by
  let Z := X.fromCols Y
  have h := cut_first (posSemidef_conjTranspose_mul_self Z) Sum.inl Sum.inr
  rw [mixed_eq,mixed_eq,mixed_eq,show (Sum.elim Sum.inl Sum.inr :
    Fin (m+1) ⊕ Fin (n+1) → _) = id from funext fun z => by cases z <;> rfl,
    submatrix_id_id] at h
  have he : (density X * density Y).trace = oneSwap (Xᴴ*X) (Xᴴ*Y) (Yᴴ*Y) := by
    simp only [density, oneSwap, Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [trace_mul_comm X]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact h

end Marginal
end Lieb
