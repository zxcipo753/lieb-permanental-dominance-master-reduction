module

public import LiebMasterReductionLean.Mixed

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K]
    {A : Matrix D D ℂ}

def restrictList (x : I → D) (s : Set I) : s → D := fun i => x i.val

theorem mixed_split_columns (hA : A.IsHermitian) (x : I → D) (y : J → D) (z : K → D) :
    mixed A x (Sum.elim y z) =
      ∑ s : Set I, mixed A (restrictList x s) y * mixed A (restrictList x sᶜ) z := by
  rw [← mixed_star hA, mixed_split, star_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [star_mul, mixed_star hA, mixed_star hA, mul_comm]; rfl

def joinSet (p : Set I) (q : Set J) : Set (I ⊕ J) :=
  {z | Sum.elim (· ∈ p) (· ∈ q) z}

def joinedSets (I J : Type) : Set I × Set J ≃ Set (I ⊕ J) where
  toFun p := joinSet p.1 p.2
  invFun s := (Sum.inl ⁻¹' s, Sum.inr ⁻¹' s)
  left_inv _ := rfl
  right_inv s := by ext z; cases z <;> rfl

theorem mixed_join (A : Matrix D D ℂ) (z : K → D) (x : I → D) (y : J → D)
    (p : Set I) (q : Set J) :
    mixed A z (restrictList (Sum.elim x y) (joinSet p q)) =
      mixed A z (Sum.elim (restrictList x p) (restrictList y q)) := by
  let f : (p ⊕ q) ≃ joinSet p q := (Equiv.subtypeSum (p := (· ∈ joinSet p q))).symm
  rw [← mixed_reindex _ _ _ (Equiv.refl K) f]
  have he : (restrictList (Sum.elim x y) (joinSet p q)) ∘ f =
      Sum.elim (restrictList x p) (restrictList y q) := by
    funext i
    cases i <;> rfl
  rw [he]
  rfl

theorem sum_sets_compl (F : Set I → ℂ) : ∑ p, F p = ∑ p, F pᶜ :=
  (Equiv.sum_comp (show Set I ≃ Set I from ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩) F).symm

def minorValue (A : Matrix D D ℂ) (x : I → D) (y : J → D) (p : Set I) (q : Set J) :=
  mixed A (restrictList x p) (restrictList y q)

/-- The two Laplace expansions organize all terms by four subsets: the
crossing sources and crossing targets on each side. -/
theorem double_laplace (hA : A.IsHermitian) (x : I → D) (y : J → D) :
    mixed A (Sum.elim x y) (Sum.elim x y) =
      ∑ p : Set I, ∑ q : Set J, ∑ r : Set I, ∑ u : Set J,
        (minorValue A x x rᶜ pᶜ * minorValue A x y r q) *
          (minorValue A y x u p * minorValue A y y uᶜ qᶜ) := by
  rw [mixed_split]
  change (∑ s : Set (I ⊕ J), mixed A x (restrictList (Sum.elim x y) s) *
    mixed A y (restrictList (Sum.elim x y) sᶜ)) = _
  rw [← Equiv.sum_comp (joinedSets I J)
    (fun s => mixed A x (restrictList (Sum.elim x y) s) *
      mixed A y (restrictList (Sum.elim x y) sᶜ)), Fintype.sum_prod_type,
    sum_sets_compl]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  change mixed A x (restrictList (Sum.elim x y) (joinSet pᶜ q)) *
    mixed A y (restrictList (Sum.elim x y) (joinSet pᶜ q)ᶜ) = _
  have hc : (joinSet pᶜ q)ᶜ = joinSet p qᶜ := by
    ext z
    cases z <;> simp [joinSet]
  rw [hc, mixed_join, mixed_join, mixed_split_columns hA, mixed_split_columns hA,
    sum_sets_compl, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
  rw [compl_compl]
  rfl

def exchangeKernel (A : Matrix D D ℂ) (x : I → D) (y : J → D) :
    Matrix (Set I × Set J) (Set I × Set J) ℂ :=
  Matrix.of fun a b => minorValue A x x b.1ᶜ a.1ᶜ * minorValue A y y a.2ᶜ b.2ᶜ

def crossVector (A : Matrix D D ℂ) (x : I → D) (y : J → D) (a : Set I × Set J) :=
  minorValue A x y a.1 a.2

theorem exchange_identity (hA : A.IsHermitian) (x : I → D) (y : J → D) :
    mixed A (Sum.elim x y) (Sum.elim x y) =
      star (crossVector A x y) ⬝ᵥ exchangeKernel A x y *ᵥ crossVector A x y := by
  rw [double_laplace hA]
  simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type, Pi.star_apply,
    exchangeKernel, of_apply, crossVector, minorValue, mixed_star hA]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end Lieb
