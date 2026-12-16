module

public import LiebMasterReductionLean.Exchange

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {T I J D : Type} [Fintype T] [Fintype I] [Fintype J]

def partForm (M : Matrix T T ℂ) (v : T → ℂ) (f : T → ℕ) (n : ℕ) : ℂ :=
  let p := fun i => f i = n
  let w := fun i : Subtype p => v i.val
  star w ⬝ᵥ (M.submatrix Subtype.val Subtype.val) *ᵥ w

theorem sum_parts (M : Matrix T T ℂ) (v : T → ℂ) (f : T → ℕ)
    (hz : ∀ i j, f i ≠ f j → M i j = 0) :
    star v ⬝ᵥ M *ᵥ v =
      ∑ n ∈ Finset.univ.image f, partForm M v f n := by
  have him : ∀ i ∈ Finset.univ, f i ∈ Finset.univ.image f :=
    fun i hi => Finset.mem_image_of_mem f hi
  rw [dotProduct, ← Finset.sum_fiberwise_of_maps_to him]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hw (i : T) : i ∈ Finset.univ.filter (fun j => f j = n) ↔ f i = n := by simp
  rw [Finset.sum_subtype _ hw, partForm, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change star (v i.val) * (∑ j, M i.val j * v j) =
    star (v i.val) * (∑ j : {j // f j = n}, M i.val j.val * v j.val)
  rw [← Finset.sum_subtype _ hw (fun j => M i.val j * v j)]
  congr 1
  apply Eq.symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  rw [hz i.val j (fun h => hj ((hw _).mpr (h.symm.trans i.property))), zero_mul]

theorem psd_of_parts {M : Matrix T T ℂ} (hM : M.IsHermitian) (f : T → ℕ)
    (hz : ∀ i j, f i ≠ f j → M i j = 0)
    (hp : ∀ n, (M.submatrix (fun i : {i // f i = n} => i.val)
      (fun i : {i // f i = n} => i.val)).PosSemidef) : M.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg hM
  intro v
  rw [sum_parts M v f hz]
  exact Finset.sum_nonneg fun n _ => (hp n).dotProduct_mulVec_nonneg _

/-- Gram positivity for an arbitrary family of lists of different lengths.
The length fibres are orthogonal, by emptiness of the type of bijections. -/
theorem variable_kernel_psd {A : Matrix D D ℂ} (hA : A.PosSemidef)
    (L : T → Type) [∀ t, Fintype (L t)] (x : ∀ t, L t → D) :
    (Matrix.of fun i j => mixed A (x i) (x j)).PosSemidef := by
  let f : T → ℕ := fun i => Fintype.card (L i)
  refine psd_of_parts (Matrix.IsHermitian.ext fun i j => mixed_star hA.isHermitian _ _) f
    (fun i j h => mixed_zero _ _ _ h) ?_
  intro n
  let e (i : {i // f i = n}) : Fin n ≃ L i.val :=
    Fintype.equivOfCardEq ((Fintype.card_fin n).trans i.property.symm)
  let y (i : {i // f i = n}) := x i.val ∘ e i
  have h := permanent_kernel_psd hA y
  have he : (Matrix.of fun i j => (A.submatrix (y i) (y j)).permanent) =
      (Matrix.of fun i j => mixed A (x i) (x j)).submatrix
        (fun i : {i // f i = n} => i.val) (fun i : {i // f i = n} => i.val) := by
    ext i j
    rw [of_apply, submatrix_apply, of_apply, ← mixed_eq]
    exact mixed_reindex A _ _ (e i) (e j)
  rwa [← he]

theorem exchange_psd {A : Matrix D D ℂ} (hA : A.PosSemidef) (x : I → D) (y : J → D) :
    (exchangeKernel A x y).PosSemidef := by
  have hx := variable_kernel_psd hA (fun s : Set I => ↥(sᶜ : Set I))
    (fun s => restrictList x sᶜ)
  have hy := variable_kernel_psd hA (fun s : Set J => ↥(sᶜ : Set J))
    (fun s => restrictList y sᶜ)
  exact hx.transpose.kronecker hy

end Lieb
