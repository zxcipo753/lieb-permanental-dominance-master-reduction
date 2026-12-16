module

public import LiebMasterReductionLean.BarrierUpdate

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
namespace Data
variable {I : Type} [Fintype I] [DecidableEq I] {V N : Matrix I I ℝ}
variable {H : Finset I} {w u : I → ℝ} {μ m : ℝ} (h : Data N H w μ)
include h
theorem deletion : (1+N).permanent ≤
    (∏ i ∈ H, price N H w μ i) * part (1+N) Hᶜ := by
  obtain ⟨V,hv,hn,he,hr⟩ := h.iterate H (Finset.Subset.refl _)
  have hz (i) (hi : i ∈ H) (j) (hj : j ∉ H) : V i j = 0 := by
    obtain ⟨k,_,hk⟩ := hr i hi
    rw [hk,revised,ite_eq_right hj]
  have hm : V.submatrix (Subtype.val : ↥(Hᶜ : Finset I) → I) (Subtype.val : ↥(Hᶜ : Finset I) → I) =
      (1+N).submatrix (Subtype.val : ↥(Hᶜ : Finset I) → I) (Subtype.val : ↥(Hᶜ : Finset I) → I) := by
    ext i j
    rw [submatrix_apply,he _ (Finset.mem_compl.mp i.property)]; rfl
  refine hv.trans ?_
  rw [factor hz,show part V Hᶜ = part (1+N) Hᶜ by rw [part,part,hm]]
  refine mul_le_mul_of_nonneg_right ((interior hn H).trans ?_)
    (part_nonneg (Minors.nonnegative h.nn) _)
  refine Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i hi => ?_
  obtain ⟨k,hk,hr'⟩ := hr i hi
  simp only [value,hr']
  exact h.revised_cost hi hk

end Data

end Barrier
end Lieb
