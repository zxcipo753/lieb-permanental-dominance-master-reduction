module

public import LiebMasterReductionLean.BarrierParts

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
variable {I : Type} [DecidableEq I] {S H : Finset I} {N M : Matrix I I ℝ}
variable [Fintype I] {i : I} {μ : ℝ} {v : I → ℝ}
omit [DecidableEq I] in
theorem restrict_sub (hn : ∀ i j, 0 ≤ N i j) (hv : ∀ i, 0 ≤ v i)
    (h : 0 < v i) (j : ↥S) (hj : (N *ᵥ v) j.val ≤ μ*v j.val) :
    (restrict N S *ᵥ fun k => v k.val / v i) j ≤ μ*(v j.val / v i) := by
  simp only [mulVec,dotProduct,mul_div_assoc',← Finset.sum_div] at *
  apply div_le_div_of_nonneg_right _ h.le
  refine le_trans ?_ hj
  have he : (∑ k : ↥S, restrict N S j k * v k.val) = ∑ k ∈ S, N j.val k * v k := by
    rw [Finset.sum_subtype S (p:=fun k => k ∈ S) (fun _ => Iff.rfl)]
    rfl
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
    mul_nonneg (hn _ _) (hv _)

omit [Fintype I] in
theorem exit_value (N : Matrix I I ℝ) (v : I → ℝ) (μ : ℝ) (i : ↥S) :
    exitCost (restrict N S) {i} (fun k => v k.val / v i.val) μ i =
      μ * (∑ j ∈ S.erase i.val, N i.val j * v j) / v i.val := by
  rw [exitCost,Finset.sum_subtype {i}ᶜ (p:=fun k => k ∈ ({i}ᶜ : Finset ↥S)) (fun _ => Iff.rfl),
    Finset.sum_subtype (S.erase i.val) (p:=fun j => j ∈ S.erase i.val) (fun _ => Iff.rfl),
    ← Equiv.sum_comp (without i) (fun j => N i.val j.val * v j.val),
    Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by
    change N i.val j.val.val * (μ*(v j.val.val / v i.val)) =
      μ * (N i.val j.val.val * v j.val.val) / v i.val
    ring

theorem singleton (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j) (hd : ∀ j, N j j = 0)
    (hp : 0 ≤ μ) (hu : μ < 1) (hv : ∀ j, 0 ≤ v j)
    (hi : i ∈ S) (h : 0 < v i) (he : ∀ j ∈ S.erase i, (N *ᵥ v) j ≤ μ*v j) :
    Z N S ≤ (1 + μ * (∑ j ∈ S.erase i, N i j * v j) / v i) * Z N (S.erase i) := by
  let r : ↥S := ⟨i,hi⟩
  have hb : Data (restrict N S) {r} (fun k => v k.val / v i) μ := by
    refine ⟨hs.submatrix _,fun j k => hn _ _,fun j => hd _,hp,hu,fun k => div_nonneg (hv _) h.le,?_,?_⟩
    · intro j hj
      rw [Finset.mem_singleton.mp hj]; exact div_self h.ne'
    intro j hj
    exact restrict_sub hn hv h j (he _ (Finset.mem_erase.mpr
      ⟨fun e => hj (Finset.mem_singleton.mpr (Subtype.ext e)),j.property⟩))
  have hr : inside (restrict N S) {r} r = 0 := by rw [inside,Finset.sum_singleton,hb.diag]
  rw [Z_restrict,← Z_erase N r]
  have ht := hb.deletion
  rw [Finset.prod_singleton,price,hr,show (fun k : ↥S => v k.val / v i) =
    (fun k => v k.val / v r.val) by rfl,exit_value] at ht
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,Real.sqrt_one] at ht
  exact ht

end Barrier
end Lieb
