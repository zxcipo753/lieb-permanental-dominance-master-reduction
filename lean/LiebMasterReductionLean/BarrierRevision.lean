module

public import LiebMasterReductionLean.BarrierMaximum
public import LiebMasterReductionLean.BarrierReveal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
variable {I : Type} [Fintype I] [DecidableEq I] {N V : Matrix I I ℝ}
variable {H : Finset I} {w : I → ℝ} {μ : ℝ} {i k : I}

def inside (N : Matrix I I ℝ) (H : Finset I) (i : I) := ∑ j ∈ H, N i j
def exitCost (N : Matrix I I ℝ) (H : Finset I) (w : I → ℝ) (μ : ℝ) (i : I) :=
  ∑ j ∈ Hᶜ, N i j*(μ*w j)

def price (N : Matrix I I ℝ) (H : Finset I) (w : I → ℝ) (μ : ℝ) (i : I) :=
  Real.sqrt (1+inside N H i ^ 2) + exitCost N H w μ i

def revised (N : Matrix I I ℝ) (H : Finset I) (w : I → ℝ) (μ : ℝ) (i k j : I) :=
  if j ∈ H then (1+N) i j+(if j = k then exitCost N H w μ i else 0) else 0

namespace Data
variable (h : Data N H w μ)
include h

theorem en (i : I) : 0 ≤ exitCost N H w μ i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (h.nn i j) (mul_nonneg h.pos (h.wn j))

theorem pp (i : I) : 0 < price N H w μ i :=
  add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (h.en i)

theorem revised_nn (i k j : I) : 0 ≤ revised N H w μ i k j :=
  ite_nonneg (add_nonneg (Minors.nonnegative h.nn _ _) (ite_nonneg (h.en i) le_rfl)) le_rfl

theorem revised_cost (hi : i ∈ H) (hk : k ∈ H) :
    norm (revised N H w μ i k i) (∑ j ∈ H, revised N H w μ i k j) ≤ price N H w μ i := by
  have he : ∑ j ∈ H, revised N H w μ i k j =
      1+inside N H i+exitCost N H w μ i := by
    refine (Finset.sum_congr rfl (g:=fun j => (1+N) i j +
      if j = k then exitCost N H w μ i else 0)
      (fun j hj => ite_eq_left hj)).trans ?_
    simp [Matrix.add_apply,Matrix.one_apply,Finset.sum_add_distrib,inside,hi,hk]
  rw [he,revised,ite_eq_left hi,Minors.unit h.diag]
  apply row_perturb (h.en i)
  · exact le_add_of_nonneg_right (ite_nonneg (h.en i) le_rfl)
  · split
    · exact le_rfl
    exact add_le_add_right (h.en i) _

theorem select (hi : i ∈ H) (hn : ∀ i j, 0 ≤ V i j)
    (hc : ∀ j ∉ H, ∀ r, V j r = (1+N) j r) :
    ∃ k ∈ H, ∀ j ∉ H, N i j * cofactor V i j ≤ N i j*(μ*w j)*cofactor V i k := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image H (cofactor V i) ⟨i,hi⟩
  have he (j) (hj : j ∉ H) : cofactor V i j ≤ (N *ᵥ cofactor V i) j := by
    refine cofactor_step hn (by rintro rfl; contradiction)
      ((hc j hj _).trans (Minors.unit h.diag j)) (fun r hr => ?_) (h.nn j)
    rw [hc j hj,Matrix.add_apply,Matrix.one_apply,ite_eq_right hr,zero_add]
  refine ⟨k,hk,fun j hj => ?_⟩
  rcases (h.wn j).eq_or_lt with hw|hw
  · have hz : N i j = 0 := by
      rw [h.sym.apply j i]
      exact h.vanished hw.symm (by rw [h.boundary i hi]; norm_num)
    rw [hz,zero_mul,zero_mul,zero_mul]
  rw [mul_assoc,mul_comm (μ*w j)]
  exact mul_le_mul_of_nonneg_left
    (h.exterior (Minors.nonneg hn _ _) (Minors.nonneg hn i) hm he hj hw) (h.nn i j)
end Data

end Barrier
end Lieb
