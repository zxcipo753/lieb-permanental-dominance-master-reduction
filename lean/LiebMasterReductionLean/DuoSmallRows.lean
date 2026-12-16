module

public import LiebMasterReductionLean.DuoSmall

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Duo
open Real PairScale
variable {b : ℕ} {A : Pack 4 b} {s : Index b → ℝ}

theorem scale_row_bound (hs : Balanced A s) {r : ℝ} (hr : 0 ≤ r)
    (hh : ∀ i, ∑ j, psi A i j ≤ phi r) (x : Index b) : s x ≤ r := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ s ⟨x,Finset.mem_univ _⟩
  refine (hi x (Finset.mem_univ _)).trans ?_
  by_contra! h
  have hv : phi (s i) ≤ phi r := by
    apply le_of_mul_le_mul_left _ (k_pos (hr.trans_lt h))
    rw [hs.fixed,mul_comm (k _)]
    have ht := Finset.sum_le_sum (s:=Finset.univ) fun j hj =>
      mul_le_mul_of_nonneg_left (k_mono (hs.nonneg j) (hi j hj)) (psi_nn A i j)
    rw [← Finset.sum_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (hh i) (k_nonneg (hs.nonneg i)))
  exact (not_le.mpr (phi_lt hr h)) hv

theorem unsigned_small_rows (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hh : ∀ i, ∑ j, psi A i j ≤ phi 0.1) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨s,hs⟩ := has_parameters hp
  exact unsigned_small_balance hp hu hs (scale_row_bound hs (by norm_num) hh)

theorem unsigned_square_rows (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hh : ∀ i, ∑ j ∈ Finset.univ.erase i, w A i j ^ 2 ≤ 0.0099) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  apply unsigned_small_rows hp hu
  intro i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),show psi A i i = 0 by simp [psi],add_zero]
  refine (Finset.sum_le_sum fun j _ => Axes.psi_le A i j).trans ((hh i).trans ?_)
  rw [phi,min_eq_left (by norm_num : (0.1:ℝ) ≤ 1),le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [mul_pow,root_cube (by positivity)]
  norm_num

end Duo
end Lieb
