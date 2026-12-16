module

public import LiebMasterReductionLean.PairScaleFixed

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairScale
open Real
variable {I : Type} [Fintype I] {H : Matrix I I ℝ}

structure Balanced (H : Matrix I I ℝ) (s : I → ℝ) : Prop where
  nonneg : 0 ≤ s
  fixed : ∀ i, k (s i) * phi (s i) = ∑ j, H i j * k (s j)
  radius : ∀ i j, H i j ≤ phi (s i)

theorem exists_balance (hn : ∀ i j, 0 ≤ H i j) (hs : H.IsSymm) :
    ∃ s : I → ℝ, Balanced H s := by
  obtain ⟨s,h₀,h₁,h₂⟩ := fixed hn hs
  have h (i j : I) (he : s i ≤ s j) : H i j ≤ phi (s i) := by
    rcases (hn i j).eq_or_lt with hz|hz
    · exact hz.symm.trans_le (phi_nn (h₀ i))
    apply le_of_mul_le_mul_left _ (k_pos (hz.trans_le (h₂ i j)))
    rw [h₁,mul_comm]
    refine (mul_le_mul_of_nonneg_left (k_mono (h₀ i) he) hz.le).trans ?_
    exact Finset.single_le_sum (fun l _ => mul_nonneg (hn i l) (k_nonneg (h₀ l)))
      (Finset.mem_univ j)
  refine ⟨s,h₀,h₁,fun i j => ?_⟩
  rcases le_total (s i) (s j) with e|e
  · exact h i j e
  rw [hs.apply j i]
  exact (h j i e).trans (phi_mono (h₀ j) e)

theorem Balanced.scales {s : I → ℝ} (h : Balanced H s)
    (hn : ∀ i j, 0 ≤ H i j) (hs : H.IsSymm) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ ∀ i, (∑ j, H i j * (u j / u i)) = phi (s i) := by
  let u := fun i => if s i = 0 then 1 else k (s i)
  have he (i j : I) : H i j ≤ s i := (h.radius i j).trans (phi_le (h.nonneg i))
  have hu (i) : 0 < u i := by
    unfold u
    split
    · exact zero_lt_one
    next hx => exact k_pos (lt_of_le_of_ne (h.nonneg i) (Ne.symm hx))
  refine ⟨u,hu,fun i => ?_⟩
  by_cases hi : s i = 0
  · have hz (j) : H i j = 0 := le_antisymm ((he i j).trans_eq hi) (hn i j)
    simp [hi,hz,phi]
  have hj (j) : H i j * u j = H i j * k (s j) := by
    by_cases hj : s j = 0
    · have hz : H i j = 0 := le_antisymm
        ((hs.apply j i).trans_le ((he j i).trans_eq hj)) (hn i j)
      rw [hz,zero_mul,zero_mul]
    rw [show u j = k (s j) from ite_eq_right hj]
  simp_rw [← mul_div_assoc,hj]
  rw [← Finset.sum_div,← h.fixed,← show u i = k (s i) from ite_eq_right hi,
    mul_div_cancel_left₀ _ (hu i).ne']

end PairScale
end Lieb
