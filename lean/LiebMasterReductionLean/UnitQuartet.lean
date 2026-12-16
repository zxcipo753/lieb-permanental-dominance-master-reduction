module

public import LiebMasterReductionLean.UnitPrice
public import LiebMasterReductionLean.Threshold

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


variable {b : ℕ} {A : Pack 4 b}

/-- The unit-diagonal case of the first cut estimate uses only the two
pointwise edge bounds and the unit root property. -/
theorem nested_unit (hA : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {L : Matrix (Fin b) (Fin b) ℝ} (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ 1)
    (hr : ∀ i j, i ≠ j → L i j ≤ Real.sqrt (L i i * L j j) ∧
      L i j ≤ ∏ r, Real.sqrt (rowEnergy (block A i j) r)) :
    (L.permanent : ℂ) ≤ A.permanent := by
  refine Balance.unit_price (by norm_num) hA hu hs hn hd ?_ ?_
  · intro i j hij
    refine (hr i j hij).1.trans (Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩)
    simpa using mul_le_mul (hd i) (hd j) (hn j j) zero_le_one
  intro i j hij
  have he := pow_le_pow_left₀ (hn i j) (hr i j hij).2 2
  rw [← Finset.prod_pow] at he
  exact he.trans_eq (Finset.prod_congr rfl fun _ _ => Real.sq_sqrt (energy_nonneg _ _))

namespace Quartet

theorem unit_diagonal (hA : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (χ : A4 →* ℂ) (hd : ∀ i, price A χ i i ≤ 1) :
    ((price A χ).permanent : ℂ) ≤ A.permanent := by
  refine nested_unit hA hu (symm hA χ) (price_nonneg hA χ) hd ?_
  intro i j hij
  rw [off A χ hij]
  exact ⟨Real.le_sqrt_of_sq_le (cross_bound hA χ i j), alternating_line_rows _ _⟩

/-- No unit normalization in the statement. This covers all packet counts
when no diagonal is raised above the product of its four diagonal entries. -/
theorem product_diagonal (hA : A.PosSemidef) (χ : A4 →* ℂ)
    (hd : ∀ i, (lineSum χ (block A i i)).re ≤ packetQ A i) :
    quarticChain A (prices A (lineSum χ)) (price A χ) := by
  obtain ⟨h₁,h₂,h₃⟩ := alternating_comparisons hA χ
  refine ⟨h₁,h₂,h₃,?_⟩
  obtain ⟨B,w,hB,hu,hw,he⟩ := normalize_all hA
  by_cases h : ∀ i, packetWeight w i ≠ 0
  · have hu' (i : Fin b) : price B χ i i ≤ 1 := by
      have heq := price_rescale he hw χ i i
      rw [diag A χ i, max_eq_left (hd i),packetQ_scale he,
        show packetQ B i = 1 by simp [packetQ,block,hu]] at heq
      apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (h i))
      linarith only [heq]
    have hl := Complex.re_le_re (unit_diagonal hB hu χ hu')
    exact (cast_mono (packet_price_transfer he (price_rescale he hw χ) hl)).trans
      (real_cast (permanent_nonneg hA)).le
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hz : ∏ j, packetWeight w j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [scaled_perm _ _ (price_rescale he hw χ),hz,zero_mul,zero_mul,Complex.ofReal_zero]
  exact permanent_nonneg hA

end Quartet
end Lieb
