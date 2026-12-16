module

public import LiebMasterReductionLean.PairMargin

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Route

theorem comparison_four {d : ℕ} {X : Lists d 4 4} {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hu : ∀ r, (Xᴴ * X) r r = 1) (hs : M.IsSymm) (hd : ∀ i, M i i ≤ packetP (Xᴴ * X) i)
    (hw : ∀ i j, i ≠ j → M i j ≤ reciprocal X i j) (h : Data (Xᴴ * X) M) :
    M.permanent ≤ (Xᴴ * X).permanent.re := by
  have hp := posSemidef_conjTranspose_mul_self X
  rcases le_or_gt (excess (edges M)) 0 with ht|ht
  · exact sparse hs hd hw h ht
  by_cases he : ∀ i, 0.8 ≤ signal (edges M) i
  · exact dense hp hu h he
  push Not at he
  obtain ⟨z,hz⟩ := he
  exact deletion_bound hp hu h hs hd ht hz.le

theorem unit_four {A : Pack 4 4} (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    (prices A pairAbs).permanent ≤ A.permanent.re := by
  obtain ⟨d,X,rfl⟩ := Quartet.gram_lists hp
  refine (bigger _).trans (comparison_four hu (symm hp) (table_le hp hu) ?_ (table_data hp hu))
  intro i j hij
  rw [off _ hij]
  exact Pairs.reciprocal_quartet X i j

end Discount

theorem pair_four {A : Pack 4 4} (hp : A.PosSemidef) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hp
  refine ⟨h₁,h₂,h₃,?_⟩
  obtain ⟨B,w,hB,hu,hw,he⟩ := normalize_all hp
  have ht := Discount.unit_four hB hu
  refine (cast_mono (packet_price_transfer he ?_ ht)).trans (real_cast (permanent_nonneg hp)).le
  intro i j
  simp only [prices,of_apply,Pairs.scale_price he hw]
  ring

theorem unsigned_through_four {b : ℕ} (hl : 1 ≤ b) (hh : b ≤ 4)
    {A : Pack 4 b} (hp : A.PosSemidef) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  rcases hh.eq_or_lt with h|h
  · subst b; exact pair_four hp
  exact initial_unsigned hl (by omega) hp

end Lieb
