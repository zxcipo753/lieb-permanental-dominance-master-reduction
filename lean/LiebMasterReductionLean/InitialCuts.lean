module

public import LiebMasterReductionLean.TripleCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open scoped Matrix.Norms.L2Operator in
def NestedAt (b : ℕ) : Prop :=
  ∀ d : ℕ, ∀ X : Lists d 4 b,
    let A := Xᴴ * X
    (∀ r, A r r = 1) →
    ∀ L : Matrix (Fin b) (Fin b) ℝ, L.IsSymm → (∀ i j, 0 ≤ L i j) →
    (∀ i, L i i ≤ packetP A i) → (∀ i j, i ≠ j → L i j ≤ reciprocal X i j) →
    (((∀ i, 1 ≤ L i i ∧
        let x := (L i i) ^ (-1 / 4 : ℝ)
        0.7825 ≤ x ∧ x ≤ 1 ∧ threshold x ≤ x ^ 2 * quarticB A i) ∧
      (∀ i j, i ≠ j → L i j ≤ Real.sqrt (L i i * L j j) ∧
        L i j ≤ ∏ r, Real.sqrt (rowEnergy (block A i j) r))) ∨
     ‖normalizedEdges A L‖ ≤ 7 / 10) →
    (L.permanent : ℂ) ≤ A.permanent


theorem initial_cuts {b : ℕ} (hl : 1 ≤ b) (hh : b ≤ 3) : NestedAt b := by
  intro d X
  dsimp only
  intro hu L hs hn hd hw he
  interval_cases b
  · have hp := posSemidef_conjTranspose_mul_self X
    rw [permanent_eq_elem_of_subsingleton _ 0]
    have hx := hd 0
    rw [packetP,single_packet] at hx
    exact (cast_mono hx).trans (real_cast (permanent_nonneg hp)).le
  · exact reciprocal_two (n:=3) X hs hn hd (hw _ _ (by decide))
  rcases he with ⟨ha,hb⟩|hop
  · exact Nested.shape_three hu hs hn hd hw
      ⟨fun i => (ha i).1, fun i => (ha i).2.1, fun i => (ha i).2.2.1,
        fun i => (ha i).2.2.2, fun i j h => (hb i j h).2⟩ (fun i j h => (hb i j h).1)
  exact operator_three hu hs hn hd hw hop

theorem cuts_large_iff : NestedCuts ↔ ∀ b, 4 ≤ b → NestedAt b := by
  constructor
  · exact fun h b hb d => h d b (by omega)
  intro h d b hb
  by_cases he : b ≤ 3
  · exact initial_cuts hb he d
  exact h b (by omega) d

namespace Quartet

variable {b : ℕ} {A : Pack 4 b} {χ : A4 →* ℂ}

theorem at_unit (h : NestedAt b) (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (hn : χ ≠ 1) : ((price A χ).permanent : ℂ) ≤ A.permanent := by
  obtain ⟨d,X,hX⟩ := gram_lists hp
  subst A
  refine h d X hu (price _ χ) (symm hp χ)
    (price_nonneg hp χ) (price_upper hp hn) ?_ (Or.inl ⟨?_,?_⟩)
  · intro i j hij
    rw [off _ χ hij]
    exact reciprocal_bound X hn i j
  · intro i
    have hq : packetQ (Xᴴ * X) i = 1 := by simp [packetQ,block,hu]
    rw [diag,hq]
    exact ⟨le_max_left _ _,shape _ (block_psd hp i) (fun k => hu (i,k)) χ hn⟩
  intro i j hij
  rw [off _ χ hij]
  exact ⟨Real.le_sqrt_of_sq_le (cross_bound hp χ i j),alternating_line_rows _ _⟩


theorem at_gram (h : NestedAt b) (hp : A.PosSemidef) (hn : χ ≠ 1) :
    quarticChain A (prices A (lineSum χ)) (price A χ) := by
  obtain ⟨B,w,hB,hu,hw,he⟩ := normalize_all hp
  obtain ⟨h₁,h₂,h₃⟩ := alternating_comparisons hp χ
  refine ⟨h₁,h₂,h₃,?_⟩
  have hl := Complex.re_le_re (at_unit h hB hu hn)
  exact (cast_mono (packet_price_transfer he (price_rescale he hw χ) hl)).trans
    (real_cast (permanent_nonneg hp)).le

end Quartet

theorem initial_alternating {b : ℕ} (hl : 1 ≤ b) (hh : b ≤ 3)
    {A : Pack 4 b} (hp : A.PosSemidef) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    quarticChain A (prices A (lineSum χ)) (alternatingPrice A (prices A (lineSum χ))) :=
  Quartet.at_gram (initial_cuts hl hh) hp hn

end Lieb
