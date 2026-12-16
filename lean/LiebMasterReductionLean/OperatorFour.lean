module

public import LiebMasterReductionLean.FourCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Four

variable {d b : ℕ} {X : Lists d 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

theorem match_one (hp : ∀ i, 0 < packetP (Xᴴ * X) i) (hn : ∀ i j, 0 ≤ L i j)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (i j : Fin b) (h : i ≠ j) :
    (∏ k ∈ ({i,j} : Finset (Fin b)), packetP (Xᴴ * X) k) *
      (1+4 * normalizedEdges (Xᴴ * X) L i j ^ 2) ≤ packetValue (Xᴴ * X) {i,j} := by
  have hx := mul_pos (hp i) (hp j)
  rw [Finset.prod_pair h, normalizedEdges, of_apply, ite_eq_right h,
    div_pow,Real.sq_sqrt hx.le, mul_add, mul_one, mul_left_comm _ (4:ℝ), mul_div_cancel₀ _ hx.ne']
  simpa using reciprocal_gain (n:=3) X h (hn i j) (hw i j h)

theorem match_two (hp : ∀ i, 0 < packetP (Xᴴ * X) i) (hn : ∀ i j, 0 ≤ L i j)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (i j k l : Fin b) (hij : i ≠ j) (hkl : k ≠ l)
    (hd : Disjoint ({i,j} : Finset (Fin b)) {k,l})
    (hu : ({i,j} : Finset (Fin b)) ∪ {k,l} = Finset.univ) :
    let N := normalizedEdges (Xᴴ * X) L
    (∏ r, packetP (Xᴴ * X) r) * ((1+4*N i j^2)*(1+4*N k l^2)) ≤ (Xᴴ * X).permanent.re := by
  have hA := posSemidef_conjTranspose_mul_self X
  have h := mul_le_mul (match_one hp hn hw i j hij) (match_one hp hn hw k l hkl)
    (mul_nonneg (Finset.prod_nonneg fun r _ => (hp r).le) (by positivity)) (value_nonneg hA _)
  have ht := h.trans (value_union hA hd)
  rwa [mul_mul_mul_comm, ← Finset.prod_union hd, hu, value_univ] at ht

end Four

open scoped Matrix.Norms.L2Operator in
theorem operator_four {d : ℕ} {X : Lists d 4 4} (hu : ∀ r, (Xᴴ * X) r r = 1)
    {L : Matrix (Fin 4) (Fin 4) ℝ} (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ * X) i)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (he : ‖normalizedEdges (Xᴴ * X) L‖ ≤ 7/10) :
    (L.permanent : ℂ) ≤ (Xᴴ * X).permanent := by
  have hA := posSemidef_conjTranspose_mul_self X
  have hp (i) : 0 < packetP (Xᴴ * X) i := lt_of_lt_of_le
    (show 0 < packetQ (Xᴴ * X) i by simp [packetQ,block,hu]) (packet_sandwich hA i).2
  have hh := Four.operator_matching (Four.symm_edges _ hs) (Four.diagonal_zero _ _) he
  have ht := mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg
    (s := Finset.univ) (fun i _ => (hp i).le))
  have h₁ := Four.match_two hp hn hw 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h₂ := Four.match_two hp hn hw 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have h₃ := Four.match_two hp hn hw 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
  refine (cast_mono ((Four.normalize_price hp hn hd).trans ?_)).trans
    (real_cast (permanent_nonneg hA)).le
  linarith only [ht,h₁,h₂,h₃]

end Lieb
