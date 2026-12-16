module

public import LiebMasterReductionLean.PairDense

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Nested Route
variable {d b : ℕ} {X : Lists d 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

def excess (M : Matrix (Fin 4) (Fin 4) ℝ) :=
  6 * (M 0 1*M 0 2*M 1 2 + M 0 1*M 0 3*M 1 3 + M 0 2*M 0 3*M 2 3 + M 1 2*M 1 3*M 2 3)
  - (M 0 1^2+M 0 2^2+M 0 3^2+M 1 2^2+M 1 3^2+M 2 3^2)

set_option maxHeartbeats 1700000 in
theorem matching {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hs : M.IsSymm) (hd : ∀ i, M i i = 0) (ht : excess M ≤ 0) :
    3*(1+M).permanent ≤
      (1+4*M 0 1^2)*(1+4*M 2 3^2) +
      (1+4*M 0 2^2)*(1+4*M 1 3^2) +
      (1+4*M 1 2^2)*(1+4*M 0 3^2) := by
  unfold excess at ht
  rw [Four.perm_four_real]
  simp only [perm_three_real, Matrix.submatrix_apply, Fin.succAbove]
  norm_num [Matrix.add_apply,one_apply,hd, hs.apply 0 1, hs.apply 0 2, hs.apply 0 3,
    hs.apply 1 2,hs.apply 1 3, hs.apply 2 3]
  linarith only [ht, sq_nonneg (M 0 1*M 2 3-M 0 2*M 1 3),
    sq_nonneg (M 0 1*M 2 3-M 1 2*M 0 3), sq_nonneg (M 0 2*M 1 3-M 1 2*M 0 3),
    sq_nonneg (M 0 1*M 2 3),sq_nonneg (M 0 2*M 1 3),sq_nonneg (M 1 2*M 0 3)]

theorem match_one (h : Data (Xᴴ * X) L) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ * X) i)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (i j : Fin b) (hij : i ≠ j) :
    (∏ k ∈ ({i,j} : Finset (Fin b)), L k k) * (1+4 * edges L i j ^ 2) ≤
      packetValue (Xᴴ * X) {i,j} := by
  have hp (k) := zero_lt_one.trans_le (h.lower k)
  have hx := mul_pos (hp i) (hp j)
  rw [Finset.prod_pair hij, edges, of_apply, ite_eq_right hij,
    div_pow,Real.sq_sqrt hx.le, mul_add, mul_one, mul_left_comm _ (4:ℝ), mul_div_cancel₀ _ hx.ne']
  have he := reciprocal_gain (n:=3) X hij (hn i j) (hw i j hij)
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at he
  exact (add_le_add (mul_le_mul (hd i) (hd j) (hn j j) ((hn i i).trans (hd i))) le_rfl).trans he

theorem match_two (h : Data (Xᴴ * X) L) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ * X) i)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (i j k l : Fin b) (hij : i ≠ j) (hkl : k ≠ l)
    (hdis : Disjoint ({i,j} : Finset (Fin b)) {k,l})
    (hu : ({i,j} : Finset (Fin b)) ∪ {k,l} = Finset.univ) :
    (∏ r, L r r) * ((1+4*edges L i j^2)*(1+4*edges L k l^2)) ≤ (Xᴴ * X).permanent.re := by
  have hA := posSemidef_conjTranspose_mul_self X
  have hh := mul_le_mul (match_one h hn hd hw i j hij) (match_one h hn hd hw k l hkl)
    (mul_nonneg (Finset.prod_nonneg fun r _ => hn r r) (by positivity)) (value_nonneg hA _)
  have ht := hh.trans (value_union hA hdis)
  rwa [mul_mul_mul_comm, ← Finset.prod_union hdis, hu, value_univ] at ht

theorem sparse {Y : Lists d 4 4} {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hs : M.IsSymm) (hd : ∀ i, M i i ≤ packetP (Yᴴ * Y) i)
    (hw : ∀ i j, i ≠ j → M i j ≤ reciprocal Y i j)
    (h : Data (Yᴴ * Y) M) (ht : excess (edges M) ≤ 0) :
    M.permanent ≤ (Yᴴ * Y).permanent.re := by
  have hh := matching (edges_symm hs) (edges_diag _) ht
  have hn := h.nn
  have ht' := mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg
    (s := Finset.univ) (fun i _ => hn i i))
  have h₁ := match_two h hn hd hw 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h₂ := match_two h hn hd hw 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have h₃ := match_two h hn hd hw 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
  rw [scaled_perm h]
  linarith only [ht',h₁,h₂,h₃]

end Discount
end Lieb
