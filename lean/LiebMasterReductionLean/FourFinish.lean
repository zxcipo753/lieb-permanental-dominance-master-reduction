module

public import LiebMasterReductionLean.LightRows
public import LiebMasterReductionLean.OperatorFour
public import LiebMasterReductionLean.UnsignedTriple

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Route
open Nested Real
variable {d b : ℕ} {X : Lists d 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

theorem match_one (h : Shape (Xᴴ * X) L) (hn : ∀ i j, 0 ≤ L i j)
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

theorem match_two (h : Shape (Xᴴ * X) L) (hn : ∀ i j, 0 ≤ L i j)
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

theorem shape_four {Y : Lists d 4 4} {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hu : ∀ r, (Yᴴ * Y) r r = 1)
    (hs : M.IsSymm) (hn : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, M i i ≤ packetP (Yᴴ * Y) i) (hw : ∀ i j, i ≠ j → M i j ≤ reciprocal Y i j)
    (h : Shape (Yᴴ * Y) M) (he : ∀ i j, i ≠ j → M i j ≤ √(M i i * M j j)) :
    (M.permanent : ℂ) ≤ (Yᴴ * Y).permanent := by
  have hp := posSemidef_conjTranspose_mul_self Y
  rcases le_or_gt 0 (∑ i, rebate (signal (edges M) i)) with hr|hr
  · exact dense_rows hp hu h hn he hr
  have hh := light_matching (edges_symm hs) (edges_diag _) (edges_nn hn) hr
  have ht := mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg
    (s := Finset.univ) (fun i _ => hn i i))
  have h₁ := match_two h hn hd hw 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h₂ := match_two h hn hd hw 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have h₃ := match_two h hn hd hw 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
  refine (cast_mono ?_).trans (real_cast (permanent_nonneg hp)).le
  rw [scaled_perm h]
  linarith only [ht,h₁,h₂,h₃]

end Route

theorem cuts_four : NestedAt 4 := by
  intro d X
  dsimp only
  intro hu L hs hn hd hw he
  rcases he with ⟨ha,hb⟩|hop
  · exact Route.shape_four hu hs hn hd hw
      ⟨fun i => (ha i).1, fun i => (ha i).2.1, fun i => (ha i).2.2.1,
        fun i => (ha i).2.2.2, fun i j h => (hb i j h).2⟩ (fun i j h => (hb i j h).1)
  exact operator_four hu hs hn hd hw hop

theorem cuts_through_four {b : ℕ} (hl : 1 ≤ b) (hh : b ≤ 4) : NestedAt b := by
  rcases hh.eq_or_lt with h|h
  · subst b; exact cuts_four
  exact initial_cuts hl (by omega)

theorem cuts_five_iff : NestedCuts ↔ ∀ b, 5 ≤ b → NestedAt b := by
  rw [cuts_large_iff]
  constructor
  · exact fun h b hb => h b (by omega)
  intro bnd b hb
  by_cases he : b ≤ 4
  · exact cuts_through_four (by omega) he
  exact bnd b (by omega)

theorem alternating_through_four {b : ℕ} (hl : 1 ≤ b) (hh : b ≤ 4)
    {A : Pack 4 b} (hp : A.PosSemidef) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    quarticChain A (prices A (lineSum χ)) (alternatingPrice A (prices A (lineSum χ))) :=
  Quartet.at_gram (cuts_through_four hl hh) hp hn

end Lieb
