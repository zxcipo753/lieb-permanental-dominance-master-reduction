module

public import LiebMasterReductionLean.LowMixedSite

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Dimers
open Real Set Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem sumEdge_swap (S : Finset I) (f : I → I → ℝ) :
    sumEdge S (fun i j => f j i) = sumEdge S f := by
  unfold sumEdge
  have he (g : I → I → ℝ) :
      ∑ i ∈ S, ∑ j ∈ S.erase i, g i j =
      ∑ i ∈ S, ∑ j ∈ S, if j = i then 0 else g i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_erase_add _ _ hi, ite_eq_left rfl, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [he, he, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h, eq_comm]

theorem Z_symm {w a : Weights I} (h : ∀ i j, i ≠ j → w i j + w j i = a i j + a j i)
    (S : Finset I) : Z w S = Z a S := by
  let g : ℝ → Weights I := fun t i j => (1 - t) * w i j + t * a i j
  have hd (t : ℝ) : HasDerivAt (fun u => Z (g u) S) 0 t := by
    have hg (i j : I) : HasDerivAt (fun u => g u i j) (a i j - w i j) t := by
      have h1 := ((hasDerivAt_id' t).const_sub 1).mul_const (w i j)
      have h2 := (hasDerivAt_id' t).mul_const (a i j)
      convert h1.add h2 using 1
      ring
    have hz := Z_deriv (g := g) hg S
    convert hz using 1
    let f : I → I → ℝ := fun i j => (a i j - w i j) * Z (g t) ((S.erase i).erase j)
    change 0 = sumEdge S f
    have hswap := sumEdge_swap S f
    have hsum : sumEdge S f + sumEdge S (fun i j => f j i) = 0 := by
      unfold sumEdge
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      dsimp only [f]
      rw [Finset.erase_right_comm, ← add_mul]
      have h0 : (a i j - w i j) + (a j i - w j i) = 0 := by linarith [h i j hne]
      rw [h0, zero_mul]
    linarith
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) 1 0
  have h₁ : g 1 = a := by funext i j; simp [g]
  have h₀ : g 0 = w := by funext i j; simp [g]
  rw [h₁, h₀] at hc
  exact hc.symm

end Dimers

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem step_update {F : I → Weight d} {B : I → Square d} {c : I → ℝ}
    {w : Dimers.Weights I} {i : I} {X : Weight d} {α : ℝ} {M : Square d} {u : I → ℝ}
    (hG : Grows F) (hZ : ∀ S : Finset I, Dimers.Z w S ≤ partition F S ^ 2)
    (hα : 0 ≤ α) (hM : M.PosSemidef)
    (hinc : ∀ S : Finset I, i ∈ S →
      partition F S + α * price M (∏ j ∈ S.erase i, F j) ≤
        partition (Function.update F i X) S)
    (hmix : Mixed F B c (Finset.univ.erase i))
    (hu_nn : ∀ j, j ≠ i → 0 ≤ u j)
    (hu_le : ∀ j, j ≠ i → u j ≤ 2 * α * c j * (M * adjusted (B j)).trace.re)
    (S : Finset I) :
    Dimers.Z (w + Dimers.row i u) S ≤ partition (Function.update F i X) S ^ 2 := by
  by_cases hi : i ∈ S
  · rw [Dimers.row_change hi]
    have h1 : Dimers.Z w S + ∑ j ∈ S.erase i, u j * Dimers.Z w ((S.erase i).erase j) ≤
        partition F S ^ 2 +
          ∑ j ∈ S.erase i,
            2 * α * c j * (M * adjusted (B j)).trace.re *
              partition F ((S.erase i).erase j) ^ 2 := by
      refine add_le_add (hZ S) (Finset.sum_le_sum fun j hj => ?_)
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hz_nn : 0 ≤ partition F ((S.erase i).erase j) ^ 2 := sq_nonneg _
      exact (mul_le_mul_of_nonneg_left (hZ _) (hu_nn j hne)).trans
        (mul_le_mul_of_nonneg_right (hu_le j hne) hz_nn)
    have hmS : Mixed F B c (S.erase i) := fun j hj =>
      hmix j (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩)
    have hproj := mixed_projection hmS hM
    have hpos_erase : 0 < partition F (S.erase i) := hG.pos (S.erase i)
    have hpos_S : 0 < partition F S := hG.pos S
    have herase_le : partition F (S.erase i) ≤ partition F S := hG.erase hi
    have hsum_le :
        ∑ j ∈ S.erase i,
            c j * (M * adjusted (B j)).trace.re * partition F ((S.erase i).erase j) ^ 2 ≤
          partition F S * price M (∏ j ∈ S.erase i, F j) := by
      have h2 := mul_le_mul_of_nonneg_left hproj hpos_erase.le
      rw [Finset.mul_sum] at h2
      have h3 : ∑ j ∈ S.erase i,
          partition F (S.erase i) *
            (c j * (M * adjusted (B j)).trace.re * partition F ((S.erase i).erase j) ^ 2 /
              partition F (S.erase i)) =
          ∑ j ∈ S.erase i,
            c j * (M * adjusted (B j)).trace.re * partition F ((S.erase i).erase j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => mul_div_cancel₀ _ hpos_erase.ne'
      rw [h3] at h2
      have hp_nn : 0 ≤ price M (∏ j ∈ S.erase i, F j) :=
        price_nonneg hM (Cone.prod _ _ fun j hj => (hmS j hj).2.1)
      exact h2.trans (mul_le_mul_of_nonneg_right herase_le hp_nn)
    have h2 :
        ∑ j ∈ S.erase i,
            2 * α * c j * (M * adjusted (B j)).trace.re *
              partition F ((S.erase i).erase j) ^ 2 ≤
          2 * partition F S * (α * price M (∏ j ∈ S.erase i, F j)) := by
      have hfactor :
          ∑ j ∈ S.erase i,
              2 * α * c j * (M * adjusted (B j)).trace.re *
                partition F ((S.erase i).erase j) ^ 2 =
            (2 * α) * ∑ j ∈ S.erase i,
              c j * (M * adjusted (B j)).trace.re *
                partition F ((S.erase i).erase j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      have h4 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 2 * α)
      linarith
    have hsq : partition F S ^ 2 +
        2 * partition F S * (α * price M (∏ j ∈ S.erase i, F j)) ≤
        (partition F S + α * price M (∏ j ∈ S.erase i, F j)) ^ 2 := by
      nlinarith [sq_nonneg (α * price M (∏ j ∈ S.erase i, F j))]
    have hp_nn : 0 ≤ α * price M (∏ j ∈ S.erase i, F j) :=
      mul_nonneg hα (price_nonneg hM (Cone.prod _ _ fun j hj => (hmS j hj).2.1))
    have h3 : (partition F S + α * price M (∏ j ∈ S.erase i, F j)) ^ 2 ≤
        partition (Function.update F i X) S ^ 2 :=
      pow_le_pow_left₀ (by linarith) (hinc S hi) 2
    linarith
  · rw [absent_update F X hi]
    have heq : Dimers.Z (w + Dimers.row i u) S = Dimers.Z w S := by
      refine Dimers.raw_eq (fun x hx y _ _ => ?_) _
      have hne : x ≠ i := fun h => hi (h ▸ hx)
      simp [Dimers.row, hne]
    rw [heq]
    exact hZ S

def mixState (F₀ F₁ : I → Weight d) (s : Finset I) (j : I) : Weight d :=
  if j ∈ s then F₁ j else F₀ j

def rowSum (s : Finset I) (u : Dimers.Weights I) : Dimers.Weights I :=
  fun i j => if i ∈ s then u i j else 0

theorem sweep {F₀ F₁ : I → Weight d} {B₀ B₁ : I → Square d} {c₀ c₁ : I → ℝ}
    {w u : Dimers.Weights I} {α : ℝ} {M : I → Square d}
    (hG₀ : Grows F₀) (hG₁ : Grows F₁)
    (hZ : ∀ S : Finset I, Dimers.Z w S ≤ partition F₀ S ^ 2)
    (hα : 0 ≤ α) (hM : ∀ i, (M i).PosSemidef)
    (hinc : ∀ i H, Cone d H →
      expected (F₀ i * H) + α * price (M i) H ≤ expected (F₁ i * H))
    (hm₀ : Mixed F₀ B₀ c₀ Finset.univ) (hm₁ : Mixed F₁ B₁ c₁ Finset.univ)
    (hu_nn : ∀ i j, i ≠ j → 0 ≤ u i j)
    (hu_le₀ : ∀ i j, i ≠ j → u i j ≤ 2 * α * c₀ j * (M i * adjusted (B₀ j)).trace.re)
    (hu_le₁ : ∀ i j, i ≠ j → u i j ≤ 2 * α * c₁ j * (M i * adjusted (B₁ j)).trace.re) :
    ∀ S : Finset I, Dimers.Z (w + u) S ≤ partition F₁ S ^ 2 := by
  suffices h : ∀ s : Finset I, ∀ S : Finset I,
      Dimers.Z (w + rowSum s u) S ≤ partition (mixState F₀ F₁ s) S ^ 2 by
    intro S
    have h1 := h Finset.univ S
    have h2 : mixState F₀ F₁ Finset.univ = F₁ := by funext j; simp [mixState]
    have h3 : rowSum Finset.univ u = u := by funext i j; simp [rowSum]
    rwa [h2, h3] at h1
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro S
    have h1 : mixState F₀ F₁ ∅ = F₀ := by funext j; simp [mixState]
    have h2 : w + rowSum ∅ u = w := by funext i j; simp [rowSum]
    rw [h1, h2]
    exact hZ S
  | @insert i s hi ih =>
    intro S
    let F := mixState F₀ F₁ s
    let B : I → Square d := fun j => if j ∈ s then B₁ j else B₀ j
    let c : I → ℝ := fun j => if j ∈ s then c₁ j else c₀ j
    have hG : Grows F := fun j => by
      dsimp only [F, mixState]; split_ifs
      · exact hG₁ j
      · exact hG₀ j
    have hupd : mixState F₀ F₁ (insert i s) = Function.update F i (F₁ i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [mixState]
      · simp [mixState, F, hj]
    have hrow : w + rowSum (insert i s) u = (w + rowSum s u) + Dimers.row i (u i) := by
      funext x y
      by_cases hx : x = i
      · subst hx; simp [rowSum, Dimers.row, hi]
      · simp [rowSum, Dimers.row, hx]
    rw [hupd, hrow]
    refine step_update (B := B) (c := c) hG ih hα (hM i) ?_ ?_
      (fun j hne => hu_nn i j hne.symm) ?_ S
    · intro T hiT
      have hFi : F i = F₀ i := by simp [F, mixState, hi]
      have hH : Cone d (∏ j ∈ T.erase i, F j) :=
        Cone.prod _ _ fun j _ => (hG j).high
      have h1 : partition F T = expected (F₀ i * ∏ j ∈ T.erase i, F j) := by
        rw [partition, ← Finset.mul_prod_erase T F hiT, hFi]
      have h2 : partition (Function.update F i (F₁ i)) T =
          expected (F₁ i * ∏ j ∈ T.erase i, F j) := by
        rw [partition, product_update F (F₁ i) hiT]
      rw [h1, h2]
      exact hinc i _ hH
    · intro j _
      dsimp only [F, B, c, mixState]
      split_ifs
      · exact hm₁ j (Finset.mem_univ j)
      · exact hm₀ j (Finset.mem_univ j)
    · intro j hne
      dsimp only [B, c]
      split_ifs
      · exact hu_le₁ i j hne.symm
      · exact hu_le₀ i j hne.symm

end Low
end Lieb
