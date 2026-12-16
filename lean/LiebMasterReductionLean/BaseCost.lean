module
public import LiebMasterReductionLean.LocalComparisons

/-! An obstruction to bases that distribute the observations across
several orbits. A single choice of invariant row weights works for
all determining tuples, regardless of length. -/
@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] {H : Subgroup (Perm I)}

def ExpensiveBases (H : Subgroup (Perm I)) : Prop :=
  ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ (g : H) i, c (g.val i) = c i) ∧
    ∀ k (b : Fin k → I), Determines H b → ∑ i, c i < 4 * ∑ j, c (b j)

namespace BaseCost
private theorem estimate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a → 0 < b) : a - b ≤ a * (log a - log b) := by
  rcases ha.eq_or_lt with h|h
  · simpa [← h] using hb
  have hy := hp h
  have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) ha
  rw [log_div hy.ne' h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at e
  linarith

theorem separator (P : I → I → ℝ) (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    (w : H → ℝ) (hw : ∀ g, 0 ≤ w g) (he : ∀ g, w g ^ 4 ≤ ∏ i, P i (g.val i))
    (hm : 1 < ∑ g, w g) : ExpensiveBases H := by
  let d (i : I) := ∑ g : H, w g * (-log (P i (g.val i)))
  have dn (i : I) : 0 ≤ d i := by
    apply Finset.sum_nonneg
    intro g _
    apply mul_nonneg (hw g)
    apply neg_nonneg.mpr
    exact log_nonpos (hn _ _)
      ((Finset.single_le_sum (f := P i) (fun j _ => hn _ _) (Finset.mem_univ _)).trans_eq (hs i))
  have pos (g : H) (hg : 0 < w g) (i : I) : 0 < P i (g.val i) := by
    apply lt_of_le_of_ne (hn _ _)
    intro h
    have h0 := Finset.prod_eq_zero (s := Finset.univ) (f := fun j => P j (g.val j))
      (Finset.mem_univ i) h.symm
    exact (pow_pos hg 4).not_ge ((he g).trans_eq h0)
  let E := ∑ g, w g * (-log (w g))
  have total : ∑ i, d i ≤ 4 * E := by
    unfold d E
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← Finset.mul_sum,Finset.sum_neg_distrib]
    rcases (hw g).eq_or_lt with h|h
    · simp [← h]
    have hl := log_le_log (pow_pos h 4) (he g)
    rw [log_pow,log_prod (fun i _ => (pos g h i).ne')] at hl
    push_cast at hl
    nlinarith only [mul_le_mul_of_nonneg_left hl h.le]
  have large (k : ℕ) (b : Fin k → I) (hb : Determines H b) : E < ∑ j, d (b j) := by
    let f (g : H) : Fin k → I := fun r => g.val (b r)
    let v (g : H) := ∏ j, P (b j) (g.val (b j))
    have mass : ∑ g, v g ≤ 1 := by
      have h : (∑ y : Fin k → I, ∏ r, P (b r) (y r)) = 1 := by
        rw [← Fintype.prod_sum]
        simp [hs]
      refine le_trans ?_ h.le
      exact Finset.sum_le_sum_of_injOn f hb.injOn (Finset.subset_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => Finset.prod_nonneg fun _ _ => hn _ _)
    have diff : ∑ g, (w g - v g) ≤ ∑ j, d (b j) - E := by
      unfold d E
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))),← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [← Finset.mul_sum,Finset.sum_neg_distrib]
      rcases (hw g).eq_or_lt with h|h
      · have hv : 0 ≤ v g := Finset.prod_nonneg fun _ _ => hn _ _
        simpa [← h] using hv
      have hv : 0 < v g := Finset.prod_pos fun j _ => pos g h _
      have er := estimate (hw g) hv.le (fun _ => hv)
      unfold v at er ⊢
      rw [log_prod (fun i _ => (pos g h _).ne')] at er
      linarith
    rw [Finset.sum_sub_distrib] at diff
    linarith
  let c (i : I) := ∑ x : H, d (x.val i)
  refine ⟨c,fun _ => Finset.sum_nonneg fun _ _ => dn _,?_,?_⟩
  · intro g i
    exact Equiv.sum_comp (Equiv.mulRight g) fun x : H => d (x.val i)
  intro k b hb
  unfold c
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (Fin k))),Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro x _
  rw [Equiv.sum_comp x.val d]
  refine total.trans_lt (mul_lt_mul_of_pos_left (large k (fun j => x.val (b j)) ?_) (by norm_num))
  exact fun g h heq => mul_right_cancel (show g*x = h*x from hb heq)

end BaseCost
end Lieb.Reduction
