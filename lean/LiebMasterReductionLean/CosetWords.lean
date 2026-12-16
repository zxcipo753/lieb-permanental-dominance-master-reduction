module

public import LiebMasterReductionLean.Alternating
public import LiebMasterReductionLean.RowBound

/-!
# Coset word-count frame bounds for Section 6.3 (`CosetWords`)

Certifies by exact finite enumeration (`decide +kernel`) on `Fin 3 → Fin 3` and `Fin 4 → Fin 4`
that the raw symmetric coset majorants for `C_3 ◁ S_3`, `V_4 ◁ S_4`, and the cubic standard
representation `(2, 1)` have squared frame at most the product of squared row norms, and proves
the `(33/32)^(1/5)` fifth-norm frame for `A_4 ◁ S_4`.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace CosetWords

/-- Word weight `W(C, w) = ∏ r, ‖C r (w r)‖^2`. -/
def wordWeight {a : ℕ} (C : Square a) (w : Fin a → Fin a) : ℝ :=
  ∏ r, ‖C r (w r)‖ ^ 2

lemma wordWeight_nonneg {a : ℕ} (C : Square a) (w : Fin a → Fin a) : 0 ≤ wordWeight C w :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

lemma sum_wordWeight_eq_prod_rowEnergy {a : ℕ} (C : Square a) :
    ∑ w : Fin a → Fin a, wordWeight C w = ∏ r : Fin a, rowEnergy C r := by
  unfold wordWeight rowEnergy
  symm
  exact Fintype.prod_sum (fun r s => ‖C r s‖ ^ 2)

/-- Complement of a word `w` with respect to two permutations `g, h`. -/
def compWord {a : ℕ} (g h : Perm (Fin a)) (w : Fin a → Fin a) : Fin a → Fin a :=
  fun r => if w r = g r then h r else g r

lemma wordWeight_mul_comp {a : ℕ} (C : Square a) (g h : Perm (Fin a)) (w : Fin a → Fin a)
    (hw : ∀ r, w r = g r ∨ w r = h r) :
    wordWeight C w * wordWeight C (compWord g h w) = (‖term C g‖ * ‖term C h‖) ^ 2 := by
  unfold wordWeight term compWord
  rw [← Finset.prod_mul_distrib, norm_prod, norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun r _ => ?_
  rcases hw r with hr | hr
  · rw [hr, ite_eq_left rfl, mul_pow]
  · by_cases heq : g r = h r
    · rw [hr, ← heq, ite_eq_left rfl, mul_pow]
    · rw [hr, ite_eq_right (Ne.symm heq), mul_pow, mul_comm]

lemma term_prod_le_word_avg {a : ℕ} (C : Square a) (g h : Perm (Fin a))
    (S : Finset (Fin a → Fin a))
    (hS_sub : ∀ w ∈ S, ∀ r, w r = g r ∨ w r = h r)
    (hS_comp : ∀ w ∈ S, compWord g h w ∈ S)
    (hS_inv : ∀ w ∈ S, compWord g h (compWord g h w) = w) :
    (S.card : ℝ) * (‖term C g‖ * ‖term C h‖) ≤ ∑ w ∈ S, wordWeight C w := by
  have hpair : ∀ w ∈ S, 2 * (‖term C g‖ * ‖term C h‖) ≤ wordWeight C w + wordWeight C (compWord g h w) := by
    intro w hw
    have hmul := wordWeight_mul_comp C g h w (hS_sub w hw)
    have h1 : 0 ≤ wordWeight C w := wordWeight_nonneg C w
    have h2 : 0 ≤ wordWeight C (compWord g h w) := wordWeight_nonneg C _
    have hsq := sq_nonneg (Real.sqrt (wordWeight C w) - Real.sqrt (wordWeight C (compWord g h w)))
    have hge : 2 * Real.sqrt (wordWeight C w * wordWeight C (compWord g h w)) ≤
        wordWeight C w + wordWeight C (compWord g h w) := by
      rw [Real.sqrt_mul h1]
      nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
    rw [hmul, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hge
    exact hge
  have hsum : ∑ w ∈ S, (2 * (‖term C g‖ * ‖term C h‖)) ≤
      ∑ w ∈ S, (wordWeight C w + wordWeight C (compWord g h w)) :=
    Finset.sum_le_sum hpair
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  have hbij : ∑ w ∈ S, wordWeight C (compWord g h w) = ∑ w ∈ S, wordWeight C w := by
    refine Finset.sum_bij (fun w _ => compWord g h w) hS_comp ?_ ?_ (fun _ _ => rfl)
    · intro w1 hw1 w2 hw2 heq
      have := congrArg (compWord g h) heq
      rwa [hS_inv w1 hw1, hS_inv w2 hw2] at this
    · intro w hw
      exact ⟨compWord g h w, hS_comp w hw, hS_inv w hw⟩
  rw [hbij] at hsum
  linarith

/-- Normal subgroup predicate for `C_3 ◁ S_3` (even permutations of `Fin 3`). -/
def inC3 (g : Perm (Fin 3)) : Bool := decide (Perm.sign g = 1)

/-- Normal subgroup predicate for `V_4 ◁ S_4` (identity and double transpositions). -/
def inV4 (g : Perm (Fin 4)) : Bool :=
  decide (g = 1 ∨ (g * g = 1 ∧ ∀ i : Fin 4, g i ≠ i))

/-- Image cardinality of a word `w : Fin a → Fin a`. -/
def imgCard {a : ℕ} (w : Fin a → Fin a) : ℕ :=
  (Finset.univ.image w).card

/-- Retained mixed words `S(g, h)` with exactly `a - 1` distinct outputs. -/
def mixSet {a : ℕ} (g h : Perm (Fin a)) : Finset (Fin a → Fin a) :=
  Finset.univ.filter fun w => (∀ r, w r = g r ∨ w r = h r) ∧ imgCard w = a - 1

/-- Master finite certificate for `C_3 ◁ S_3` (`18` words, `|mixSet| = 6`, multiplicity `≤ 6`). -/
theorem c3Words_cert :
    (∀ g h : Perm (Fin 3), g ≠ h → inC3 (g⁻¹ * h) = true →
      (mixSet g h).card = 6 ∧
      (∀ w ∈ mixSet g h, compWord g h w ∈ mixSet g h ∧ compWord g h (compWord g h w) = w)) ∧
    (∀ w : Fin 3 → Fin 3, imgCard w ≠ 3 →
      (((Finset.univ ×ˢ Finset.univ).filter fun p : Perm (Fin 3) × Perm (Fin 3) =>
        p.1 ≠ p.2 ∧ inC3 (p.1⁻¹ * p.2) = true).filter fun p => w ∈ mixSet p.1 p.2).card ≤ 6) := by
  decide +kernel

/-- Master finite certificate for `V_4 ◁ S_4` (`144` words, `|mixSet| = 8`, multiplicity `≤ 8`). -/
theorem v4Words_cert :
    (∀ g h : Perm (Fin 4), g ≠ h → inV4 (g⁻¹ * h) = true →
      (mixSet g h).card = 8 ∧
      (∀ w ∈ mixSet g h, compWord g h w ∈ mixSet g h ∧ compWord g h (compWord g h w) = w)) ∧
    (∀ w : Fin 4 → Fin 4, imgCard w ≠ 4 →
      (((Finset.univ ×ˢ Finset.univ).filter fun p : Perm (Fin 4) × Perm (Fin 4) =>
        p.1 ≠ p.2 ∧ inV4 (p.1⁻¹ * p.2) = true).filter fun p => w ∈ mixSet p.1 p.2).card ≤ 8) := by
  decide +kernel

/-- Master combinatorial-to-analytic transfer: whenever `pairs` has constant `|mixSet| = k > 0`,
involution closure, and non-bijective word multiplicity `≤ k`, the coset-pair sum plus bijection sum
is at most `∏ r, rowEnergy C r`. -/
lemma coset_pair_bound {a : ℕ} (C : Square a) (inN : Perm (Fin a) → Bool) (k : ℕ) (hk : 0 < k)
    (hpair : ∀ g h : Perm (Fin a), g ≠ h → inN (g⁻¹ * h) = true →
      (mixSet g h).card = k ∧
      (∀ w ∈ mixSet g h, compWord g h w ∈ mixSet g h ∧ compWord g h (compWord g h w) = w))
    (hmult : ∀ w : Fin a → Fin a, imgCard w ≠ a →
      (((Finset.univ ×ˢ Finset.univ).filter fun p : Perm (Fin a) × Perm (Fin a) =>
        p.1 ≠ p.2 ∧ inN (p.1⁻¹ * p.2) = true).filter fun p => w ∈ mixSet p.1 p.2).card ≤ k) :
    (∑ g : Perm (Fin a), ‖term C g‖ ^ 2) +
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Perm (Fin a) × Perm (Fin a) =>
      p.1 ≠ p.2 ∧ inN (p.1⁻¹ * p.2) = true), ‖term C p.1‖ * ‖term C p.2‖) ≤
    ∏ r : Fin a, rowEnergy C r := by
  set pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : Perm (Fin a) × Perm (Fin a) =>
    p.1 ≠ p.2 ∧ inN (p.1⁻¹ * p.2) = true
  have hk_r : (0 : ℝ) < k := by exact_mod_cast hk
  have hbij_le : ∑ g : Perm (Fin a), ‖term C g‖ ^ 2 ≤
      ∑ w ∈ Finset.univ.filter (fun w : Fin a → Fin a => imgCard w = a), wordWeight C w := by
    have hinj : Function.Injective (fun g : Perm (Fin a) => (g : Fin a → Fin a)) := DFunLike.coe_injective
    refine Finset.sum_le_sum_of_injOn (fun g : Perm (Fin a) => (g : Fin a → Fin a)) hinj.injOn ?_ ?_
      (fun w _ _ => wordWeight_nonneg C w)
    · intro w hw
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold imgCard
      rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
    · intro g _
      unfold wordWeight term
      rw [norm_prod, ← Finset.prod_pow]
  have hoff_le : ∑ p ∈ pairs, ‖term C p.1‖ * ‖term C p.2‖ ≤
      ∑ w ∈ Finset.univ.filter (fun w : Fin a → Fin a => imgCard w ≠ a), wordWeight C w := by
    by_cases ha0 : a = 0
    · subst ha0
      have hp_empty : pairs = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
        (Finset.mem_filter.mp hp).2.1 (Subsingleton.elim p.1 p.2)
      rw [hp_empty, Finset.sum_empty]
      exact Finset.sum_nonneg fun w _ => wordWeight_nonneg C w
    have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    have h1 : (k : ℝ) * ∑ p ∈ pairs, ‖term C p.1‖ * ‖term C p.2‖ ≤
        ∑ p ∈ pairs, ∑ w ∈ mixSet p.1 p.2, wordWeight C w := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := (Finset.mem_filter.mp hp).2
      obtain ⟨hcard, hcl⟩ := hpair p.1 p.2 hp'.1 hp'.2
      have hsub : ∀ w ∈ mixSet p.1 p.2, ∀ r, w r = p.1 r ∨ w r = p.2 r :=
        fun w hw => (Finset.mem_filter.mp hw).2.1
      have hle := term_prod_le_word_avg C p.1 p.2 (mixSet p.1 p.2) hsub
        (fun w hw => (hcl w hw).1) (fun w hw => (hcl w hw).2)
      rwa [hcard] at hle
    have hswap : ∑ p ∈ pairs, ∑ w ∈ mixSet p.1 p.2, wordWeight C w =
        ∑ w ∈ Finset.univ.filter (fun w : Fin a → Fin a => imgCard w ≠ a),
          ((pairs.filter fun p => w ∈ mixSet p.1 p.2).card : ℝ) * wordWeight C w := by
      trans ∑ p ∈ pairs, ∑ w ∈ Finset.univ.filter (fun w : Fin a → Fin a => imgCard w ≠ a),
          if w ∈ mixSet p.1 p.2 then wordWeight C w else 0
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hw => ⟨by have := (Finset.mem_filter.mp hw).2.2; omega, hw⟩, And.right⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ w ∈ Finset.univ.filter (fun w : Fin a → Fin a => imgCard w ≠ a),
        ((pairs.filter fun p => w ∈ mixSet p.1 p.2).card : ℝ) * wordWeight C w ≤
        (k : ℝ) * ∑ w ∈ Finset.univ.filter (fun w : Fin a → Fin a => imgCard w ≠ a), wordWeight C w := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hne := (Finset.mem_filter.mp hw).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult w hne) (wordWeight_nonneg C w)
    exact le_of_mul_le_mul_left (h1.trans (hswap.le.trans h2)) hk_r
  rw [← sum_wordWeight_eq_prod_rowEnergy]
  have hpart : (∑ w ∈ Finset.univ.filter (fun w : Fin a → Fin a => imgCard w = a), wordWeight C w) +
      (∑ w ∈ Finset.univ.filter (fun w : Fin a → Fin a => imgCard w ≠ a), wordWeight C w) =
      ∑ w : Fin a → Fin a, wordWeight C w :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin a → Fin a => imgCard w = a) _
  linarith

/-- Raw squared Euclidean frame for `C_3 ◁ S_3`: `∑_{g, h : g⁻¹*h ∈ C_3} ‖term C g‖ * ‖term C h‖ ≤ ∏ rowEnergy`. -/
theorem c3_raw_frame (C : Square 3) :
    (∑ g : Perm (Fin 3), ∑ h ∈ Finset.univ.filter (fun h => inC3 (g⁻¹ * h) = true),
      ‖term C g‖ * ‖term C h‖) ≤ ∏ r : Fin 3, rowEnergy C r := by
  have hbound := coset_pair_bound C inC3 6 (by norm_num) c3Words_cert.1 c3Words_cert.2
  refine le_trans (le_of_eq ?_) hbound
  have h1 : (∑ g : Perm (Fin 3), ∑ h ∈ Finset.univ.filter (fun h => inC3 (g⁻¹ * h) = true),
      ‖term C g‖ * ‖term C h‖) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Perm (Fin 3) × Perm (Fin 3) => inC3 (p.1⁻¹ * p.2) = true),
        ‖term C p.1‖ * ‖term C p.2‖ := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_filter]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun p : Perm (Fin 3) × Perm (Fin 3) => p.1 = p.2)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p1 hp1 p2 hp2 heq
      have h1' := (Finset.mem_filter.mp hp1).2
      have h2' := (Finset.mem_filter.mp hp2).2
      exact Prod.ext heq (h1'.symm.trans (heq.trans h2'))
    · intro g _
      refine ⟨(g, g), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩, rfl⟩, rfl⟩
      simp [inC3]
    · intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      rw [heq, sq]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp [and_comm]

/-- Raw squared Euclidean frame for `V_4 ◁ S_4`: `∑_{g, h : g⁻¹*h ∈ V_4} ‖term C g‖ * ‖term C h‖ ≤ ∏ rowEnergy`. -/
theorem v4_raw_frame (C : Square 4) :
    (∑ g : Perm (Fin 4), ∑ h ∈ Finset.univ.filter (fun h => inV4 (g⁻¹ * h) = true),
      ‖term C g‖ * ‖term C h‖) ≤ ∏ r : Fin 4, rowEnergy C r := by
  have hbound := coset_pair_bound C inV4 8 (by norm_num) v4Words_cert.1 v4Words_cert.2
  refine le_trans (le_of_eq ?_) hbound
  have h1 : (∑ g : Perm (Fin 4), ∑ h ∈ Finset.univ.filter (fun h => inV4 (g⁻¹ * h) = true),
      ‖term C g‖ * ‖term C h‖) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Perm (Fin 4) × Perm (Fin 4) => inV4 (p.1⁻¹ * p.2) = true),
        ‖term C p.1‖ * ‖term C p.2‖ := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_filter]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun p : Perm (Fin 4) × Perm (Fin 4) => p.1 = p.2)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p1 hp1 p2 hp2 heq
      have h1' := (Finset.mem_filter.mp hp1).2
      have h2' := (Finset.mem_filter.mp hp2).2
      exact Prod.ext heq (h1'.symm.trans (heq.trans h2'))
    · intro g _
      refine ⟨(g, g), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩, rfl⟩, rfl⟩
      simp [inV4]
    · intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      rw [heq, sq]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp [and_comm]

/-- Exact squared off-diagonal price of the cubic standard `(2, 1)` representation:
`(1/4) * ∑_{g, h ∈ S_3} star (term C g) * term C h * (#Fix(g⁻¹*h) - 1)`. -/
def cubicStdSq (C : Square 3) : ℝ :=
  (1 / 4 : ℝ) * (∑ g : Perm (Fin 3), ∑ h : Perm (Fin 3),
    star (term C g) * term C h *
      (((Finset.univ.filter fun i : Fin 3 => (g⁻¹ * h) i = i).card : ℝ) - 1)).re

lemma cubicStdSq_le_rowProd (C : Square 3) :
    cubicStdSq C ≤ ∏ r : Fin 3, rowEnergy C r := by
  refine le_trans ?_ (c3_raw_frame C)
  unfold cubicStdSq
  have hterm : ∀ g h : Perm (Fin 3),
      (1 / 4 : ℝ) * (star (term C g) * term C h *
        (((Finset.univ.filter fun i : Fin 3 => (g⁻¹ * h) i = i).card : ℝ) - 1)).re ≤
      if inC3 (g⁻¹ * h) = true then ‖term C g‖ * ‖term C h‖ else 0 := by
    intro g h
    have hre : (star (term C g) * term C h *
        (((Finset.univ.filter fun i : Fin 3 => (g⁻¹ * h) i = i).card : ℝ) - 1 : ℂ)).re =
        (star (term C g) * term C h).re *
          (((Finset.univ.filter fun i : Fin 3 => (g⁻¹ * h) i = i).card : ℝ) - 1) := by
      have hcast : (((Finset.univ.filter fun i : Fin 3 => (g⁻¹ * h) i = i).card : ℝ) - 1 : ℂ) =
          ((((Finset.univ.filter fun i : Fin 3 => (g⁻¹ * h) i = i).card : ℝ) - 1 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hcoeff : ∀ k : Perm (Fin 3),
        (inC3 k = false → (Finset.univ.filter fun i : Fin 3 => k i = i).card = 1) ∧
        (inC3 k = true → (Finset.univ.filter fun i : Fin 3 => k i = i).card = 3 ∨
          (Finset.univ.filter fun i : Fin 3 => k i = i).card = 0) := by
      decide
    have hnorm : |(star (term C g) * term C h).re| ≤ ‖term C g‖ * ‖term C h‖ := by
      calc |(star (term C g) * term C h).re| ≤ ‖star (term C g) * term C h‖ := Complex.abs_re_le_norm _
        _ = ‖term C g‖ * ‖term C h‖ := by rw [norm_mul, norm_star]
    cases hin : inC3 (g⁻¹ * h) with
    | false =>
      rw [ite_eq_right (by decide)]
      have h1 := (hcoeff (g⁻¹ * h)).1 hin
      rw [hre, h1]; norm_num
    | true =>
      rw [ite_eq_left rfl, hre]
      rcases (hcoeff (g⁻¹ * h)).2 hin with h3 | h0
      · rw [h3]
        have h3r : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
        rw [h3r]
        have := (abs_le.mp hnorm).2
        linarith [mul_nonneg (norm_nonneg (term C g)) (norm_nonneg (term C h))]
      · rw [h0]
        have h0r : ((0 : ℕ) : ℝ) - 1 = -1 := by norm_num
        rw [h0r]
        have := (abs_le.mp hnorm).1
        linarith [mul_nonneg (norm_nonneg (term C g)) (norm_nonneg (term C h))]
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Complex.re_sum, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_le_sum fun h _ => hterm g h

/-- Unsigned even and odd sums for `N = A_4 ◁ S_4`. -/
def evenAbs (C : Square 4) : ℝ := ∑ g : A4, ‖term C g.val‖
def oddAbs (C : Square 4) : ℝ := ∑ g ∈ Finset.univ.filter (fun g : Perm (Fin 4) => Perm.sign g ≠ 1), ‖term C g‖

lemma oddAbs_le_rows (C : Square 4) : oddAbs C ≤ ∏ r : Fin 4, Real.sqrt (rowEnergy C r) := by
  let s01 : Perm (Fin 4) := Equiv.swap 0 1
  let C' : Square 4 := Matrix.of fun r c => C r (s01 c)
  have hrow : ∀ r : Fin 4, rowEnergy C' r = rowEnergy C r := fun r => by
    unfold rowEnergy C'
    simp only [of_apply]
    exact Equiv.sum_comp s01 (fun c => ‖C r c‖ ^ 2)
  have heq : oddAbs C = evenAbs C' := by
    unfold oddAbs evenAbs
    refine Finset.sum_bij (fun g hg => ⟨s01 * g, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · have hne := (Finset.mem_filter.mp hg).2
      change Perm.sign (s01 * g) = 1
      rw [map_mul, Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
      rcases Int.units_eq_one_or (Perm.sign g) with h1 | hm1
      · exact absurd h1 hne
      · rw [hm1]; rfl
    · intro g1 _ g2 _ h
      have hval : s01 * g1 = s01 * g2 := congrArg Subtype.val h
      exact mul_left_cancel hval
    · intro k _
      refine ⟨s01 * k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
      · rw [map_mul, k.property, Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
        decide
      · simp [← mul_assoc, s01]
    · intro g _
      unfold term C'
      simp only [of_apply, Perm.mul_apply]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [s01]
  rw [heq]
  unfold evenAbs
  have h := alternating_rows C'
  simpa only [hrow] using h

lemma even_add_odd_le_rows (C : Square 4) :
    evenAbs C + oddAbs C ≤ (3 / 2 : ℝ) * ∏ r : Fin 4, Real.sqrt (rowEnergy C r) := by
  have hsum : evenAbs C + oddAbs C = Rows.per (fun i j => ‖C i j‖) := by
    unfold evenAbs oddAbs
    have hperm : ∀ g : Perm (Fin 4), ∏ i, Matrix.of (fun i j => ‖C i j‖) (g i) i = ‖term C g⁻¹‖ := by
      intro g
      unfold term
      rw [norm_prod]
      refine (Finset.prod_congr rfl fun i _ => ?_).trans (Equiv.prod_comp g (fun r => ‖C r (g⁻¹ r)‖))
      simp
    have htot : Rows.per (fun i j => ‖C i j‖) = ∑ g : Perm (Fin 4), ‖term C g‖ := by
      unfold Rows.per Matrix.permanent
      simp_rw [hperm]
      exact Equiv.sum_comp (Equiv.inv (Perm (Fin 4))) (fun g => ‖term C g‖)
    rw [htot]
    have hev : ∑ g : A4, ‖term C g.val‖ =
        ∑ g ∈ Finset.univ.filter (fun g : Perm (Fin 4) => Perm.sign g = 1), ‖term C g‖ := by
      refine Finset.sum_bij (fun g _ => g.val) (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.property⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun g hg => ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hev]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : Perm (Fin 4) => Perm.sign g = 1) _
  rw [hsum]
  have htb := Rows.table_bound (n := 4) (fun i j => ‖C i j‖) (fun _ _ => norm_nonneg _)
  have hper_nn : 0 ≤ Rows.per (fun i j => ‖C i j‖) := Rows.row_product _ (fun _ _ => norm_nonneg _)
  have hprod_nn : 0 ≤ ∏ r : Fin 4, Real.sqrt (rowEnergy C r) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsq : (∏ r : Fin 4, Real.sqrt (rowEnergy C r)) ^ 2 = ∏ r : Fin 4, Rows.energy (fun j => ‖C r j‖) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Real.sq_sqrt (energy_nonneg C r)]; rfl
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hprod_nn)
  rw [mul_pow, hsq]
  norm_num [Nat.factorial] at htb ⊢
  linarith

/-- Raw fifth-norm frame for `A_4 ◁ S_4`: `evenAbs^5 + oddAbs^5 ≤ (33/32) * (∏ rowEnergy)^(5/2)`. -/
theorem a4_fifth_frame (C : Square 4) :
    evenAbs C ^ 5 + oddAbs C ^ 5 ≤
      (33 / 32 : ℝ) * (∏ r : Fin 4, Real.sqrt (rowEnergy C r)) ^ 5 := by
  set R := ∏ r : Fin 4, Real.sqrt (rowEnergy C r)
  have hR_nn : 0 ≤ R := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hx0 : 0 ≤ evenAbs C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hy0 : 0 ≤ oddAbs C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hx1 : evenAbs C ≤ R := alternating_rows C
  have hy1 : oddAbs C ≤ R := oddAbs_le_rows C
  have hxy : evenAbs C + oddAbs C ≤ 3 / 2 * R := even_add_odd_le_rows C
  rcases hR_nn.eq_or_lt with hR0 | hRpos
  · have hx : evenAbs C = 0 := le_antisymm (hR0 ▸ hx1) hx0
    have hy : oddAbs C = 0 := le_antisymm (hR0 ▸ hy1) hy0
    rw [hx, hy, ← hR0]; norm_num
  · set x := evenAbs C / R
    set y := oddAbs C / R
    have hx_0 : 0 ≤ x := div_nonneg hx0 hRpos.le
    have hy_0 : 0 ≤ y := div_nonneg hy0 hRpos.le
    have hx_1 : x ≤ 1 := (div_le_one hRpos).mpr hx1
    have hy_1 : y ≤ 1 := (div_le_one hRpos).mpr hy1
    have hsum : x + y ≤ 3 / 2 := by
      dsimp only [x, y]; rw [← add_div, div_le_iff₀ hRpos]; linarith
    have h5 : x ^ 5 + y ^ 5 ≤ 33 / 32 := by
      rcases le_total (x + y) 1 with h1 | h1
      · have hle : x ^ 5 + y ^ 5 ≤ (x + y) ^ 5 := by
          have : 0 ≤ 5 * x * y * (x ^ 3 + 2 * x ^ 2 * y + 2 * x * y ^ 2 + y ^ 3) := by positivity
          linarith
        have hp : (x + y) ^ 5 ≤ 1 ^ 5 := pow_le_pow_left₀ (by linarith) h1 5
        linarith
      · set s := x + y - 1
        have hs0 : 0 ≤ s := by linarith
        have hs1 : s ≤ 1 / 2 := by linarith
        set u := 1 - x
        set v := 1 - y
        have hu0 : 0 ≤ u := by linarith
        have hv0 : 0 ≤ v := by linarith
        have hfac : (1 + s ^ 5) - (x ^ 5 + y ^ 5) =
            5 * u * v * (4 * s ^ 3 + 6 * s ^ 2 * (u + v) + 2 * s * (2 * u ^ 2 + 3 * u * v + 2 * v ^ 2) +
              (u ^ 3 + 2 * u ^ 2 * v + 2 * u * v ^ 2 + v ^ 3)) := by
          have hx_eq : x = s + v := by dsimp only [s, u, v]; ring
          have hy_eq : y = s + u := by dsimp only [s, u, v]; ring
          have h1_eq : (1 : ℝ) = s + u + v := by dsimp only [s, u, v]; ring
          rw [hx_eq, hy_eq]
          have hcheck : (s + u + v) ^ 5 + s ^ 5 - ((s + v) ^ 5 + (s + u) ^ 5) =
              5 * u * v * (4 * s ^ 3 + 6 * s ^ 2 * (u + v) + 2 * s * (2 * u ^ 2 + 3 * u * v + 2 * v ^ 2) +
                (u ^ 3 + 2 * u ^ 2 * v + 2 * u * v ^ 2 + v ^ 3)) := by ring
          rw [← h1_eq] at hcheck
          linarith
        have hpos_diff : 0 ≤ (1 + s ^ 5) - (x ^ 5 + y ^ 5) := by rw [hfac]; positivity
        have hs5 : s ^ 5 ≤ (1 / 2) ^ 5 := pow_le_pow_left₀ hs0 hs1 5
        norm_num at hs5
        linarith
    have heq : evenAbs C ^ 5 + oddAbs C ^ 5 = (x ^ 5 + y ^ 5) * R ^ 5 := by
      dsimp only [x, y]; field_simp [hRpos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right h5 (pow_nonneg hRpos.le 5)

end CosetWords
end Lieb
