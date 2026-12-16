module

public import LiebMasterReductionLean.Dihedral
public import LiebMasterReductionLean.Alternating

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ}

def unsigned (A : Pack a b) := prices A fun C => (modulus C).permanent

theorem maxPD_le_abs (C : Square a) : maxPD C ≤ (modulus C).permanent := by
  refine max_le (norm_perm_le _) ?_
  rw [← det_line]
  exact (line_abs_le (signLine (Fin a)) C).trans (subgroup_abs_le _ _)

theorem no_cancellation {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (ht : ∀ g, 0 ≤ term A g) : ((A.map (‖·‖)).permanent : ℂ) = A.permanent := by
  rw [perm_rows, perm_rows, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  change ((∏ i, ‖A i (g i)‖ : ℝ) : ℂ) = _
  rw [← norm_prod]
  exact norm_cast (ht g)

theorem unsigned_comparison [NeZero a] (A : Pack a b) (ht : ∀ g, 0 ≤ term A g)
    (L : Matrix (Fin b) (Fin b) ℝ) (hn : ∀ i j, 0 ≤ L i j)
    (hl : ∀ i j, L i j ≤ unsigned A i j) : (L.permanent : ℂ) ≤ A.permanent := by
  have h := subgroup_abs_le (wreath a b) A
  rw [abs_expansion] at h
  exact (cast_mono ((perm_mono hn hl).trans h)).trans (no_cancellation A ht).le

theorem alternating_noncancelling {A : Pack 4 b} (hA : A.PosSemidef)
    (ht : ∀ g, 0 ≤ term A g) (χ : A4 →* ℂ) :
    let M := prices A (lineSum χ)
    quarticChain A M (alternatingPrice A M) := by
  intro M
  obtain ⟨h₁,h₂,h₃⟩ := alternating_comparisons hA χ
  refine ⟨h₁,h₂,h₃,unsigned_comparison A ht _ ?_ ?_⟩
  · intro i j
    change 0 ≤ if i = j then max (packetQ A i) (M i i).re else ‖M i j‖
    split
    · exact (packetQ_nonneg hA i).trans (le_max_left _ _)
    · exact norm_nonneg _
  · intro i j
    have h : ‖M i j‖ ≤ unsigned A i j :=
      (line_abs_le χ (block A i j)).trans (subgroup_abs_le _ _)
    change (if i = j then max (packetQ A i) (M i i).re else ‖M i j‖) ≤ _
    split
    · subst j
      refine max_le ?_ ((Complex.re_le_norm _).trans h)
      have hp : packetP A i ≤ unsigned A i i :=
        (Complex.re_le_norm _).trans (norm_perm_le _)
      exact (packet_sandwich hA i).2.trans hp
    · exact h

theorem pairs_noncancelling {A : Pack 4 b} (hA : A.PosSemidef)
    (ht : ∀ g, 0 ≤ term A g) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hA
  exact ⟨h₁,h₂,h₃,unsigned_comparison A ht _
    (fun i j => Finset.sum_nonneg (s := Finset.univ) fun g _ => norm_nonneg (term (block A i j) (g : D8).val))
    (fun i j => subgroup_abs_le D8 (block A i j))⟩

theorem moving_noncancelling {A : Pack 5 b} (hA : A.PosSemidef)
    (ht : ∀ g, 0 ≤ term A g) (d : Fin b → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ packetP A i) :
    ((movingMax A d).permanent : ℂ) ≤ A.permanent := by
  refine unsigned_comparison A ht _ ?_ ?_
  · intro i j
    change 0 ≤ if i = j then d i else maxPD (block A i j)
    split
    · exact (hd _).1
    · exact (norm_nonneg _).trans (le_max_left _ _)
  · intro i j
    change (if i = j then d i else maxPD (block A i j)) ≤ _
    refine le_trans ?_ (maxPD_le_abs (block A i j))
    split
    · subst j
      exact (hd i).2.trans (pd_diag hA i).ge
    · exact le_rfl

theorem quintic_noncancelling {A : Pack 5 b} (hA : A.PosSemidef)
    (ht : ∀ g, 0 ≤ term A g) :
    fifthChain A (fifthDiag A) ∧
    ∀ d : Fin b → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ allowance A i) →
      ((movingMax A d).permanent : ℂ) ≤ A.permanent := by
  refine ⟨⟨fifth_first _, moving_noncancelling hA ht _ ?_⟩, fun d hd =>
    moving_noncancelling hA ht d fun i => ⟨(hd i).1, (hd i).2.trans (allowance_le_p hA i)⟩⟩
  exact fun i => ⟨fifth_nonneg _, (fifth_le_maxPD _).trans (pd_diag hA i).le⟩

end Lieb
