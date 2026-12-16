module

public import LiebMasterReductionLean.FixedCost
public import LiebMasterReductionLean.Cycles

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Reveal

variable {b : ℕ} {V : Matrix (Fin b) (Fin b) ℝ}

def gibbs (V : Matrix (Fin b) (Fin b) ℝ) (g : Perm (Fin b)) :=
  (∏ i, V i (g i)) / V.permanent

theorem gibbs_law (hn : ∀ i j, 0 ≤ V i j) (hz : 0 < V.permanent) : Law (gibbs V) V := by
  refine ⟨hn,fun g => div_nonneg (Finset.prod_nonneg fun i _ => hn i (g i)) hz.le, ?_, ?_⟩
  · unfold gibbs
    rw [← Finset.sum_div, ← perm_rows, div_self hz.ne']
  intro g hg i
  apply lt_of_le_of_ne (hn i (g i))
  intro he
  rw [gibbs, Finset.prod_eq_zero (Finset.mem_univ i) he.symm, zero_div] at hg
  exact hg.false

theorem log_permanent (hn : ∀ i j, 0 ≤ V i j) (hz : 0 < V.permanent) :
    objective (gibbs V) V = Real.log V.permanent := by
  have h := gibbs_law hn hz
  rw [objective, entropy, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  have he (g : Perm (Fin b)) : gibbs V g * (∑ i, Real.log (V i (g i))) -
      gibbs V g * Real.log (gibbs V g) = gibbs V g * Real.log V.permanent := by
    rcases (h.nonneg g).eq_or_lt with he|he
    · simp [← he]
    have ht := Finset.prod_pos (s := Finset.univ) (fun i _ => h.supported g he i)
    have hm : Real.log (gibbs V g) = (∑ i, Real.log (V i (g i))) - Real.log V.permanent := by
      rw [gibbs, Real.log_div ht.ne' hz.ne', Real.log_prod (fun i _ => (h.supported g he i).ne')]
    rw [hm]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, h.total, one_mul]

def extendAway (i : Fin (b+1)) (g : Perm (Fin b)) := g.extendDomain (finSuccAboveEquiv i)

theorem extend_home (i : Fin (b+1)) (g : Perm (Fin b)) : extendAway i g i = i :=
  g.extendDomain_apply_not_subtype _ (not_not.mpr rfl)

theorem extend_off (i : Fin (b+1)) (g : Perm (Fin b)) (j : Fin b) :
    extendAway i g (i.succAbove j) = i.succAbove (g j) :=
  g.extendDomain_apply_image (finSuccAboveEquiv i) j

theorem extend_inj (i : Fin (b+1)) : Function.Injective (extendAway i) := by
  intro g t he
  apply Equiv.ext
  intro j
  exact Fin.succAbove_right_injective ((extend_off i g j).symm.trans
    ((congrArg (fun p : Perm (Fin (b+1)) => p (i.succAbove j)) he).trans (extend_off i t j)))

theorem extend_surj (i : Fin (b+1)) (g : Perm (Fin (b+1))) (hg : g i = i) :
    ∃ t, extendAway i t = g := by
  let e := finSuccAboveEquiv i
  have hm : ∀ k : Fin (b+1), g k ≠ i ↔ k ≠ i := fun k => by
    simpa only [hg] using g.injective.ne_iff (x := k) (y := i)
  let h := g.subtypePerm (p := fun x => x ≠ i) hm
  let t := e.permCongr.symm h
  refine ⟨t, ?_⟩
  apply Equiv.ext
  intro j
  refine Fin.succAboveCases (α := fun k => extendAway i t k = g k) i
    ((extend_home i _).trans hg.symm) (fun k => ?_) j
  rw [extend_off]
  change (e (e.symm (h (e k)))).val = _
  rw [e.apply_symm_apply]
  rfl

theorem fixed_minor (V : Matrix (Fin (b+1)) (Fin (b+1)) ℝ) (i : Fin (b+1)) :
    home (gibbs V) i =
      V i i * (V.submatrix i.succAbove i.succAbove).permanent / V.permanent := by
  rw [home, perm_rows (V.submatrix _ _), Finset.mul_sum, Finset.sum_div]
  symm
  refine Finset.sum_bij (fun g _ => extendAway i g) ?_ ?_ ?_ ?_
  · exact fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, extend_home i g⟩
  · exact fun _ _ _ _ he => extend_inj i he
  · intro g hg
    obtain ⟨t,ht⟩ := extend_surj i g (Finset.mem_filter.mp hg).2
    exact ⟨t,Finset.mem_univ _,ht⟩
  · intro g _
    rw [gibbs, Fin.prod_univ_succAbove _ i, extend_home]
    simp only [extend_off, submatrix_apply]

end Reveal
end Lieb
