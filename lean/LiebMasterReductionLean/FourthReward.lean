module

public import LiebMasterReductionLean.FourthMatching
public import LiebMasterReductionLean.SquareBudget
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
open Finset Real Matrix Equiv
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Fourth
open SquareTerms

variable {n : ℕ} {A : Square n}

theorem chord {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) : 0.693 * c ≤ log (1+c) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    hc (sub_nonneg.mpr hu) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_one,
    show c*2+(1-c)*1 = 1+c by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (show (0.693:ℝ) ≤ log 2 by linarith [Real.log_two_gt_d9]) hc]

theorem links_le (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) (i j) : links A i j ≤ 1 := by
  by_cases h : i = j
  · simp [links,h]
  have he := psd_edge hp i j
  simpa only [links,of_apply,ite_eq_right h,hu,Complex.one_re,one_mul] using he

theorem reward (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w j i = w i j) (hd : ∀ i, w i i = 0)
    (h : Fin n → ℝ) (hr : ∀ i, ∑ j, w i j = h i) :
    ∑ i, ∑ j, 0.3465 * links A i j * w i j / (h i + h j - w i j) ≤ log A.permanent.re := by
  have hp' : (single A).PosSemidef := hp.submatrix _
  have hd' (i) : packetP (single A) i = 1 := by
    rw [packetP,permanent_eq_elem_of_subsingleton _ 0]
    exact (congrArg Complex.re (hu i)).trans Complex.one_re
  have hpos (i) : 0 < packetP (single A) i := by rw [hd']; norm_num
  let s := univ.filter (fun e : Fin n × Fin n => 0 < w e.1 e.2)
  let b := fun e : Fin n × Fin n =>
    0.3465 * links A e.1 e.2 * w e.1 e.2 / (h e.1 + h e.2 - w e.1 e.2)
  let m := fun e : Fin n × Fin n => 0.693 * links A e.1 e.2
  have hne (e) (he : e ∈ s) : e.1 ≠ e.2 := by
    have he' := (mem_filter.mp he).2
    intro hx
    rw [hx,hd] at he'
    exact lt_irrefl _ he'
  have hnn (i j) : 0 ≤ links A i j := ite_nonneg le_rfl (sq_nonneg _)
  have hle (i j) : w i j ≤ h i :=
    (single_le_sum (f:=w i) (fun _ _ => hw _ _) (mem_univ j)).trans_eq (hr i)
  have hdpos (e) (he : e ∈ s) : 0 < h e.1 + h e.2 - w e.1 e.2 := by
    have hl := hle e.2 e.1
    rw [hs e.1 e.2] at hl
    linarith only [(mem_filter.mp he).2,hle e.1 e.2,hl]
  have hb (e) (he : e ∈ s) : 0 ≤ b e :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hnn _ _)) (hw _ _)) (hdpos e he).le
  have hh : valueLog (single A) univ = log A.permanent.re := by
    simp [valueLog,hd',value_univ,single_perm]
  rw [← hh,← Fintype.sum_prod_type' (fun i j => 0.3465 * links A i j * w i j /
    (h i + h j - w i j))]
  change ∑ e, b e ≤ _
  rw [← sum_filter_of_ne (p:=fun e : Fin n × Fin n => 0 < w e.1 e.2) (by
    intro e _ h0
    apply lt_of_le_of_ne (hw _ _)
    intro he
    exact h0 (by simp [b,← he]))]
  refine packing (fun e => w e.1 e.2) b m _ (valueLog_nonneg hp' hpos) ?_ s univ
    (fun e he => ⟨mem_univ _,mem_univ _,hne e he⟩) (fun e he => (mem_filter.mp he).2) hb ?_
  · intro e t ha hc he
    have ht : ({e.1,e.2} : Finset (Fin n)) ⊆ t := insert_subset ha (singleton_subset_iff.mpr hc)
    have hh' := valueLog_union hp' hpos (s:={e.1,e.2}) (t:=t \ {e.1,e.2}) disjoint_sdiff
    rw [union_sdiff_of_subset ht] at hh'
    refine (add_le_add_left ?_ _).trans hh'
    simpa [valueLog,hd',single_pair hp hu he,m,links,he] using chord (hnn e.1 e.2) (links_le hp hu e.1 e.2)
  intro e he
  have hl := incident_bound w hw hs hd s e (hne e he)
  rw [hr,hr] at hl
  refine (mul_le_mul_of_nonneg_left hl (hb e he)).trans_eq ?_
  unfold b m
  field_simp [(hdpos e he).ne']
  ring

end Lieb.Reduction.Fourth
