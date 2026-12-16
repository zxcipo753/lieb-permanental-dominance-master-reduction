module

public import LiebMasterReductionLean.SixthPower

/-! Weighted matching by finite averaging. At each stage some edge
pays for all the summands it deletes, including both orientations. -/
@[expose] public section
noncomputable section
open Finset Real Matrix Equiv
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Fourth

variable {I : Type} [Fintype I] [DecidableEq I]

def touches (e f : I × I) := f.1 ∈ ({e.1,e.2} : Finset I) ∨ f.2 ∈ ({e.1,e.2} : Finset I)

omit [Fintype I] in
theorem flip (e f : I × I) : touches e f ↔ touches f e := by
  simp only [touches,mem_insert,mem_singleton]
  grind

def incident (s : Finset (I × I)) (e : I × I) := s.filter (touches e)

omit [Fintype I] in
theorem paid (s : Finset (I × I)) (w b m : I × I → ℝ)
    (hw : ∀ e ∈ s, 0 < w e) 
    (h : ∀ e ∈ s, b e * ∑ f ∈ incident s e, w f ≤ w e * m e)
    (hs : s.Nonempty) : ∃ e ∈ s, ∑ f ∈ incident s e, b f ≤ m e := by
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty hs (fun e he => lt_of_le_of_lt (h e he)
    (mul_lt_mul_of_pos_left (hn e he) (hw e he)))
  simp only [incident,sum_filter,mul_sum,mul_ite,mul_zero] at hh
  rw [sum_comm] at hh
  apply hh.ne
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  rw [flip,mul_comm]

omit [Fintype I] in
theorem packing (w b m : I × I → ℝ) (L : Finset I → ℝ)
    (hl : ∀ t, 0 ≤ L t)
    (hsplit : ∀ e t, e.1 ∈ t → e.2 ∈ t → e.1 ≠ e.2 →
      m e + L (t \ {e.1,e.2}) ≤ L t)
    (s : Finset (I × I)) (t : Finset I)
    (ht : ∀ e ∈ s, e.1 ∈ t ∧ e.2 ∈ t ∧ e.1 ≠ e.2)
    (hw : ∀ e ∈ s, 0 < w e) (hb : ∀ e ∈ s, 0 ≤ b e)
    (h : ∀ e ∈ s, b e * ∑ f ∈ incident s e, w f ≤ w e * m e) :
    ∑ e ∈ s, b e ≤ L t := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · simpa using hl t
    obtain ⟨e,he,he'⟩ := paid s w b m hw h hn
    have hu : incident s e ⊆ s := filter_subset _ _
    have hee : e ∈ incident s e := mem_filter.mpr ⟨he,Or.inl (mem_insert_self _ _)⟩
    have hlt : s \ incident s e ⊂ s :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h he)).2 hee⟩
    have hh := ht e he
    rw [← sum_sdiff hu,add_comm]
    refine (add_le_add he' (ih _ hlt (t \ {e.1,e.2}) ?_ (fun f hf => hw f (hlt.1 hf))
      (fun f hf => hb f (hlt.1 hf)) ?_)).trans (hsplit e t hh.1 hh.2.1 hh.2.2)
    · intro f hf
      have h0 := ht f (hlt.1 hf)
      have hz : ¬ touches e f := fun hz => (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hlt.1 hf,hz⟩)
      exact ⟨mem_sdiff.mpr ⟨h0.1,fun h => hz (.inl h)⟩,
        mem_sdiff.mpr ⟨h0.2.1,fun h => hz (.inr h)⟩,h0.2.2⟩
    intro f hf
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hb f (hlt.1 hf))) (h f (hlt.1 hf))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hlt.1)
      (fun g hg _ => (hw g (mem_filter.mp hg).1).le)

theorem incident_bound (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w j i = w i j) (hd : ∀ i, w i i = 0)
    (s : Finset (I × I)) (e : I × I) (he : e.1 ≠ e.2) :
    ∑ f ∈ incident s e, w f.1 f.2 ≤
      2 * ((∑ k, w e.1 k) + (∑ k, w e.2 k) - w e.1 e.2) := by
  let U : Finset I := {e.1,e.2}
  have hsub : incident s e ⊆ (U ×ˢ univ) ∪ (univ ×ˢ U) := by
    intro f hf
    simpa only [mem_union,mem_product,mem_univ,and_true,true_and] using
      (show f.1 ∈ U ∨ f.2 ∈ U from (mem_filter.mp hf).2)
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw _ _)) ?_
  have hh := sum_union_inter (s₁:=U ×ˢ univ) (s₂:=univ ×ˢ U) (f:=fun f => w f.1 f.2)
  have hu : (U ×ˢ univ) ∩ (univ ×ˢ U) = U ×ˢ U := by ext; simp
  rw [hu,sum_product,sum_product,sum_product,sum_comm (s:=univ) (t:=U)] at hh
  simp only [U,sum_pair he,hd,hs e.1 e.2] at hh
  have hx (i : I) : ∑ j, w j i = ∑ j, w i j := sum_congr rfl fun j _ => hs i j
  rw [hx,hx] at hh
  linarith only [hh]

end Lieb.Reduction.Fourth
