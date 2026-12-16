module

public import LiebMasterReductionLean.EvenCutCosets

/-!
# Equal parity sums in low rank

If twice the rank is smaller than the degree, each coloring has two
equally colored letters on the same side. Their swap pairs the odd
and even terms without changing the crossing number.
-/

@[expose] public section
noncomputable section
open Matrix Equiv Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Crossing

variable {I J D : Type} [Fintype I] [Fintype J] [DecidableEq D] [Fintype D]

theorem pair_sum {t : Perm D → ℂ} {v : Perm D} (hv : Perm.sign v = -1)
    (he : ∀ g, t (g*v) = t g) :
    2 * (∑ g : alternatingGroup D, t g.val) = ∑ g, t g := by
  let f (g : Perm D) := if g ∈ alternatingGroup D then t g else 0
  have h : (∑ g : alternatingGroup D, t g.val) = ∑ g, f g := by
    unfold f
    rw [← sum_filter]
    exact (sum_subtype _ (fun g => by simp) t).symm
  rw [h,two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp (Equiv.mulRight v) f]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  change f g + f (g*v) = t g
  rcases Int.units_eq_one_or (Perm.sign g) with h|h <;>
    simp [f,Perm.mem_alternatingGroup,map_mul,h,hv,he]

omit [DecidableEq D] in
theorem low_pair (A : Matrix D D ℂ) (hr : 2*A.rank < Fintype.card D)
    (e : I ⊕ J ≃ D) (w : ℕ → ℂ) :
    2 * (∑ g : alternatingGroup (I ⊕ J), w (count g.val) * term (A.submatrix e e) g.val) =
      ∑ g, w (count g) * term (A.submatrix e e) g := by
  obtain ⟨x,y,he⟩ := through_rank A
  simp only [term,submatrix_apply,he,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum]
  obtain ⟨a,b,hab,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (side i,c i))
    (by rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; exact hr)
  have ht : c a = c b := congrArg Prod.snd hc
  have hs : swap a b ∈ young I J := swap_young (congrArg Prod.fst hc)
  apply pair_sum (t := fun g : Perm (I ⊕ J) => w (count g) *
    ∏ i, x (e i) (c i) * y (c i) (e (g i))) (Perm.sign_swap hab)
  intro g
  rw [count_right g hs,prod_mul_distrib,prod_mul_distrib]
  congr 2
  apply Fintype.prod_equiv (swap a b)
  intro i
  have hh : c (swap a b i) = c i := by
    by_cases h : i = a
    · simp [h,ht]
    by_cases h' : i = b
    · simp [h',ht]
    rw [swap_apply_of_ne_of_ne h h']
  rw [hh]
  rfl

theorem even_compare {A : Matrix D D ℂ} (hp : A.PosSemidef)
    (hn : 5 ≤ Fintype.card D) (hr : 2*A.rank < Fintype.card D)
    (e : I ⊕ J ≃ D) {f : alternatingGroup (I ⊕ J) → ℂ} (hf : Positive f)
    (hc : ∀ (u v : evenYoung I J) g, f (u.val*g*v.val) = f g) :
    ∑ g, f g * term (A.submatrix e e) g.val ≤ f 1 * A.permanent := by
  have hs : 5 ≤ Fintype.card (I ⊕ J) := hn.trans_eq (Fintype.card_congr e).symm
  obtain ⟨w,hw,h⟩ := radial_of_count hf (fun g => count g.val)
    (fun g => count_inv g.val) (fun g h he => by
      obtain ⟨u,v,rfl⟩ := even_double hs g h he
      exact hc u v g)
  have he : Sum.elim (e ∘ Sum.inl) (e ∘ Sum.inr) = ⇑e := by funext i; cases i <;> rfl
  have ht := weighted hp (e ∘ Sum.inl) (e ∘ Sum.inr) hw
  rw [he,← low_pair A hr e] at ht
  have hh := (mul_le_mul_iff_right₀ (by norm_num : (0:ℂ) < 2)).mp ((mul_zero _).le.trans ht)
  simp only [← h,sub_mul,sum_sub_distrib,← mul_sum,sub_nonneg] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by
    simpa only [of_apply,mul_inv_cancel] using hf.diag_nonneg (i := 1)))
  have hhalf := low_pair A hr e (fun _ => 1)
  simp only [one_mul] at hhalf
  rw [← perm_reindex A e,perm_rows]
  change _ ≤ ∑ g, term (A.submatrix e e) g
  rw [← hhalf,two_mul]
  apply le_add_of_nonneg_right
  exact (positive_term (hp.submatrix e) (alternatingGroup (I ⊕ J)).subtype).total

end Lieb.Reduction.Crossing
