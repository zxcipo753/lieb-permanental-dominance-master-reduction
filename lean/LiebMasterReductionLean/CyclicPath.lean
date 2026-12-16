module

public import LiebMasterReductionLean.PathGain

/-!
# Cyclic actions of prime degree five and seven

Multiply the path weights over every starting vertex. The product is a power
of the full cycle weight, so at least one path captures that weight. Summing
over the nonidentity elements proves the absolute comparison.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction.Path

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {A : Matrix I I ℂ}

omit [DecidableEq I] in
private theorem heavy {p : ℝ} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : p ^ Fintype.card I ≤ ∏ i, w i) : ∃ i, p ≤ w i := by
  by_contra! hn
  have hx : 0 < p := (hw (Classical.arbitrary I)).trans_lt (hn _)
  have hz (i : I) : 0 < w i := by
    refine (hw i).lt_of_ne (fun hi => ?_)
    exact (pow_pos hx _).not_ge (he.trans_eq (Finset.prod_eq_zero (Finset.mem_univ i) hi.symm))
  have hlt := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ)
    (fun i _ => hz i) (fun i _ => hn i) Finset.univ_nonempty
  rw [Finset.prod_const, Finset.card_univ] at hlt
  exact hlt.not_ge he

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem edge_unit (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) (i j : I) :
    ‖A i j‖ ≤ 1 := by
  have he := psd_edge hp i j
  rw [hu,hu,Complex.one_re,one_mul] at he
  nlinarith

theorem cycle_bound (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) (g : Perm I)
    (hn : Fintype.card I = 5 ∨ Fintype.card I = 7)
    (hf : ∀ (i : I) (j k : ℕ), j < Fintype.card I → k < Fintype.card I →
      (g ^ j) i = (g ^ k) i → j = k) :
    1 + (↑(Fintype.card I - 1) : ℝ) * ‖term A g‖ ≤ A.permanent.re := by
  let w (k : ℕ) (i : I) := ‖A ((g ^ k) i) ((g ^ (k+1)) i)‖
  let p := ‖term A g‖
  have he (k : ℕ) : ∏ i, w k i = p := by
    unfold w p term
    simp_rw [pow_succ', Perm.mul_apply,norm_prod]
    exact Equiv.prod_comp (g ^ k) (fun i => ‖A i (g i)‖)
  have hl : p ≤ 1 := by
    rw [← he 0]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => edge_unit hp hu _ _)
  have h₀ : 0 ≤ p := norm_nonneg _
  let u (n : ℕ) (hc : Fintype.card I = n) (i : I) : Fin n ≃ I :=
    Equiv.ofBijective (fun j => (g ^ j.val) i)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j k hj => Fin.ext (hf i _ _ (hc.symm ▸ j.isLt) (hc.symm ▸ k.isLt) hj),
          by rw [Fintype.card_fin,hc]⟩)
  rcases hn with h | h
  · obtain ⟨i,hi⟩ := heavy (p := p) (fun i => w 0 i * w 1 i * w 3 i ^ 2)
      (fun i => by unfold w; positivity) (by
        rw [h,Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow,he,he,he]
        convert pow_le_pow_of_le_one h₀ hl (by decide : 4 ≤ 5) using 1
        ring)
    have ht := five (hp.submatrix (u 5 h i)) (fun _ => hu _)
    rw [perm_reindex] at ht
    rw [h]
    norm_num
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)) 1).trans ht
  · obtain ⟨i,hi⟩ := heavy (p := p) (fun i => w 0 i * w 1 i * w 3 i ^ 2 * w 5 i ^ 2)
      (fun i => by unfold w; positivity) (by
        simp only [h,Finset.prod_mul_distrib,Finset.prod_pow,he]
        convert pow_le_pow_of_le_one h₀ hl (by decide : 6 ≤ 7) using 1
        ring)
    have ht := seven (hp.submatrix (u 7 h i)) (fun _ => hu _)
    rw [perm_reindex] at ht
    rw [h]
    norm_num
    exact (add_le_add_right (mul_le_mul (by norm_num : (6:ℝ) ≤ 9) hi h₀ (by norm_num)) 1).trans ht

variable {H : Subgroup (Perm I)}

theorem prime_absolute (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (hn : Fintype.card I = 5 ∨ Fintype.card I = 7)
    (hr : ∀ i : I, Function.Bijective (fun g : H => g.val i)) :
    ∑ g : H, ‖term A g.val‖ ≤ A.permanent.re := by
  have hc := Fintype.card_congr (Equiv.ofBijective _ (hr (Classical.arbitrary I)))
  have hprime : Nat.Prime (Fintype.card I) := by rcases hn with h|h <;> rw [h] <;> decide
  let S := Finset.univ.erase (1 : H)
  let k : ℝ := ↑(Fintype.card I - 1)
  have hk : 0 < k := Nat.cast_pos.mpr (by omega)
  have ht (g : H) (hg : g ∈ S) : 1 + k * ‖term A g.val‖ ≤ A.permanent.re := by
    have hd : orderOf g ∣ Fintype.card I := hc ▸ orderOf_dvd_card
    have he := (Nat.dvd_prime hprime).mp hd
    have ho : orderOf g = Fintype.card I :=
      he.resolve_left (fun h => (Finset.mem_erase.mp hg).1 (orderOf_eq_one_iff.mp h))
    apply cycle_bound hp hu g.val hn
    intro i j l hj hl hh
    rw [← ho] at hj hl
    exact pow_injOn_Iio_orderOf (x := g) hj hl ((hr i).1 hh)
  have hsum := Finset.sum_le_sum ht
  have hs : (S.card : ℝ) = k := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hc]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,← Finset.mul_sum,
    nsmul_eq_mul,nsmul_eq_mul,hs,mul_one] at hsum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1:H))]
  have h₁ : term A (1 : H).val = 1 := by
    change ∏ i, A i i = 1
    simp [hu]
  rw [h₁,norm_one]
  apply le_of_mul_le_mul_left _ hk
  rw [mul_add,mul_one]
  exact hsum

theorem regular_prime_vector (hp : A.PosSemidef) (hn : Fintype.card I = 5 ∨ Fintype.card I = 7)
    (hr : ∀ i : I, Function.Bijective (fun g : H => g.val i)) :
    VectorAt H A := by
  obtain ⟨B,f,hb,hu,_,he⟩ := normalize_all hp
  have ht := prime_absolute hb hu hn hr
  have hh (g : H) : term A g.val = (↑((∏ i, f i)^2 : ℝ) : ℂ) * term B g.val := by
    rw [term,scaled_term (fun i => (f i:ℂ)) (fun i => (f i:ℂ)) he,
      Complex.ofReal_pow,Complex.ofReal_prod,sq]
    rfl
  apply vector_of_absolute hp
  simp only [hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (∏ i, f i)),
    ← Finset.mul_sum,normalized_permanent he,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

end Lieb.Reduction.Path

namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H : Subgroup (Perm I)}

/-- Every least failure has a nonabelian permutation group. -/
theorem Minimal.nonabelian (h : Minimal H) : ¬ IsMulCommutative H := by
  intro ha
  apply h.failure
  intro W _ _ _ σ _ A hp
  exact (of_vector σ hp (Path.regular_prime_vector hp (h.abelian_degree ha)
    (h.abelian_regular ha))).2

end Lieb.Reduction
