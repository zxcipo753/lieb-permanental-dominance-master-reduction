module

public import LiebMasterReductionLean.FifthScale

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Balance

variable {I : Type} [Fintype I]

def radius (x : ℝ) := x^2/(1+x)
def coefficient (x : ℝ) := x/(1+radius x)

theorem radius_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ radius x :=
  div_nonneg (sq_nonneg _) (by positivity)

theorem radius_le {x : ℝ} (hx : 0 ≤ x) : radius x ≤ x := by
  rw [radius,div_le_iff₀ (by positivity)]
  linarith only [hx]

theorem coefficient_identity {x : ℝ} (hx : 0 ≤ x) :
    (1+radius x)*coefficient x = x := by
  have ht := radius_nonneg hx
  exact mul_div_cancel₀ _ (by positivity : 1+radius x ≠ 0)

theorem coefficient_formula {x : ℝ} (hx : 0 ≤ x) :
    coefficient x = 1 - 1/(1 + x + x^2) := by
  unfold coefficient radius
  field_simp
  ring

theorem coefficient_mono {x y : ℝ} (hx : 0 ≤ x) (he : x ≤ y) :
    coefficient x ≤ coefficient y := by
  rw [coefficient_formula hx,coefficient_formula (hx.trans he)]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (add_le_add (by gcongr) (pow_le_pow_left₀ hx he 2))) _

theorem coefficient_le {x : ℝ} (hx : 0 ≤ x) : coefficient x ≤ 1 := by
  rw [coefficient_formula hx]
  exact sub_le_self _ (by positivity)

theorem coefficient_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ coefficient x :=
  div_nonneg hx (add_nonneg zero_le_one (radius_nonneg hx))

theorem coefficient_pos {x : ℝ} (hx : 0 < x) : 0 < coefficient x :=
  div_pos hx (add_pos_of_pos_of_nonneg zero_lt_one (radius_nonneg hx.le))

omit [Fintype I] in
/-- The radius equation becomes a monotone bounded map in the variance
increments themselves. A greatest subsolution is a fixed point. -/
theorem greatest_subsolution (F : (I → ℝ) → (I → ℝ)) (m : I → ℝ)
    (hF : ∀ x, 0 ≤ x → 0 ≤ F x ∧ F x ≤ m)
    (hm : ∀ x y, 0 ≤ x → x ≤ y → F x ≤ F y) :
    ∃ x, 0 ≤ x ∧ F x = x ∧ ∀ y, 0 ≤ y → y ≤ F y → y ≤ x := by
  let S := {x : I → ℝ | 0 ≤ x ∧ x ≤ F x}
  have hz : (0 : I → ℝ) ∈ S := ⟨le_rfl,(hF _ le_rfl).1⟩
  have hb : BddAbove S := ⟨m, fun y hy => hy.2.trans (hF y hy.1).2⟩
  have hn := le_csSup hb hz
  have he : sSup S ≤ F (sSup S) := by
    refine csSup_le ⟨_,hz⟩ fun y hy => hy.2.trans ?_
    exact hm _ _ hy.1 (le_csSup hb hy)
  have hmem : F (sSup S) ∈ S := ⟨(hF _ hn).1,hm _ _ hn he⟩
  exact ⟨_,hn,(le_csSup hb hmem).antisymm he, fun _ h1 h2 => le_csSup hb ⟨h1,h2⟩⟩

def update (B : I → ℝ) (H : Matrix I I ℝ) (x : I → ℝ) (i : I) :=
  (1+B i) * coefficient (x i) + ∑ j, H i j * coefficient (x j)

variable {B : I → ℝ} {H : Matrix I I ℝ}

theorem update_bounded (hb : ∀ i, 0 ≤ B i) (hh : ∀ i j, 0 ≤ H i j)
    (x : I → ℝ) (hx : 0 ≤ x) :
    0 ≤ update B H x ∧ update B H x ≤ fun i => (1+B i) + ∑ j, H i j := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (add_nonneg zero_le_one (hb i)) (coefficient_nonneg (hx i)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hh i j) (coefficient_nonneg (hx j)))
  · intro i
    exact add_le_add (mul_le_of_le_one_right (add_nonneg zero_le_one (hb i)) (coefficient_le (hx i)))
      (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hh i j) (coefficient_le (hx j)))

theorem update_mono (hb : ∀ i, 0 ≤ B i) (hh : ∀ i j, 0 ≤ H i j)
    (x y : I → ℝ) (hx : 0 ≤ x) (he : x ≤ y) : update B H x ≤ update B H y := by
  intro i
  exact add_le_add
    (mul_le_mul_of_nonneg_left (coefficient_mono (hx i) (he i)) (add_nonneg zero_le_one (hb i)))
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (coefficient_mono (hx j) (he j)) (hh i j))

theorem local_subsolution (hb : ∀ i, 0 ≤ B i) (hh : ∀ i j, 0 ≤ H i j)
    (hs : H.IsSymm) (i j : I) (he : 0 < H i j) :
    ∃ y, 0 ≤ y ∧ y ≤ update B H y ∧ 0 < y i := by
  let y : I → ℝ := fun k => if k = i ∨ k = j then H i j else 0
  have hy : 0 ≤ y := fun k => by change 0 ≤ y k; unfold y; split <;> positivity
  refine ⟨y,hy,?_,by simp [y,he]⟩
  have hm (k l : I) (hk : y k = H i j) (hl : y l = H i j) (heq : H k l = H i j) :
      y k ≤ update B H y k := by
    have ht := Finset.single_le_sum (s := Finset.univ) (f := fun r => H k r * coefficient (y r))
      (fun r _ => mul_nonneg (hh k r) (coefficient_nonneg (hy r))) (Finset.mem_univ l)
    unfold update
    refine le_trans ?_ (add_le_add le_rfl ht)
    rw [hk,hl,heq,← add_mul]
    conv_lhs => rw [← coefficient_identity he.le]
    exact mul_le_mul_of_nonneg_right (by linarith only [radius_le he.le,hb k])
      (coefficient_nonneg he.le)
  intro k
  by_cases h : k = i ∨ k = j
  · rcases h with rfl|rfl
    · exact hm _ j (by simp [y]) (by simp [y]) rfl
    · exact hm _ i (by simp [y]) (by simp [y]) (hs.apply i _)
  rw [show y k = 0 from ite_eq_right h]
  exact (update_bounded hb hh y hy).1 k

end Balance
end Lieb
