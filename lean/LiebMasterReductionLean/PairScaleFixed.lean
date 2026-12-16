module

public import LiebMasterReductionLean.PairScaleInverse
public import LiebMasterReductionLean.Balancing

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairScale
open Real
variable {I : Type} [Fintype I] {H : Matrix I I ℝ}

def update (H : Matrix I I ℝ) (x : I → ℝ) (i : I) :=
  inverse (∑ j, H i j * k (x j))

theorem sum_nn (hn : ∀ i j, 0 ≤ H i j) {x : I → ℝ} (hx : 0 ≤ x) (i : I) :
    0 ≤ ∑ j, H i j * k (x j) :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hn i j) (k_nonneg (hx j))

theorem fixed (hn : ∀ i j, 0 ≤ H i j) (hs : H.IsSymm) :
    ∃ x : I → ℝ, 0 ≤ x ∧ (∀ i, k (x i) * phi (x i) = ∑ j, H i j * k (x j)) ∧
      ∀ i j, H i j ≤ x i := by
  let m (i : I) := inverse (∑ j, H i j * 1.7)
  have hu (x : I → ℝ) (hx : 0 ≤ x) : 0 ≤ update H x ∧ update H x ≤ m :=
    ⟨fun _ => inverse_nn _,fun i => inverse_mono (sum_nn hn hx i)
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (k_le _) (hn _ _))⟩
  have hm (x y : I → ℝ) (hx : 0 ≤ x) (he : x ≤ y) : update H x ≤ update H y :=
    fun i => inverse_mono (sum_nn hn hx i)
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (k_mono (hx j) (he j)) (hn _ _))
  obtain ⟨x,hx,hf,hmax⟩ := Balance.greatest_subsolution _ _ hu hm
  refine ⟨x,hx,?_,?_⟩
  · intro i
    have h := inverse_val (sum_nn hn hx i)
    rw [show inverse (∑ j, H i j * k (x j)) = x i from congrFun hf i] at h
    exact h
  intro i j
  let y := fun r => if r = i ∨ r = j then H i j else 0
  have hy : 0 ≤ y := fun r => ite_nonneg (hn i j) le_rfl
  have he (r l : I) (hr : y r = H i j) (hl : y l = H i j) (hh : H r l = H i j) :
      y r ≤ update H y r := by
    apply product_reflect (inverse_nn _)
    rw [inverse_val (sum_nn hn hy r),product,hr]
    refine le_trans ?_ (Finset.single_le_sum (f:=fun z => H r z * k (y z))
      (fun z _ => mul_nonneg (hn _ _) (k_nonneg (hy z))) (Finset.mem_univ l))
    rw [hl,hh,mul_comm (H i j)]
    exact mul_le_mul_of_nonneg_left (phi_le (hn i j)) (k_nonneg (hn i j))
  have hy' : y ≤ update H y := by
    intro r
    by_cases h : r = i ∨ r = j
    · rcases h with rfl|rfl
      · exact he _ j (by simp [y]) (by simp [y]) rfl
      exact he _ i (by simp [y]) (by simp [y]) (hs.apply i _)
    rw [show y r = 0 from ite_eq_right h]
    exact inverse_nn _
  simpa [y] using hmax y hy hy' i

end PairScale
end Lieb
