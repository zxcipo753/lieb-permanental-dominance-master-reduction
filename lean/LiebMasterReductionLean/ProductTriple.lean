module

public import LiebMasterReductionLean.ProductSignal
public import LiebMasterReductionLean.PairEnvelope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Triple
open Nested

variable {d : ℕ} {X : Lists d 4 3} {L : Matrix (Fin 3) (Fin 3) ℝ}

theorem large_all (hs : L.IsSymm) {p : Fin 3 → ℝ} (hm : ¬small L p)
    (i j : Fin 3) (hij : i ≠ j) :
    Real.sqrt (p i*p j)/2 ≤ L i j := by
  unfold small at hm
  push Not at hm
  fin_cases i <;> fin_cases j <;> first
    | contradiction
    | exact hm.1.le
    | exact hm.2.1.le
    | exact hm.2.2.le
    | rw [← hs.apply, mul_comm]; first | exact hm.1.le | exact hm.2.1.le | exact hm.2.2.le

theorem price_bound (hn : ∀ i j, 0 ≤ L i j) {q : Fin 3 → ℝ} (hq : ∀ i, 1 ≤ q i)
    (hcap : ∀ i j, L i j ^ 2 ≤ q i * q j) :
    L.permanent ≤ 6 * ∏ i, q i := by
  let M := replaceDiag L q
  have hd (i) : M i i = q i := ite_eq_left rfl
  have ho (i j) (hij : i ≠ j) : M i j = L i j := ite_eq_right hij
  have hm : L.permanent ≤ M.permanent := by
    apply perm_mono hn
    intro i j
    by_cases h : i = j
    · subst j
      rw [hd]
      exact le_of_sq_le_sq (by rw [sq (q i)]; exact hcap i i) (zero_le_one.trans (hq i))
    exact (ho i j h).ge
  have hp (i j) : 0 ≤ M i j := ite_nonneg (zero_le_one.trans (hq i)) (hn i j)
  refine hm.trans ((factorial_bound hp ?_).trans_eq ?_)
  · intro i j hij
    rw [ho _ _ hij,hd,hd]
    exact Real.le_sqrt_of_sq_le (hcap i j)
  · simp only [hd]
    norm_num [Nat.factorial]

theorem product_three (hu : ∀ r, (Xᴴ * X) r r = 1) (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ * X) i)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    {q : Fin 3 → ℝ} (hq : ∀ i, 1 ≤ q i) (hl : ∀ i, q i ≤ packetP (Xᴴ * X) i)
    (hcap : ∀ i j, L i j ^ 2 ≤ q i * q j)
    (hdiag : ∀ i, q i ^ 2 ≤ ∏ k, rowEnergy (block (Xᴴ * X) i i) k)
    (hr : ∀ i j, i ≠ j → L i j ^ 2 ≤ ∏ k, rowEnergy (block (Xᴴ * X) i j) k) :
    (L.permanent : ℂ) ≤ (Xᴴ * X).permanent := by
  by_cases hm : small L (packetP (Xᴴ * X))
  · exact small_three hs hn hd hw hm
  have hp := posSemidef_conjTranspose_mul_self X
  refine (cast_mono ((price_bound hn hq hcap).trans (product_gain hp hu hq ?_))).trans
    (real_cast (permanent_nonneg hp)).le
  intro i j
  by_cases hij : i = j
  · subst j
    rw [factor,ite_eq_left rfl,one_pow,one_mul,← sq]
    exact hdiag i
  rw [factor,ite_eq_right hij]
  have ht := large_all hs hm i j hij
  have he := pow_le_pow_left₀ (by positivity) ht 2
  rw [div_pow,Real.sq_sqrt (mul_nonneg (packetP_nonneg hp i) (packetP_nonneg hp j))] at he
  have hq' (k) := zero_le_one.trans (hq k)
  have hu' := mul_le_mul (hl i) (hl j) (hq' j) (packetP_nonneg hp i)
  linarith only [he,hu',hr i j hij,mul_nonneg (hq' i) (hq' j)]

end Triple
end Lieb
