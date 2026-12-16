module

public import LiebMasterReductionLean.HalfRadius

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace TwoEnds
open Real Route Discount SparseRow
variable {a b k : ℕ} {A : Pack a b} {M : Matrix (Fin b) (Fin b) ℝ}

structure Budget (A : Pack a b) (M : Matrix (Fin b) (Fin b) ℝ) (k : ℕ) : Prop where
  psd : A.PosSemidef
  unit : ∀ i, 1 ≤ packetP A i
  nn : ∀ i j, 0 ≤ M i j
  diag : ∀ i, M i i = 0
  edge : ∀ i j, i ≠ j → 1+2*M i j ≤ (packetValue A {i,j})^k

theorem Budget.delete {Y : Pack a (b+1)} {T : Matrix (Fin (b+1)) (Fin (b+1)) ℝ}
    (h : Budget Y T k) (z : Fin (b+1)) :
    Budget (deletePacket Y z) (face T z) k := by
  refine ⟨delete_psd h.psd z,fun i => h.unit (z.succAbove i),
    fun i j => h.nn (z.succAbove i) (z.succAbove j),fun i => h.diag (z.succAbove i),?_⟩
  intro i j hij
  have he := h.edge _ _ (show z.succAbove i ≠ z.succAbove j from Fin.succAbove_right_injective.ne hij)
  rw [value_pair _ hij]
  rw [value_pair _ (show z.succAbove i ≠ z.succAbove j from Fin.succAbove_right_injective.ne hij)] at he
  have ht : pairBlock (deletePacket Y z) i j =
      pairBlock Y (z.succAbove i) (z.succAbove j) := by
    ext ⟨r,u⟩ ⟨s,v⟩
    fin_cases r <;> fin_cases s <;> rfl
  rw [ht]
  exact he

variable {Y : Pack a (b+2)} {T : Matrix (Fin (b+2)) (Fin (b+2)) ℝ}

theorem Budget.cover (h : Budget Y T k) (i : Fin (b+2)) (j : Fin (b+1))
    (hc : (1+face (face T i) j).permanent ≤ (deletePacket (deletePacket Y i) j).permanent.re^k) :
    (1+2*T i (i.succAbove j)) * (1+face (face T i) j).permanent ≤ Y.permanent.re^k := by
  have hd := double_cut h.psd i j
  have hh := (h.delete i).delete j
  have he := Complex.nonneg_iff.mp (permanent_nonneg hh.psd)
  refine (mul_le_mul (h.edge i _ (Fin.succAbove_ne i j).symm) hc
    (positive hh.nn) (pow_nonneg (value_nonneg h.psd _) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (value_nonneg h.psd _) he.1) hd k

end TwoEnds
end Lieb
