module

public import LiebMasterReductionLean.GridExchange

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Pairs Nested Route
variable {b : ℕ} {A : Pack 4 b}

theorem double_internal (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (i j : Fin b) :
    2 * (table A i i * table A j j) - base (block A i i) * base (block A j j) ≤
      packetP A i * packetP A j := by
  have he (k) : 2 * table A k k - base (block A k k) ≤ packetP A k := by
    rw [diag]
    exact internal_gain (block_psd hp k) (fun _ => hu _)
  have hc (k) : 0 ≤ table A k k - base (block A k k) := by
    rw [diag,envelope_value (block_psd hp k),base,add_sub_cancel_left]
    exact sq_nonneg _
  have hm := mul_le_mul (he i) (he j) (by linarith only [hc j,base_nn (block A j j)])
    (packetP_nonneg hp i)
  linarith only [hm,mul_nonneg (hc i) (hc j)]

theorem linear_gain (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) {i j : Fin b} (h : i ≠ j) :
    (√(table A i i * table A j j)+0.46*table A i j)^2 ≤ packetValue A {i,j} := by
  have ht := table_data hp hu
  have hz := double_internal hp hu i j
  have hm := mul_nonneg (ht.nn i i) (ht.nn j j)
  have hk := mul_nonneg (base_nn (block A i i)) (base_nn (block A j j))
  have hb := external_gain hp hu h
  have hc : packetP A i * packetP A j + 4 * pairAbs (block A i j)^2 ≤ packetValue A {i,j} := by
    obtain ⟨d,Y,rfl⟩ := Quartet.gram_lists hp
    simpa using reciprocal_gain (n:=3) Y h (Pairs.nonnegative _) (reciprocal_quartet Y i j)
  rw [off _ h]
  refine combined (sqrt_nonneg _) (sqrt_nonneg _)
    (Pairs.nonnegative _) ?_ hb ?_
  · rw [sq_sqrt hm,sq_sqrt hk]
    linarith only [hz,hc,sq_nonneg (pairAbs (block A i j))]
  rw [sq_sqrt hm]
  exact (add_le_add (mul_le_mul (table_le hp hu i) (table_le hp hu j)
    (ht.nn _ _) (packetP_nonneg hp _)) le_rfl).trans hc

end Discount
end Lieb
