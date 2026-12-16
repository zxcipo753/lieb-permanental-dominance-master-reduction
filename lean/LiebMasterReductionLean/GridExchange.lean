module

public import LiebMasterReductionLean.GridSignal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Pairs Nested Route
variable {b : ℕ} {A : Pack 4 b}

theorem cross_sqrt {B : Pack 2 4} (hp : B.PosSemidef)
    (i j k l : Fin 4) (hi : i ≠ j) (hk : k ≠ l)
    (hd : Disjoint ({i,j} : Finset (Fin 4)) {k,l})
    (h : ({i,j} : Finset (Fin 4)) ∪ {k,l} = Finset.univ) :
    (√(packetP B i * packetP B j * (packetP B k * packetP B l)) +
       2 * w B i j * w B k l)^2 ≤ B.permanent.re := by
  refine le_trans ?_ (Pairs.matching hp i j k l hi hk hd h)
  exact exchange_sqrt (mul_nonneg (packetP_nonneg hp i) (packetP_nonneg hp j))
    (mul_nonneg (packetP_nonneg hp k) (packetP_nonneg hp l))

theorem grid_sqrt {B : Pack 2 4} (hp : B.PosSemidef) :
    (√(packetP B 0 * packetP B 1 * (packetP B 2 * packetP B 3)) +
       (w B 0 2 * w B 1 3 + w B 0 3 * w B 1 2))^2 ≤ B.permanent.re := by
  have h₁ := cross_sqrt hp 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have h₂ := cross_sqrt hp 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
  rw [mul_mul_mul_comm (packetP B 0) (packetP B 2)] at h₁
  rw [mul_mul_mul_comm (packetP B 0) (packetP B 3),mul_comm (packetP B 3)] at h₂
  linarith only [h₁,h₂,sq_nonneg (w B 0 2 * w B 1 3 - w B 0 3 * w B 1 2)]

theorem external_gain (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {i j : Fin b} (h : i ≠ j) :
    (√(base (block A i i) * base (block A j j)) + pairAbs (block A i j))^2 ≤
      packetValue A {i,j} := by
  have hb : (grid (pairBlock A i j)).PosSemidef := (pairBlock_psd hp i j).submatrix _
  have he := grid_sqrt hb
  rw [show (grid (pairBlock A i j)).permanent = (pairBlock A i j).permanent from
    perm_reindex _ _] at he
  rw [value_pair _ h,base_value (block_psd hp i) (fun _ => hu _),
    base_value (block_psd hp j) (fun _ => hu _),pair_unsigned,perm_two]
  exact he

end Discount
end Lieb
