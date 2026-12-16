module

public import LiebMasterReductionLean.BinaryTrace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Binary
open Real
variable {b : ℕ} {A : Pack 2 b}

theorem two_gap {G : Square 2} (hu : ∀ k, G k k = 1) : G.permanent.re+G.det.re = 2 := by
  rw [← Complex.add_re,perm_two,det_fin_two]
  simp [hu]
  ring

theorem unit_gain {Y : Pack 2 2} (hp : Y.PosSemidef) (hu : ∀ r, Y r r = 1) :
    1 + 2 * ‖(block Y 0 1).det‖ ≤ Y.permanent.re := by
  let u i := (block Y i i).det.re
  have hn (i) : 0 ≤ u i := (Complex.nonneg_iff.mp (block_psd hp i).det_nonneg).1
  have ht (i) : u i ≤ 1 := (packet_sandwich hp i).1.trans_eq (by simp [packetQ,block,hu])
  have he (i) : packetP Y i = 2-u i :=
    eq_sub_of_add_eq (two_gap (G:=block Y i i) (fun _ => hu _))
  let w := ‖(block Y 0 1).det‖
  let v := √(u 0 * u 1)
  have hv : v ≤ 1 := sqrt_le_one.mpr ((mul_le_mul (ht 0) (ht 1) (hn 1) zero_le_one).trans_eq
    (one_mul _))
  have hw : w ≤ v := Real.le_sqrt_of_sq_le (psd_edge (determinant_kernel_psd hp) 0 1)
  have hx : v^2 = u 0 * u 1 := sq_sqrt (mul_nonneg (hn _) (hn _))
  have hh : 0 ≤ (1-u 0)*(1-u 1) := mul_nonneg (sub_nonneg.mpr (ht _)) (sub_nonneg.mpr (ht _))
  refine le_trans ?_ (gain hp)
  rw [he,he]
  change 1 + 2*w ≤ (2-u 0)*(2-u 1)+2*v*w
  linarith only [hh,hx,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw),sq_nonneg (1-v)]

def edge (A : Pack 2 b) := Balance.movingMatrix (modulus (prices A det))

theorem edge_value (A : Pack 2 b) {i j : Fin b} (h : i ≠ j) :
    edge A i j = ‖(block A i j).det‖ := ite_eq_right h

theorem pair_budget (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {i j : Fin b} (h : i ≠ j) : 1 + 2 * edge A i j ≤ packetValue A {i,j} := by
  rw [value_pair _ h,edge_value _ h]
  have he : block (pairBlock A i j) 0 1 = block A i j := rfl
  rw [← he]
  exact unit_gain (pairBlock_psd hp i j) (fun r => hu (![i,j] r.1,r.2))

end Binary
end Lieb
