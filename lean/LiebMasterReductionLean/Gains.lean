module

public import LiebMasterReductionLean.PacketSets

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ}

def edgeRate (C : Square 5) : ℝ := if ‖C.det‖ ≤ ‖C.permanent‖ then 31 else 5

theorem edgeRate_lower (C : Square 5) : 5 ≤ edgeRate C := by
  unfold edgeRate
  split <;> norm_num

theorem packet_gain {A : Pack 5 b} (hA : A.PosSemidef) {i j : Fin b} (hij : i ≠ j) :
    packetP A i * packetP A j + edgeRate (block A i j) * maxPD (block A i j)^2 ≤
      packetValue A {i,j} := by
  have hb := pairBlock_psd hA i j
  have h0 := (Complex.nonneg_iff.mp (permanent_nonneg (block_psd hA i))).2
  have e : (block A i i).permanent.re * (block A j j).permanent.re =
      ((block A i i).permanent * (block A j j).permanent).re := by
    rw [Complex.mul_re, ← h0, zero_mul, sub_zero]
  rw [value_pair A hij, packetP, packetP, e, edgeRate, maxPD]
  split
  next h =>
    rw [max_eq_left h]
    have hp := Complex.re_le_re (packet_permanent_gain hb)
    rw [Complex.add_re, Complex.ofReal_re] at hp
    norm_num only at hp
    exact hp
  next h =>
    rw [max_eq_right (le_of_not_ge h)]
    have hd := Complex.re_le_re (determinant_gain (n := 4) hb)
    rw [Complex.add_re, Complex.ofReal_re] at hd
    norm_num only at hd
    exact hd

theorem five_gain {A : Pack 5 b} (hA : A.PosSemidef) {i j : Fin b} (hij : i ≠ j) :
    packetP A i * packetP A j + 5 * maxPD (block A i j)^2 ≤ packetValue A {i,j} :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right (edgeRate_lower _) (sq_nonneg _))).trans
    (packet_gain hA hij)

theorem value_positive {A : Pack a b} (hA : A.PosSemidef)
    (hp : ∀ i, 0 < packetP A i) (s : Finset (Fin b)) : 0 < packetValue A s :=
  (Finset.prod_pos fun i _ => hp i).trans_le (value_product hA s)

def valueLog (A : Pack a b) (s : Finset (Fin b)) :=
  Real.log (packetValue A s) - ∑ i ∈ s, Real.log (packetP A i)

theorem valueLog_nonneg {A : Pack a b} (hA : A.PosSemidef)
    (hp : ∀ i, 0 < packetP A i) (s : Finset (Fin b)) : 0 ≤ valueLog A s := by
  rw [valueLog, sub_nonneg, ← Real.log_prod (fun i _ => (hp i).ne')]
  exact Real.log_le_log (Finset.prod_pos fun i _ => hp i) (value_product hA s)

theorem valueLog_union {A : Pack a b} (hA : A.PosSemidef)
    (hp : ∀ i, 0 < packetP A i) {s t : Finset (Fin b)} (hd : Disjoint s t) :
    valueLog A s + valueLog A t ≤ valueLog A (s ∪ t) := by
  have hs := value_positive hA hp s
  have ht := value_positive hA hp t
  have h := Real.log_le_log (mul_pos hs ht) (value_union hA hd)
  rw [Real.log_mul hs.ne' ht.ne'] at h
  unfold valueLog
  rw [Finset.sum_union hd]
  linarith only [h]

theorem valueLog_mono {A : Pack a b} (hA : A.PosSemidef)
    (hp : ∀ i, 0 < packetP A i) {s t : Finset (Fin b)} (hst : s ⊆ t) :
    valueLog A s ≤ valueLog A t := by
  have h := valueLog_union hA hp (s := s) (t := t \ s) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hst] at h
  exact (le_add_of_nonneg_right (valueLog_nonneg hA hp _)).trans h

def movingLog (A : Pack 5 b) (i j : Fin b) : ℝ :=
  Real.log (1 + edgeRate (block A i j) *
    (maxPD (block A i j) / Real.sqrt (packetP A i * packetP A j))^2)

theorem movingLog_le {A : Pack 5 b} (hA : A.PosSemidef)
    (hp : ∀ i, 0 < packetP A i) {i j : Fin b} (hij : i ≠ j) :
    movingLog A i j ≤ valueLog A {i,j} := by
  have hpos := mul_pos (hp i) (hp j)
  have he : 0 ≤ edgeRate (block A i j) := le_trans (by norm_num) (edgeRate_lower _)
  rw [valueLog, Finset.sum_pair hij, ← Real.log_mul (hp i).ne' (hp j).ne',
    ← Real.log_div (value_positive hA hp _).ne' hpos.ne', movingLog]
  apply Real.log_le_log (by positivity)
  rw [div_pow, Real.sq_sqrt hpos.le, ← mul_div_assoc, add_div' _ _ _ hpos.ne', one_mul]
  exact div_le_div_of_nonneg_right (packet_gain hA hij) hpos.le

end Lieb
