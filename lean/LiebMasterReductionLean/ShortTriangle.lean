module

public import LiebMasterReductionLean.PairReciprocal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Triple
variable {d : ℕ} {X : Lists d 4 3} {L : Matrix (Fin 3) (Fin 3) ℝ}
    {p : Fin 3 → ℝ}

theorem price_expansion (hs : L.IsSymm) :
    L.permanent = L 0 0 * L 1 1 * L 2 2 + L 0 1^2 * L 2 2 + L 0 2^2 * L 1 1 +
      L 1 2^2 * L 0 0 + 2 * L 0 1 * L 0 2 * L 1 2 := by
  rw [perm_three_real,hs.apply 0 1,hs.apply 0 2,hs.apply 1 2]
  ring

theorem triangle {x y z q r : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hx : x ≤ Real.sqrt (q*r)/2) :
    4*x*y*z ≤ y^2*r + z^2*q := by
  have ht := mul_le_mul_of_nonneg_right hx (mul_nonneg hy hz)
  rw [Real.sqrt_mul hq] at ht
  have hh := sq_nonneg (y*Real.sqrt r-z*Real.sqrt q)
  rw [sub_sq,mul_pow,mul_pow z,Real.sq_sqrt hr,Real.sq_sqrt hq] at hh
  linarith only [hh,ht]

def small (L : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :=
  L 0 1 ≤ Real.sqrt (p 0*p 1)/2 ∨ L 0 2 ≤ Real.sqrt (p 0*p 2)/2 ∨
  L 1 2 ≤ Real.sqrt (p 1*p 2)/2

theorem one_pair (hn : ∀ i j, 0 ≤ L i j)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (i j k : Fin 3) (h : i ≠ j) (hd : Disjoint ({i,j} : Finset (Fin 3)) {k})
    (he : ({i,j} : Finset (Fin 3)) ∪ {k} = Finset.univ) :
    let q := packetP (Xᴴ * X)
    (q i * q j + 4 * L i j^2) * q k ≤ (Xᴴ * X).permanent.re := by
  have hp := posSemidef_conjTranspose_mul_self X
  have hh := value_union hp hd
  rw [he,value_univ,value_single] at hh
  have ht := reciprocal_gain (n:=3) X h (hn i j) (hw i j h)
  norm_num at ht
  exact (mul_le_mul_of_nonneg_right ht (packetP_nonneg hp k)).trans hh

theorem small_three (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ * X) i)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (he : small L (packetP (Xᴴ * X))) :
    (L.permanent : ℂ) ≤ (Xᴴ * X).permanent := by
  have hp := posSemidef_conjTranspose_mul_self X
  have hq := packetP_nonneg hp
  let q := packetP (Xᴴ * X)
  have ht : L.permanent ≤ q 0*q 1*q 2 + L 0 1^2*q 2 + L 0 2^2*q 1 + L 1 2^2*q 0 +
      2*L 0 1*L 0 2*L 1 2 := by
    rw [price_expansion hs]
    have ht₀ := mul_le_mul (hd 0) (hd 1) (hn 1 1) (hq 0)
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul ht₀ (hd 2) (hn 2 2) (mul_nonneg (hq 0) (hq 1)))
      (mul_le_mul_of_nonneg_left (hd 2) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (hd 1) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (hd 0) (sq_nonneg _))) le_rfl
  have h₁ := one_pair hn hw 0 1 2 (by decide) (by decide) (by decide)
  have h₂ := one_pair hn hw 0 2 1 (by decide) (by decide) (by decide)
  have h₃ := one_pair hn hw 1 2 0 (by decide) (by decide) (by decide)
  refine (cast_mono (ht.trans ?_)).trans (real_cast (permanent_nonneg hp)).le
  unfold q
  rcases he with h|h|h
  · linarith only [h₁,h₂,h₃,triangle (hn 0 2) (hn 1 2) (hq 0) (hq 1) h]
  · linarith only [h₁,h₂,h₃,triangle (hn 0 1) (hn 1 2) (hq 0) (hq 2) h]
  · linarith only [h₁,h₂,h₃,triangle (hn 0 1) (hn 0 2) (hq 1) (hq 2) h]

end Triple
end Lieb
