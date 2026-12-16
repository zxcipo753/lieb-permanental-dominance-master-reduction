module

public import LiebMasterReductionLean.ReciprocalGain
public import LiebMasterReductionLean.UnitQuartet

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


variable {n b d : ℕ} {X : Lists d (n+1) b}

theorem reciprocal_gain (X : Lists d (n+1) b) {i j : Fin b} (h : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) (hw : t ≤ reciprocal X i j) :
    packetP (Xᴴ * X) i * packetP (Xᴴ * X) j + ↑(n+1 : ℕ) * t^2 ≤
      packetValue (Xᴴ * X) {i,j} := by
  have hp := posSemidef_conjTranspose_mul_self X
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hw 2)
    (Nat.cast_nonneg _)).trans (reciprocal_first X i j)
  have hh := Complex.re_le_re (packets_with_first (pairBlock_psd hp i j))
  have h0 := (Complex.nonneg_iff.mp (permanent_nonneg (block_psd hp i))).2
  rw [value_pair _ h]
  rw [Complex.add_re,Complex.mul_re] at hh
  refine (add_le_add le_rfl he).trans ?_
  change _ ≤ (pairBlock (Xᴴ * X) i j).permanent.re
  change _ - (block (Xᴴ * X) i i).permanent.im * _ + _ ≤ _ at hh
  rw [← h0,zero_mul,sub_zero] at hh
  exact hh

theorem reciprocal_two (Y : Lists d (n+1) 2) {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Yᴴ * Y) i) (hw : L 0 1 ≤ reciprocal Y 0 1) :
    (L.permanent : ℂ) ≤ (Yᴴ * Y).permanent := by
  have hp := posSemidef_conjTranspose_mul_self Y
  have hh := reciprocal_gain Y (by decide : (0 : Fin 2) ≠ 1) (hn 0 1) hw
  rw [show ({0,1} : Finset (Fin 2)) = Finset.univ by decide, value_univ] at hh
  rw [perm_two,hs.apply 0 1,← sq]
  refine (cast_mono ((add_le_add ?_ ?_).trans hh)).trans (real_cast (permanent_nonneg hp)).le
  · exact mul_le_mul (hd 0) (hd 1) (hn _ _) (packetP_nonneg hp _)
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_cast; omega)

theorem alternating_two {A : Pack 4 2} (hp : A.PosSemidef) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    quarticChain A (prices A (lineSum χ)) (Quartet.price A χ) := by
  obtain ⟨d,Y,rfl⟩ := Quartet.gram_lists hp
  obtain ⟨h₁,h₂,h₃⟩ := alternating_comparisons hp χ
  refine ⟨h₁,h₂,h₃,reciprocal_two (n:=3) Y (Quartet.symm hp χ) (Quartet.price_nonneg hp χ)
    (Quartet.price_upper hp hn) ?_⟩
  rw [Quartet.off _ χ (by decide : (0 : Fin 2) ≠ 1)]
  exact Quartet.reciprocal_bound Y hn _ _

end Lieb
