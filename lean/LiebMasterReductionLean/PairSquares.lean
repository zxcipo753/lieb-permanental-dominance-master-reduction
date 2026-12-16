module

public import LiebMasterReductionLean.UnsignedAll
public import LiebMasterReductionLean.LinkedRemoval

/-! Apply the unsigned two-pair inequality to two disjoint copies.
The off-copy terms vanish, leaving a sum of squares indexed by the top. -/
@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction
variable {b : ℕ}

def doublePair (b : ℕ) : Fin b × Fin 4 ≃ (Fin b × Fin 2) ⊕ (Fin b × Fin 2) :=
  (Equiv.prodCongr (Equiv.refl _) pairing.symm).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (interlace _)))

theorem doublePair_abs (A : Pack 2 b) (i j : Fin b) :
    pairAbs (block ((Direct A A).submatrix (doublePair b) (doublePair b)) i j) =
    (modulus (block A i j)).permanent ^ 2 := by
  rw [pair_unsigned,perm_two]
  let C := paired (block ((Direct A A).submatrix (doublePair b) (doublePair b)) i j)
  have he (k : Fin 2) : block C k k = block A i j := by
    ext r t
    fin_cases k <;> fin_cases r <;> fin_cases t <;> rfl
  have hz : modulus (block C 0 1) = 0 := by
    ext r t
    fin_cases r <;> fin_cases t <;> exact (norm_zero : ‖(0:ℂ)‖ = 0)
  change (modulus (block C 0 0)).permanent * (modulus (block C 1 1)).permanent +
    (modulus (block C 0 1)).permanent * (modulus (block C 1 0)).permanent = _
  rw [he,he,hz,perm_two (0 : Matrix (Fin 2) (Fin 2) ℝ)]
  simp [sq]

def mass {a : ℕ} (A : Pack a b) (σ : Perm (Fin b)) :=
  ∑ τ : Word a b, ‖term A (prodShear σ τ)‖

theorem mass_prod {a : ℕ} (A : Pack a b) (σ : Perm (Fin b)) :
    mass A σ = ∏ i, (modulus (block A i (σ i))).permanent := by
  unfold mass term
  simp_rw [perm_rows,norm_prod]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun τ _ => Fintype.prod_prod_type _

theorem pair_squares (hb : 1 ≤ b) {A : Pack 2 b} (hp : A.PosSemidef) :
    ∑ σ, mass A σ ^ 2 ≤ A.permanent.re ^ 2 := by
  have h := (unsigned_two_pair b hb _ ((direct_psd hp hp).submatrix (doublePair b))).2.2.2
  rw [perm_reindex,direct_permanent hp hp,← real_cast (permanent_nonneg hp),← Complex.ofReal_mul,
    Complex.real_le_real,perm_rows] at h
  simp only [prices,of_apply,doublePair_abs,Finset.prod_pow] at h
  simpa only [mass_prod,sq] using h

end Lieb.Reduction
