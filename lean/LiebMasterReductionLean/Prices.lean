module

public import LiebMasterReductionLean.Gram

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I : Type} [Fintype I] [DecidableEq I] {a b : ℕ}

theorem norm_eq_re {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have h := Complex.nonneg_iff.mp hz
  exact (congrArg (‖·‖) (show z = (z.re : ℂ) from Complex.ext rfl h.2.symm)).trans
    (Complex.norm_of_nonneg h.1)

theorem norm_cast {z : ℂ} (hz : 0 ≤ z) : (‖z‖ : ℂ) = z :=
  Complex.ext (norm_eq_re hz) (Complex.nonneg_iff.mp hz).2

theorem cast_mono {x y : ℝ} (h : x ≤ y) : (x : ℂ) ≤ (y : ℂ) :=
  Complex.le_def.mpr ⟨h, rfl⟩

theorem perm_mono {A B : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ A i j)
    (h : ∀ i j, A i j ≤ B i j) : A.permanent ≤ B.permanent :=
  Finset.sum_le_sum fun _ _ => Finset.prod_le_prod₀ (fun _ _ => hn _ _) fun _ _ => h _ _

theorem norm_perm_le (A : Matrix I I ℂ) :
    ‖A.permanent‖ ≤ (A.map (‖·‖)).permanent := by
  unfold permanent
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [norm_prod, Matrix.map_apply]

theorem perm_le_modulus {M : Square b} (hm : M.PosSemidef) :
    M.permanent ≤ ((modulus M).permanent : ℂ) := by
  exact (norm_cast (permanent_nonneg hm)).ge.trans (cast_mono (norm_perm_le M))

theorem block_psd {A : Pack a b} (hA : A.PosSemidef) (i : Fin b) :
    (block A i i).PosSemidef := hA.submatrix _

theorem packetP_nonneg {A : Pack a b} (hA : A.PosSemidef) (i : Fin b) :
    0 ≤ packetP A i := (Complex.nonneg_iff.mp (permanent_nonneg (block_psd hA i))).1

theorem packetQ_nonneg {A : Pack a b} (hA : A.PosSemidef) (i : Fin b) :
    0 ≤ packetQ A i :=
  Finset.prod_nonneg fun _ _ => (Complex.nonneg_iff.mp (block_psd hA i).diag_nonneg).1

/-- A multiplicative complex weight defines a representation on the line. -/
def lineRep {G : Type} [Group G] (χ : G →* ℂ) : Representation ℂ G ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp χ

theorem line_character {G : Type} [Group G] (χ : G →* ℂ) : (lineRep χ).character = χ := by
  funext g
  change LinearMap.trace ℂ ℂ (algebraMap ℂ (Module.End ℂ ℂ) (χ g)) = χ g
  simp [Algebra.algebraMap_eq_smul_one]

theorem line_kernel_psd {H : Subgroup (Perm (Fin a))} (χ : H →* ℂ)
    {A : Pack a b} (hA : A.PosSemidef) : (prices A (lineSum χ)).PosSemidef := by
  have h := (character_facts (lineRep χ)).1
  rw [line_character] at h
  exact packet_kernel_psd hA Prod.mk _ h

def signLine (I : Type) [Fintype I] [DecidableEq I] :
    (⊤ : Subgroup (Perm I)) →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp
    (Perm.sign.comp (⊤ : Subgroup (Perm I)).subtype))

theorem det_line (C : Matrix I I ℂ) : lineSum (signLine I) C = C.det := by
  rw [← det_transpose C, det_apply']
  exact Equiv.sum_comp Subgroup.topEquiv.toEquiv
    (fun g : Perm I => ((Perm.sign g : ℤ) : ℂ) * term C g)

theorem determinant_kernel_psd {A : Pack a b} (hA : A.PosSemidef) :
    (prices A det).PosSemidef := by
  have h := line_kernel_psd (signLine (Fin a)) hA
  rw [show lineSum (signLine (Fin a)) = Matrix.det from funext det_line] at h
  exact h

theorem pair_kernel_psd {A : Pack 4 b} (hA : A.PosSemidef) :
    (prices A pairSum).PosSemidef := by
  have h : pairSum = lineSum (1 : D8 →* ℂ) := by
    funext C
    simp [pairSum, lineSum]
  rw [h]
  exact line_kernel_psd _ hA

/-- All steps preceding the upper bound in Theorem 1.3, for any line of A₄. -/
theorem alternating_comparisons {A : Pack 4 b} (hA : A.PosSemidef) (χ : A4 →* ℂ) :
    let M := prices A (lineSum χ)
    0 ≤ M.permanent ∧ M.permanent ≤ ((modulus M).permanent : ℂ) ∧
      (modulus M).permanent ≤ (alternatingPrice A M).permanent := by
  intro M
  have hm : M.PosSemidef := line_kernel_psd χ hA
  refine ⟨permanent_nonneg hm, perm_le_modulus hm, perm_mono (A := modulus M) (fun i j => norm_nonneg (M i j)) ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    change ‖M i i‖ ≤ if i = i then max (packetQ A i) (M i i).re else ‖M i i‖
    rw [ite_eq_left rfl, norm_eq_re hm.diag_nonneg]
    exact le_max_right _ _
  · exact le_of_eq (ite_eq_right hij).symm

/-- All steps preceding the upper bound in Theorem 1.4. -/
theorem pair_comparisons {A : Pack 4 b} (hA : A.PosSemidef) :
    let M := prices A pairSum
    0 ≤ M.permanent ∧ M.permanent ≤ ((modulus M).permanent : ℂ) ∧
      (modulus M).permanent ≤ (prices A pairAbs).permanent := by
  intro M
  have hm := pair_kernel_psd hA
  exact ⟨permanent_nonneg hm, perm_le_modulus hm, perm_mono (A := modulus M) (fun i j => norm_nonneg (M i j))
    fun i j => norm_sum_le Finset.univ (fun g : D8 => term (block A i j) g.val)⟩

end Lieb
