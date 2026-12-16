module

public import LiebMasterReductionLean.TriplePositive

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Three
open Real Reduction

variable {A : Square 3}
local notation "p" => A 0 1
local notation "q" => A 1 2
local notation "r" => A 2 0
local notation "X" => ‖p‖^2
local notation "Y" => ‖q‖^2
local notation "Z" => ‖r‖^2
local notation "U" => (p*q*r)

theorem cycle_det (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    A.det = 1-((X+Y+Z : ℝ) : ℂ)+(U+star U) := by
  rw [Matrix.det_fin_three,← hp.isHermitian.apply 1 0,← hp.isHermitian.apply 2 1,
    ← hp.isHermitian.apply 0 2]
  simp only [hu,Complex.ofReal_add,norm_sq_complex,star_mul]
  ring

theorem cycle_perm (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    A.permanent = 1+((X+Y+Z : ℝ) : ℂ)+(U+star U) := by
  rw [perm_three,← hp.isHermitian.apply 1 0,← hp.isHermitian.apply 2 1,
    ← hp.isHermitian.apply 0 2]
  simp only [hu,Complex.ofReal_add,norm_sq_complex,star_mul]
  ring

theorem cycle_kernel (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    (kernel X Y Z U).PosSemidef := by
  have hh (i j) : ‖A i j‖^2 ≤ 1 := by simpa only [hu,Complex.one_re,one_mul] using psd_edge hp i j
  have he := (Complex.nonneg_iff.mp hp.det_nonneg).1
  rw [cycle_det hp hu,Complex.star_def,Complex.add_conj,Complex.add_re,Complex.sub_re,
    Complex.one_re,Complex.ofReal_re,Complex.ofReal_re] at he
  exact kernel_pos (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (hh _ _) (hh _ _) (hh _ _)
    (by rw [norm_mul,norm_mul,mul_pow,mul_pow]) (by linarith only [he])

end Three
end Lieb
