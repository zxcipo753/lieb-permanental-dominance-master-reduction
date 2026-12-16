module

public import LiebMasterReductionLean.LowAffine

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}

def ceiling (d : ℕ) := (↑((1:ℝ)/4) : ℂ) • (1 : Square d)

theorem mat_coor (P : Trial d) (u : Fin d → ℝ) :
    P.U.valᴴ * P.mat u * P.U.val = diagReal u := by
  simp only [Trial.mat,Matrix.mul_assoc]
  rw [show P.U.valᴴ * P.U.val = 1 from P.U.property.1,Matrix.mul_one,
    ← Matrix.mul_assoc,show P.U.valᴴ * P.U.val = 1 from P.U.property.1,Matrix.one_mul]

theorem mat_ceiling (P : Trial d) : P.mat (fun _ => 1/4) = ceiling d := by
  have he : diagReal (fun _ : Fin d => (1:ℝ)/4) = ceiling d := by
    ext i j
    by_cases h : i=j <;> simp [diagReal,ceiling,h]
  rw [Trial.mat,he,ceiling,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    show P.U.val*P.U.valᴴ = 1 from P.U.property.2]

theorem mat_sub (P : Trial d) (u w : Fin d → ℝ) :
    P.mat u - P.mat w = P.mat (fun i => u i - w i) := by
  rw [Trial.mat,Trial.mat,Trial.mat,← Matrix.sub_mul,← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases h : i=j <;> simp [diagReal,h]

theorem mat_psd (P : Trial d) {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (P.mat u).PosSemidef :=
  (show (diagReal u).PosSemidef from
    posSemidef_diagonal_iff.mpr (fun i => by simpa using hu i)).mul_mul_conjTranspose_same _

theorem eig_bound (P : Trial d) (hp : (ceiling d - P.T).PosSemidef) (i : Fin d) :
    P.t i ≤ 1/4 := by
  rw [← mat_ceiling P,Trial.T,mat_sub] at hp
  have hr := hp.conjTranspose_mul_mul_same P.U.val
  rw [mat_coor] at hr
  exact sub_nonneg.mp (by simpa only [diagReal,diagonal_apply_eq,Complex.ofReal_re] using
    (Complex.nonneg_iff.mp (hr.diag_nonneg (i:=i))).1)

theorem affine_compare (h : Cone d H) (hb : 0 ≤ b)
    (hp : M.PosSemidef) (hu : (ceiling d-M).PosSemidef)
    (he : b+M.trace.re = 3/4) : Compare H (affine b M) := by
  obtain ⟨P,rfl⟩ := Trial.of_psd hp
  exact tilted_compare P h hb he (eig_bound P hu)

end Low
end Lieb
