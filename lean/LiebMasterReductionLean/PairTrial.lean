module

public import LiebMasterReductionLean.PairChargeSlope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

structure Trial (d : ℕ) where
  U : unitaryGroup (Fin d) ℂ
  t : Fin d → ℝ
  nn : ∀ i, 0 ≤ t i

namespace Trial
variable (P : Trial d)

def mat (v : Fin d → ℝ) := P.U.val * diagReal v * P.U.valᴴ
def T := P.mat P.t
def charge (B : Square d) := (B * P.mat (J ∘ P.t)).trace.re

theorem of_psd {M : Square d} (hp : M.PosSemidef) : ∃ P : Trial d, P.T = M :=
  ⟨⟨hp.isHermitian.eigenvectorUnitary,hp.isHermitian.eigenvalues,hp.eigenvalues_nonneg⟩,
    hp.isHermitian.spectral_theorem.symm⟩

theorem self : P.charge P.T = ∑ i, (P.t i - log (1+P.t i)) := by
  rw [charge,T,mat,mat]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.U.valᴴ P.U.val,
    show P.U.valᴴ * P.U.val = 1 from P.U.property.1,Matrix.one_mul]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle,← Matrix.mul_assoc,
    show P.U.valᴴ * P.U.val = 1 from P.U.property.1,Matrix.one_mul,
    diagReal,diagReal,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum,← Tilt.cost_formula]
  exact Finset.sum_congr rfl fun i _ => by rw [Function.comp_apply,← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem sum {K : Type} [Fintype K] {B : K → Square d} (he : ∑ i, B i = P.T) :
    ∑ i, P.charge (B i) = ∑ i, (P.t i - log (1+P.t i)) := by
  rw [← P.self,← he,charge,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  rfl

def align (a : Spectrum d) : Spectrum d := {a with U := P.U}

def weights (a : Spectrum d) := a.entries (P.align a)

theorem overlap (a : Spectrum d) (b v : Fin d → ℝ) :
    (a.matrix b * P.mat v).trace.re = ∑ i, b i * (∑ j, P.weights a i j * v j) := by
  rw [show P.mat v = (P.align a).matrix v by rfl,Spectrum.trace_overlap,Spectrum.dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold weights
  ring

end Trial
end PairCov
end Lieb
