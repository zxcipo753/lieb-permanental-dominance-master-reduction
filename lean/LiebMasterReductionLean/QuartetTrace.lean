module

public import LiebMasterReductionLean.Boundary
public import LiebMasterReductionLean.FiveSpectral

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

theorem cube_trace {G : Square 4} (h : G.IsHermitian) :
    (G * G * G).trace.re = ∑ i, (h.eigenvalues i)^3 := by
  let B : Square 4 := diagonal (RCLike.ofReal ∘ h.eigenvalues)
  let U := h.eigenvectorUnitary
  have he : G * G * G = Unitary.conjStarAlgAut ℂ (Matrix (Fin 4) (Fin 4) ℂ) U (B * B * B) := by
    rw [map_mul,map_mul]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h.spectral_theorem h.spectral_theorem) h.spectral_theorem
  rw [he,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
  unfold B
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((h.eigenvalues i : ℂ) * (h.eigenvalues i : ℂ) * (h.eigenvalues i : ℂ)).re = _
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem trace_corr (e : Edges) : (corr e).trace.re = 4 := by
  norm_num [corr,Matrix.trace,Fin.sum_univ_four]

theorem square_corr (e : Edges) :
    (corr e * corr e).trace = ↑(4+2*S e) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_four]
  norm_num [corr,S,N_cast]
  ring

set_option maxHeartbeats 1000000 in
theorem cube_corr (e : Edges) :
    (corr e * corr e * corr e).trace = ↑(4+6*S e+6*(T e).re) := by
  rw [show 6*(T e).re = 3*(2*(T e).re) by ring,Complex.ofReal_add,Complex.ofReal_mul 3,twice_re]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_four]
  norm_num [corr,S,N_cast,T]
  ring

theorem spectral_data {e : Edges} (h : (corr e).IsHermitian) :
    (∑ i, h.eigenvalues i) = 4 ∧
    (∑ i, (h.eigenvalues i)^2) = 4+2*S e ∧
    (∑ i, (h.eigenvalues i)^3) = 4+6*S e+6*(T e).re := by
  refine ⟨?_,?_,?_⟩
  · have ht := trace_corr e
    rw [h.trace_eq_sum_eigenvalues,Complex.re_sum] at ht
    simpa using ht
  · rw [← Five.trace_square h,square_corr,Complex.ofReal_re]
  rw [← cube_trace h,cube_corr,Complex.ofReal_re]

end Quartet
end Lieb
