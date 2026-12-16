module

public import LiebMasterReductionLean.PairOperators

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairAxes
open Real
variable {d : ℕ}

namespace Spectrum
variable (a c : Spectrum d)

def inner := a.U.valᴴ * c.U.val
def entries (i j : Fin d) := ‖a.inner c i j‖^2

theorem inner_star : (a.inner c)ᴴ = c.inner a := by
  rw [inner,inner,conjTranspose_mul,conjTranspose_conjTranspose]

theorem entries_nonneg (i j : Fin d) : 0 ≤ a.entries c i j := sq_nonneg _

theorem symmetric (i j : Fin d) : c.entries a j i = a.entries c i j := by
  rw [entries,entries,← inner_star,conjTranspose_apply,norm_star]

theorem cols (j : Fin d) : ∑ i, a.entries c i j = 1 := by
  have he : (a.inner c)ᴴ * a.inner c = 1 := by
    rw [inner_star,inner,inner,Matrix.mul_assoc,← Matrix.mul_assoc a.U.val,
      show a.U.val * a.U.valᴴ = 1 from a.U.property.2,Matrix.one_mul]
    exact c.U.property.1
  apply Complex.ofReal_injective
  unfold entries
  rw [← Tilt.sum_column,he,Matrix.one_apply_eq,Complex.ofReal_one]

theorem rows (i : Fin d) : ∑ j, a.entries c i j = 1 := by
  simp_rw [symmetric c a]
  exact cols _ _ _

theorem entries_le (i j : Fin d) : a.entries c i j ≤ 1 := by
  rw [← rows a c i]
  exact Finset.single_le_sum (fun l _ => entries_nonneg _ _ _ l) (Finset.mem_univ j)

def dot (u v : Fin d → ℝ) := ∑ i, ∑ j, u i * v j * a.entries c i j

theorem trace_overlap (u v : Fin d → ℝ) :
    (a.matrix u * c.matrix v).trace.re = a.dot c u v := by
  have he : (a.matrix u * c.matrix v).trace =
      (Tilt.diagReal u * a.inner c * Tilt.diagReal v * (a.inner c)ᴴ).trace := by
    rw [matrix,matrix,inner_star,inner,inner]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm a.U.val]
    simp only [Matrix.mul_assoc]
  rw [he,dot]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
    Tilt.diagReal,diagonal_apply,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply Complex.ofReal_injective
  rw [entries,Complex.ofReal_mul,Complex.ofReal_mul,norm_sq_complex]
  rw [show (u i:ℂ) * a.inner c i j * v j * star (a.inner c i j) =
      (u i:ℂ) * v j * (a.inner c i j * star (a.inner c i j)) by ring]
  rw [← norm_sq_complex,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

end Spectrum
end PairAxes
end Lieb
