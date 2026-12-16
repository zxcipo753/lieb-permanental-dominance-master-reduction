module

public import LiebMasterReductionLean.LowAxisMean

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
namespace Jet
variable {v : Fin d → ℂ}

def Valid (a : Jet) (r : ℝ) := 0 ≤ a.val ∧ r ≤ a.cost ∧
  ‖a.slope‖^2 ≤ a.val*(a.cost-r)

variable {a b : Jet} {r s : ℝ}
theorem cross_norm (x y : ℂ) : ‖x+y‖^2 = ‖x‖^2+‖y‖^2+2*(x*star y).re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.star_def]

theorem zero_slope (h : a.Valid r) (hz : a.val = 0) : a.slope = 0 := by
  have he := h.2.2
  rw [hz,zero_mul] at he
  exact norm_eq_zero.mp (by nlinarith)

theorem pair_norm (a b : Jet) :
    ‖(a.pair b).slope‖^2 = ‖a.slope‖^2*b.val^2 + a.val^2*‖b.slope‖^2 +
      2*(a.val*b.val)*(a.slope*star b.slope).re := by
  rw [pair,cross_norm,norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  rw [show a.slope*↑b.val*star ((a.val:ℂ)*b.slope) =
      (↑(a.val*b.val):ℂ)*(a.slope*star b.slope) by
        simp only [Complex.ofReal_mul,star_mul,Complex.star_def,Complex.conj_ofReal];ring,
      Complex.re_ofReal_mul]
  ring

theorem Valid.product (ha : a.Valid r) (hb : b.Valid s) :
    (a.pair b).Valid (r*b.val+a.val*s) := by
  have hv := mul_nonneg ha.1 hb.1
  have he : ‖(a.pair b).slope‖^2 ≤
      (a.val*b.val)*((a.pair b).cost-(r*b.val+a.val*s)) := by
    rw [pair_norm]
    simp only [pair]
    linear_combination mul_le_mul_of_nonneg_right ha.2.2 (sq_nonneg b.val) +
      mul_le_mul_of_nonneg_left hb.2.2 (sq_nonneg a.val)
  refine ⟨hv,?_,he⟩
  rcases ha.1.eq_or_lt with hh|hx
  · simp only [pair,zero_slope ha hh.symm,← hh,zero_mul,Complex.zero_re,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right ha.2.1 hb.1
  rcases hb.1.eq_or_lt with hh|hy
  · simp only [pair,zero_slope hb hh.symm,← hh,star_zero,mul_zero,Complex.zero_re,zero_add,add_zero]
    exact mul_le_mul_of_nonneg_left hb.2.1 ha.1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans he) (mul_pos hx hy))

end Jet

end Low
end Lieb
