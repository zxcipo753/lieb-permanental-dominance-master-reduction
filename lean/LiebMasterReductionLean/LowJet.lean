module

public import LiebMasterReductionLean.LowGradientMean

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d n : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- The squared length, derivative paired with value, and squared
length of the derivative. -/
structure Jet where
  val : ℝ
  slope : ℂ
  cost : ℝ

namespace Jet
def simple (x y : ℂ) : Jet := ⟨‖x‖^2,y*star x,‖y‖^2⟩
def plus (a b : Jet) : Jet := ⟨a.val+b.val,a.slope+b.slope,a.cost+b.cost⟩
def times (c : ℝ) (a : Jet) : Jet := ⟨c*a.val,(c:ℂ)*a.slope,c*a.cost⟩
def pair (a b : Jet) : Jet :=
  ⟨a.val*b.val,a.slope * b.val + a.val*b.slope,
    a.cost*b.val+a.val*b.cost+2*(a.slope*star b.slope).re⟩

@[ext] theorem ext {a b : Jet} (hv : a.val = b.val) (hs : a.slope = b.slope)
    (hc : a.cost = b.cost) : a = b := by
  cases a
  cases b
  simp_all

theorem pair_comm (a b : Jet) : a.pair b = b.pair a := by
  ext <;> simp only [pair,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im] <;> ring

theorem plus_pair (a b c : Jet) : (a.plus b).pair c = (a.pair c).plus (b.pair c) := by
  ext <;> simp only [pair,plus,Complex.ofReal_add,add_mul,Complex.add_re] <;> ring

theorem times_pair (x : ℝ) (a b : Jet) : (a.times x).pair b = (a.pair b).times x := by
  ext <;> simp only [pair,times,Complex.ofReal_mul,mul_assoc,Complex.re_ofReal_mul] <;> ring

theorem simple_pair (a b c e : ℂ) :
    (simple a b).pair (simple c e) = simple (a*c) (b*c+a*e) := by
  apply ext
  · simp [simple,pair,mul_pow]
  · simp only [simple,pair,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,star_mul,
      Complex.star_def]
    ring
  simp only [simple,pair,← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_mul]
  rw [show b*star a*star (e*star c) = b*c*star (a*e) by rw [star_mul,star_star,star_mul];ring]
  rfl

def source (Y : Matrix (Fin d) K ℂ) (v z : Fin d → ℂ) := simple (poly Y z) (grad Y v z)
end Jet

end Low
end Lieb
