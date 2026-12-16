module

public import LiebMasterReductionLean.AxisInteraction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

open PairAxes
variable {d : ℕ}

structure Axes (A : Pack 4 b) (d : ℕ) where
  X : Lists d 2 (b*2)
  gram : Xᴴ * X = split A
  basis : Index b → Spectrum d
  frame : ∀ i, (basis i).matrix (basis i).f = F (packet X (label i))

theorem axes_exists (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    ∃ d, Nonempty (Axes A d) := by
  obtain ⟨d,X,hX⟩ := Axis.list_factor (A:=split A) (hp.submatrix _)
  have hv (i : Index b) (r) : ((packet X (label i))ᴴ * packet X (label i)) r r = 1 := by
    rw [← packet_gram,hX]
    exact hu _
  choose a ha using fun i => spectrum _ (hv i)
  exact ⟨d,⟨⟨X,hX,a,ha⟩⟩⟩

namespace Axes
variable (Z : Axes A d)

theorem dot (x y : Index b) :
    w A x y ≤ (Z.basis x).dot (Z.basis y) (Z.basis x).f (Z.basis y).f := by
  rw [← Spectrum.trace_overlap,Z.frame,Z.frame,PairAxes.overlap,
    ← packet_gram,← packet_gram,← packet_gram,Z.gram,w]
  change _ ≤ Pairs.energy (block (split A) (label x) (label y)) /
    (√(2*p A x)*√(2*p A y))
  have he : √(2*p A x)*√(2*p A y) = 2*(√(p A x)*√(p A y)) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num)]
  rw [he,div_mul_eq_div_div _ 2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact Pairs.weight_energy _

end Axes
end Duo
end Lieb
