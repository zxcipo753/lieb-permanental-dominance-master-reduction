module

public import LiebMasterReductionLean.LowComparison

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal

def pull (A : Square d) (H : Weight d) : Weight d := fun z => H (A *ᵥ z)

theorem pull_roots {n : ℕ} (A : Square d) (Y : Matrix (Fin d) (Fin n) ℂ) :
    pull A (roots Y) = roots (Aᴴ * Y) := by
  funext z
  have he (B : Matrix (Fin d) (Fin n) ℂ) (w) (i) :
      proj (fun k => B k i) w = (Bᴴ *ᵥ w) i := rfl
  simp only [pull,roots,he,conjTranspose_mul,conjTranspose_conjTranspose,mulVec_mulVec]

theorem pull_cone (A : Square d) (h : Cone d H) : Cone d (pull A H) := by
  induction h with
  | atom Y => rw [pull_roots]; exact Cone.atom _
  | add _ _ hl hr => exact hl.add hr
  | scale hc _ ih => exact Cone.scale hc ih

theorem more_slots {n : ℕ} (Y : Matrix (Fin d) (Fin n) ℂ)
    {u : Fin d → ℝ} (hu : ∀ i, 1 ≤ u i) :
    (Yᴴ * Y).permanent.re ≤ (Yᴴ * diagReal u * Y).permanent.re := by
  have he : diagReal (fun _ : Fin d => (1 : ℝ)) = 1 := by simp [diagReal]
  have hh := moment_mono (coeff Y)
    (w:=fun _ => ∏ _ : Fin n, (1:ℝ)) (v:=fun x => ∏ i, u (x i))
    (fun _ _ => rfl) (fun σ x => Equiv.prod_comp σ.symm (fun i => u (x i)))
    (fun x => Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => hu (x i)))
  rw [diagonal_moment Y (fun _ => 1),he,Matrix.mul_one,diagonal_moment] at hh
  exact hh

theorem plus_growth (h : Cone d H) {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    expected H ≤ expected (pull (plus a) H) := by
  induction h with
  | atom Y =>
    rw [pull_roots,show expected _ = _ from (roots_mean Y).value,
      show expected _ = _ from (roots_mean ((plus a)ᴴ * Y)).value,
      conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Yᴴ,
      plus,root_star,root_sq (fun i => add_nonneg zero_le_one (ha i))]
    exact more_slots Y fun i => le_add_of_nonneg_right (ha i)
  | add h₁ h₂ ih₁ ih₂ =>
    rw [expected_add h₁ h₂]
    exact (add_le_add ih₁ ih₂).trans_eq
      (expected_add (pull_cone (plus a) h₁) (pull_cone (plus a) h₂)).symm
  | scale hc h ih =>
    rw [expected_scale h]
    exact (mul_le_mul_of_nonneg_left ih hc).trans_eq
      (expected_scale (pull_cone (plus a) h) _).symm

end Low
end Lieb
