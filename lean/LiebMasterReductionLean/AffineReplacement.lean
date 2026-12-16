module

public import LiebMasterReductionLean.ProjectionEnergy
public import LiebMasterReductionLean.SmallPairGain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fock
open Tilt _root_.Lieb.Affine MeasureTheory Marginal
open PairAxes PairCov PairCov.Trial
variable {d n : ℕ} (a : Spectrum d) (b : Fin d → ℝ)

def column (i : Fin d) : Fin d → ℂ := fun k => a.U.val k i

theorem unit_column (i : Fin d) : square (column a i) = 1 :=
  gram_unit (Y:=a.U.val) (fun j => by rw [show a.U.valᴴ * a.U.val = 1 from
    a.U.property.1,one_apply_eq]) i

theorem rotated_entry (M : Square d) (i : Fin d) :
    star (column a i) ⬝ᵥ (M *ᵥ column a i) = rotate a M i i := by
  rw [rotate,Matrix.mul_assoc]
  rfl

theorem site_cone (hb : ∀ i, 0 ≤ b i) (ht : ∑ i, b i ≤ 1) : Cone d (site a b) := by
  let f (i : Fin d) : Weight d := b i • (fun z => ‖proj (column a i) z‖^2)
  have h : site a b = (fun _ => 1 - ∑ i, b i) + ∑ i, f i := by
    funext z
    rw [site,Q_eq,diag_quad,Pi.add_apply,Finset.sum_apply]
    rfl
  rw [h]
  exact (Cone.constant (sub_nonneg.mpr ht)).add
    (Cone.sum _ f fun i _ => Cone.scale (hb i) (Cone.linear _))

theorem site_mean : Mean (site a b) 1 := by
  refine rotation (Q_mean b) (Q_cont b) a.U.valᴴ ?_
  rw [conjTranspose_conjTranspose]
  exact a.U.property.2

theorem site_energy (Y : ArrayM d n) :
    expected (site a b * roots Y) =
      (Yᴴ * Y).permanent.re + (a.matrix b * Marginal.density Y).trace.re := by
  have hi (i : Fin d) := (((proj_integral (column a i) Y).sub (roots_mean Y)).mul (b i))
  have he := (roots_mean Y).add (Mean.sum hi)
  refine (he.change (g:=site a b * roots Y) ?_ ?_).value
  · intro z
    rw [Pi.mul_apply,site,Q,_root_.Lieb.Affine.delta,add_mul,one_mul,Finset.sum_mul]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    change b i * (‖proj (column a i) z‖^2 * roots Y z - roots Y z) =
      b i * (‖proj (column a i) z‖^2 - 1) * roots Y z
    ring
  rw [trace_local]
  simp_rw [unit_column,one_mul,add_sub_cancel_left,rotated_entry]

def normalized (X : ArrayM d n) : Weight d :=
  (Xᴴ*X).permanent.re⁻¹ • roots X

theorem normalized_mean (X : ArrayM d n) (hp : 0 < (Xᴴ*X).permanent.re) :
    Mean (normalized X) 1 :=
  ((roots_mean X).mul _).change (fun _ => rfl) (inv_mul_cancel₀ hp.ne')

/-- The constant and the first exchange suffice to replace a normalized
packet by any affine site below its one-slot density. -/
theorem site_below {m : ℕ} (X : ArrayM d m) (hp : 0 < (Xᴴ*X).permanent.re)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i, b i ≤ 1)
    (h : (Marginal.density X - ((Xᴴ*X).permanent.re : ℂ) • a.matrix b).PosSemidef) :
    Below (site a b) (normalized X) := by
  refine Below.of_roots (site_cone a b hb ht) (Cone.scale (by positivity) (Cone.atom X)) ?_
  intro n Y
  cases n with
  | zero =>
    have hz : roots Y = 1 := by ext; simp [roots]
    rw [hz,mul_one,mul_one]
    exact le_of_eq ((site_mean a b).value.trans (normalized_mean X hp).value.symm)
  | succ n =>
    have he := trace_positive h (density_psd Y)
    rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
    rw [site_energy,normalized,smul_mul_assoc,expected_scale ((Cone.atom X).mul (Cone.atom Y)),
      ← div_eq_inv_mul,le_div_iff₀ hp]
    linarith only [he,mean_join X Y]

end Fock
end Lieb
