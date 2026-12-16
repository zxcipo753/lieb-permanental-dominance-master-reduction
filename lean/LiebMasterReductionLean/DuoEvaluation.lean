module

public import LiebMasterReductionLean.RadialSite

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Duo.Axes
open Real Tilt _root_.Lieb.Affine Fock PairAxes PairCov PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d)

open Trial
variable {x y : Index b}

def L (A : Pack 4 b) (x : Index b) : ℝ := 2 / √(2*p A x)

theorem p_formula (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x : Index b) :
    p A x = 1 + ‖block (split A) (label x) (label x) 0 1‖^2 := by
  have hv (i) : block (split A) (label x) (label x) i i = 1 := hu _
  have hh := block_psd (A:=split A) (hp.submatrix _) (label x)
  rw [p,packetP,perm_two,hv,hv,← hh.isHermitian.apply 1 0,
    ← norm_sq_complex,one_mul,Complex.add_re,Complex.ofReal_re,Complex.one_re]

theorem L_range (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x : Index b) :
    1 ≤ L A x ∧ L A x ≤ 1.415 := by
  have ht := p_formula hp hu x
  have he := psd_edge (block_psd (A:=split A) (hp.submatrix _) (label x)) 0 1
  have hv (i) : block (split A) (label x) (label x) i i = 1 := hu _
  rw [hv,hv,Complex.one_re,one_mul] at he
  have hn : 1 ≤ p A x := ht.symm ▸ le_add_of_nonneg_right (sq_nonneg _)
  have hh : 0 < √(2*p A x) := sqrt_pos.mpr (by linarith)
  rw [L,le_div_iff₀ hh,div_le_iff₀ hh]
  have hs := sq_sqrt (show 0 ≤ 2*p A x by linarith)
  constructor
  · nlinarith
  nlinarith

theorem L_price (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x : Index b) :
    L A x ^ 2 * p A x = 2 := by
  have h := p_pos hp hu x
  rw [L,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem normal_eq (x : Index b) :
    Z.normal x = ((L A x/2 : ℝ):ℂ) • (Z.cols x * (Z.cols x)ᴴ) := by
  rw [normal,Z.frame,show packet Z.X (label x) = Z.cols x from rfl,
    F,Z.gram_price,L,show 2 / √(2*p A x) / 2 = (√(2*p A x))⁻¹ by ring,Complex.ofReal_inv]

theorem T_large (hx : 0.1 < s x) :
    Z.T s x = ((k (s x)*L A x/2 : ℝ):ℂ) • (Z.cols x * (Z.cols x)ᴴ) := by
  rw [T,ite_eq_right (not_le.mpr hx),Z.normal_eq,smul_smul,← Complex.ofReal_mul,
    ← mul_div_assoc]

theorem self_load (hu : ∀ r, A r r = 1) (x : Index b) (i : Fin 2) :
    eval (Z.cols x * (Z.cols x)ᴴ) (Z.cols x) i = p A x := by
  rw [eval,← Z.gram_price,← Matrix.mul_assoc,Matrix.mul_assoc (_ᴴ * _),perm_two]
  have h := Z.gram_diag hu x
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> norm_num [h,mul_comm,add_comm]

theorem own (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (hx : 0.1 < s x) (i : Fin 2) :
    L A x * eval (Z.T s x) (Z.cols x) i = k (s x) := by
  rw [Z.T_large hx,eval_scale,Z.self_load hu]
  linarith only [congrArg (k (s x) * ·) (L_price hp hu x)]

end Duo.Axes
end Lieb
