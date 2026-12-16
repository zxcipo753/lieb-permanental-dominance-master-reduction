module

public import LiebMasterReductionLean.CommonTrial

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Duo.Axes
open Real Tilt _root_.Lieb.Affine Fock PairAxes PairCov PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d)

def cols (i : Index b) : Axis.Columns d := packet Z.X (label i)
def weight (i : Index b) : Weight d := normalized (Z.cols i)

theorem gram_pair (i : Index b) : (Z.cols i)ᴴ * Z.cols i = block (split A) (label i) (label i) := by
  rw [cols,← packet_gram,Z.gram]

theorem gram_diag (hu : ∀ r, A r r = 1) (i : Index b) (j : Fin 2) :
    ((Z.cols i)ᴴ * Z.cols i) j j = 1 := by
  rw [Z.gram_pair]
  exact hu _

theorem gram_price (i : Index b) : ((Z.cols i)ᴴ * Z.cols i).permanent.re = p A i := by
  rw [Z.gram_pair]
  rfl

theorem roots_product : (∏ i, roots (Z.cols i)) = roots Z.X := by
  funext z
  rw [Finset.prod_apply]
  conv_rhs => rw [roots,Fintype.prod_prod_type]
  exact label.prod_comp fun i => roots (packet Z.X i) z

theorem weight_product : (∏ i, Z.weight i) = (∏ i, p A i)⁻¹ • roots Z.X := by
  rw [← Z.roots_product]
  funext z
  have hw (i : Index b) : Z.weight i = (p A i)⁻¹ • roots (Z.cols i) := by
    rw [← Z.gram_price i]; rfl
  simp only [hw,Finset.prod_apply,Pi.smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib,Finset.prod_inv_distrib]

theorem physical : expected (∏ i, Z.weight i) = ratio A := by
  rw [Z.weight_product,expected_scale (Cone.of_roots _),ratio,div_eq_inv_mul,
    show expected (roots Z.X) = _ from (roots_mean Z.X).value,Z.gram,reindex_split]

theorem T_small {x : Index b} (hx : s x ≤ 0.1) :
    Z.T s x = (Z.basis x).matrix ((Z.basis x).small (s x)) := by
  rw [T,ite_eq_left hx,clipped, ← Spectrum.matrix_scale]
  rfl

theorem T_psd (h : Balanced A s) (x : Index b) : (Z.T s x).PosSemidef := by
  by_cases hx : s x ≤ 0.1
  · rw [Z.T_small hx]
    exact (Z.basis x).matrix_psd _ ((Z.basis x).small_nn (h.nonneg x))
  rw [T,ite_eq_right hx,normal]
  exact ((Z.basis x).matrix_psd _ (Z.basis x).nn).smul (cast_mono (k_nonneg (h.nonneg x)))

theorem total_psd (h : Balanced A s) : (Z.total s).PosSemidef :=
  posSemidef_sum _ fun i _ => Z.T_psd h i

theorem incoming_psd (h : Balanced A s) (x : Index b) :
    (Z.total s - Z.T s x).PosSemidef := by
  rw [total,← Finset.sum_erase_eq_sub (Finset.mem_univ x)]
  exact posSemidef_sum _ fun i _ => Z.T_psd h i

end Duo.Axes
end Lieb
