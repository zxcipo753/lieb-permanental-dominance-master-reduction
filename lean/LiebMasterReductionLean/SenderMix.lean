module

public import LiebMasterReductionLean.WeakSender
public import LiebMasterReductionLean.WeakReceiver

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairAxes.Spectrum
open Real Tilt _root_.Lieb.Affine Fock PairCov PairCov.Trial Axis
variable {d : ℕ} (S : Spectrum d) {X : Columns d}

variable (Y : Spectrum d) (i : Fin d) {t : ℝ} {u v : Fin d → ℝ}

def mix (v : Fin d → ℝ) := ∑ j, S.entries Y i j * v j

theorem mix_nn (h : ∀ j, 0 ≤ v j) : 0 ≤ S.mix Y i v :=
  Finset.sum_nonneg fun j _ => mul_nonneg (S.entries_nonneg Y i j) (h j)

theorem mix_le (h : ∀ j, v j ≤ 1) : S.mix Y i v ≤ 1 := by
  refine le_trans ?_ (S.rows Y i).le
  exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (S.entries_nonneg Y i j) (h j)

theorem mix_square (v : Fin d → ℝ) :
    (S.mix Y i v)^2 ≤ S.mix Y i (fun j => v j^2) := by
  have h := Finset.sum_nonneg (s:=Finset.univ) fun j _ =>
    mul_nonneg (S.entries_nonneg Y i j) (sq_nonneg (v j-S.mix Y i v))
  let m := S.mix Y i v
  have he (j : Fin d) : S.entries Y i j * (v j-S.mix Y i v)^2 =
      S.entries Y i j * (v j)^2 - (S.entries Y i j*v j)*(2*m) + S.entries Y i j*m^2 := by
    unfold m
    ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,S.rows Y i] at h
  change 0 ≤ S.mix Y i (fun j => v j^2) - m*(2*m) + 1*m^2 at h
  change m^2 ≤ _
  linarith

theorem mix_rotate (v : Fin d → ℝ) :
    (rotate S (Y.matrix v) i i).re = S.mix Y i v := by
  have he : rotate S (Y.matrix v) = S.inner Y * diagReal v * (S.inner Y)ᴴ := by
    simp only [rotate,matrix,inner,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [he,sum_row,Complex.ofReal_re]
  rfl

theorem mix_split (h : ∀ j, Y.f j = u j+v j) :
    S.mix Y i Y.f = S.mix Y i u+S.mix Y i v := by
  unfold mix
  simp_rw [h,mul_add,Finset.sum_add_distrib]

def kept (t : ℝ) (j : Fin d) := if t ≤ 2*Y.f j then Y.f j else 0
def cut (t : ℝ) (j : Fin d) := if t ≤ 2*Y.f j then 0 else Y.f j

theorem kept_nn (t : ℝ) (j : Fin d) : 0 ≤ Y.kept t j := by
  unfold kept
  split
  · exact Y.nn j
  exact le_rfl

theorem kept_cap (t : ℝ) (j : Fin d) : Y.kept t j ≤ 1 := by
  unfold kept
  split
  · exact Y.cap j
  exact zero_le_one

theorem cut_nn (t : ℝ) (j : Fin d) : 0 ≤ Y.cut t j := by
  unfold cut
  split
  · exact le_rfl
  exact Y.nn j

theorem mix_sum (t : ℝ) :
    S.mix Y i Y.f = S.mix Y i (Y.kept t)+S.mix Y i (Y.cut t) := by
  exact S.mix_split Y i fun j => by unfold kept cut; split <;> ring

theorem G_decompose (ht : 0 < t) (j : Fin d) :
    Y.G t j = Y.kept t j+2/t*(Y.cut t j)^2 := by
  rw [G,ite_eq_right (not_le.mpr ht),kept,cut]
  split
  next h =>
    rw [min_eq_left ((le_div_iff₀ ht).mpr (by nlinarith [Y.nn j]))]
    ring
  next h =>
    rw [min_eq_right ((div_le_iff₀ ht).mpr (by nlinarith [Y.nn j]))]
    ring

theorem mix_G (ht : 0 < t) :
    S.mix Y i (Y.G t) = S.mix Y i (Y.kept t)+2/t*S.mix Y i (fun j => (Y.cut t j)^2) := by
  unfold mix
  simp_rw [Y.G_decompose ht,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg (_+·) (Finset.sum_congr rfl fun j _ => by ring)

end PairAxes.Spectrum
end Lieb
