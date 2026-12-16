module

public import LiebMasterReductionLean.QuartetData

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

set_option maxHeartbeats 2000000

theorem perm_corr (e : Edges) :
    (corr e).permanent = ↑(1 + S e + D e + 2*(T e).re + H e) := by
  rw [Five.perm_four]
  simp only [perm_three, submatrix_apply, H, S, D, Complex.ofReal_add,
    twice_re,N_cast,T,cycles,star_add,star_mul,star_star]
  norm_num [corr,Fin.succAbove,N_cast]
  ring

theorem det_corr (e : Edges) :
    (corr e).det = ↑(1 - S e + D e + 2*(T e).re - H e) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, submatrix_apply, H, S, D, Complex.ofReal_add,Complex.ofReal_sub,
    twice_re,N_cast,T,cycles,star_add,star_mul,star_star]
  norm_num [corr,Fin.succAbove,N_cast]
  ring

theorem line_corr (e : Edges) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    lineSum χ (corr e) = ↑(1 + D e + 2*(χ cycle * T e).re) := by
  obtain ⟨hf,ht,hc⟩ := three_values χ
  have he : χ cycle * χ cycle = star (χ cycle) := by rw [← sq]; exact (primitive (root_eq hn)).2.2
  have heq : lineSum χ (corr e) = ∑ g : A4, χ g * term (corr e) g.val := by
    unfold lineSum
    congr 2
    exact Subsingleton.elim _ _
  rw [heq,sum_A4, Fin.sum_univ_three]
  simp only [Fin.sum_univ_four,member,term,Fin.prod_univ_four,Complex.ofReal_add,twice_re,
    D,T,star_add,star_mul,star_star]
  norm_num [map_mul,hf,ht,hc,he,N_cast]
  norm_num [cycle,flip,turn,cross,Perm.mul_apply,swap_apply_def,corr]
  ring

theorem line_formula (e : Edges) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (lineSum χ (corr e)).re =
      1 + D e - (T e).re - (2 * (χ cycle).im)*(T e).im := by
  rw [line_corr e hn, Complex.ofReal_re, Complex.mul_re,(primitive (root_eq hn)).1]
  ring

theorem deficit (e : Edges) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (corr e).permanent.re - (lineSum χ (corr e)).re =
      S e + 3*(T e).re + (2 * (χ cycle).im)*(T e).im + H e := by
  rw [line_formula e hn,perm_corr,Complex.ofReal_re]
  ring

end Quartet
end Lieb
