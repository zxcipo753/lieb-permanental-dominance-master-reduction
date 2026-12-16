module

public import LiebMasterReductionLean.DimerOrder

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Dimers
open Real Set Filter Topology
variable {I : Type} [DecidableEq I] {S T : Finset I} {e f : I × I} {i j : I}
variable [Fintype I] {w a g : Weights I}

def starAt (i : I) (a : Weights I) : Prop := ∀ j k, j ≠ i → k ≠ i → a j k = 0

theorem star_change (ha : starAt i a) (w : Weights I) (S : Finset I) :
    Z (w+a) S = Z w S + sumEdge S (fun j k => a j k * Z w ((S.erase j).erase k)) := by
  let g := fun t : ℝ => fun j k => w j k + t * a j k
  let c := sumEdge S (fun j k => a j k * Z w ((S.erase j).erase k))
  have hg (t : ℝ) : HasDerivAt (fun u => Z (g u) S) c t := by
    have hd (j k) : HasDerivAt (fun u => g u j k) (a j k) t := by
      simpa [g] using ((hasDerivAt_id' t).mul_const (a j k)).const_add (w j k)
    refine (show c = _ from ?_) ▸ Z_deriv (g:=g) hd S
    unfold c sumEdge
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : a j k = 0
    · simp [h]
    have hh : i ∉ (S.erase j).erase k := by
      simp only [Finset.mem_erase]
      grind [starAt]
    refine congrArg (a j k * ·) (raw_eq (fun x hx y hy _ => ?_) _)
    have h₁ : x ≠ i := by rintro rfl; contradiction
    have h₂ : y ≠ i := by rintro rfl; contradiction
    simp [g,ha x y h₁ h₂]
  have hf (t : ℝ) : HasDerivAt (fun u => Z (g u) S - u*c) 0 t := by
    simpa only [one_mul,sub_self] using (hg t).fun_sub ((hasDerivAt_id' t).mul_const c)
  have hc := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv) 1 0
  have h₁ : g 1 = w + a := by funext x y; simp [g]
  have h₀ : g 0 = w := by funext x y; simp [g]
  rw [h₁,h₀,one_mul,zero_mul,sub_zero] at hc
  exact sub_eq_iff_eq_add.mp hc

def row (i : I) (u : I → ℝ) : Weights I := fun j k => if j = i then u k else 0

theorem row_change (hi : i ∈ S) (u : I → ℝ) (w : Weights I) :
    Z (w+row i u) S = Z w S + ∑ j ∈ S.erase i, u j * Z w ((S.erase i).erase j) := by
  rw [star_change (i:=i) (by intro j k hj _; simp [row,hj])]
  congr 1
  unfold sumEdge
  rw [Finset.sum_eq_single_of_mem i hi (by intro j _ hj; simp [row,hj])]
  simp [row]

end Dimers
end Lieb
