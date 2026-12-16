module

public import LiebMasterReductionLean.PairSmallCap
public import LiebMasterReductionLean.TiltFrame

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairAxes
open Real
variable {d : ℕ}

structure Spectrum (d : ℕ) where
  U : unitaryGroup (Fin d) ℂ
  f : Fin d → ℝ
  nn : ∀ i, 0 ≤ f i
  unit : ∑ i, f i ^ 2 = 1
  support : (Finset.univ.filter fun i => f i ≠ 0).card ≤ 2

def Spectrum.matrix (a : Spectrum d) (v : Fin d → ℝ) :=
  a.U.val * Tilt.diagReal v * a.U.valᴴ

theorem spectrum_of_rank {M : Square d} (hp : M.PosSemidef) (hr : M.rank ≤ 2)
    (hu : (M*M).trace.re = 1) : ∃ a : Spectrum d, a.matrix a.f = M := by
  have hs : (Finset.univ.filter fun i => hp.isHermitian.eigenvalues i ≠ 0).card ≤ 2 := by
    rw [hp.isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at hr
    exact hr
  rw [Five.trace_square hp.isHermitian] at hu
  exact ⟨⟨hp.isHermitian.eigenvectorUnitary,hp.isHermitian.eigenvalues,
    hp.eigenvalues_nonneg,hu,hs⟩,hp.isHermitian.spectral_theorem.symm⟩

namespace Spectrum
variable (a : Spectrum d)

theorem cap (i : Fin d) : a.f i ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← a.unit]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (a.f j)) (Finset.mem_univ i)

theorem large : ∃ i, 0.5 ≤ a.f i := by
  by_contra! h
  let s := Finset.univ.filter fun i => a.f i ≠ 0
  have ht : ∑ i ∈ s, a.f i ^ 2 = 1 := by
    rw [← a.unit]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i hi hn
    have hz : a.f i = 0 := by simpa [s] using hn
    rw [hz]; norm_num
  have h₁ := Finset.sum_le_sum (s:=s) fun i _ => pow_le_pow_left₀ (a.nn i) (h i).le 2
  rw [Finset.sum_const,nsmul_eq_mul,ht] at h₁
  have h₂ : (s.card:ℝ) ≤ 2 := by exact_mod_cast a.support
  linarith

theorem single_minor : ∃ i, ∀ j, 0 < a.f j → a.f j < 0.5 → j = i := by
  obtain ⟨l,hl⟩ := a.large
  by_cases h : ∃ j, 0 < a.f j ∧ a.f j < 0.5
  · obtain ⟨i,hi,hu⟩ := h
    refine ⟨i,fun j hj hv => ?_⟩
    by_contra he
    have hil : i ≠ l := fun e => by rw [e] at hu; linarith
    have hjl : j ≠ l := fun e => by rw [e] at hv; linarith
    have hm : ({j,i,l} : Finset (Fin d)) ⊆ Finset.univ.filter (fun x => a.f x ≠ 0) := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl <;> simp <;> linarith
    have hc := (Finset.card_le_card hm).trans a.support
    simp [he,hil,hjl] at hc
  exact ⟨l,fun j hj h' => (h ⟨j,hj,h'⟩).elim⟩

end Spectrum
end PairAxes
end Lieb
