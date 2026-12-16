module

public import LiebMasterReductionLean.LevelLoads

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real Panels
open Nested Route
variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ} {S : Finset (Fin b)}
variable {s : Schedule} {G : Net (Fin b)}
open scoped Matrix.Norms.L2Operator
open Barrier

theorem realized (hs : s.Fits) (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Shape A L) (hn : ∀ i j, 0 ≤ L i j) (he : G.N = edges L) (n : ℕ) :
    G.lower s (Nested.scale L) n ≤ log (ratio A L (G.cut n)) := by
  have hh := Finset.sum_le_sum (s:=G.cut n) fun i hi => row_trial hs h hu hn he hi
  have hc := subset_trial (S:=G.cut n) hp hu (u:=coeffs G s L n)
    (fun i => mul_nonneg (Nested.scale_pos h i).le (coeff_nn _ _ _ _))
    (fun j hj => by rw [coeffs,coeff,atTime,ite_eq_right (mt G.mem_cut.mpr hj),mul_zero])
  rw [Finset.sum_sub_distrib] at hh
  rw [ratio,Real.log_div (value_pos hp hu _).ne'
    (Finset.prod_pos fun i _ => zero_lt_one.trans_le (h.lower i)).ne',
    Real.log_prod (fun i _ => (zero_lt_one.trans_le (h.lower i)).ne')]
  exact hh.trans (sub_le_sub hc le_rfl)

def Certified : Prop := ∃ s : Schedule, s.Fits ∧ s.Paid

/-- In the connected large-norm case the scalar schedule certificate
alone supplies a profitable nonempty cut. -/
theorem witness (hc : Certified) (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Shape A L) (hl : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (he : ∀ i j, i ≠ j → L i j ≤ √(L i i * L j j))
    (hk : Linked (edges L)) (hg : 0.7 < ‖edges L‖) :
    ∃ S : Finset (Fin b), S.Nonempty ∧ (1+edges L).permanent ≤ ratio A L S * Z (edges L) Sᶜ := by
  obtain ⟨s,hf,hs⟩ := hc
  obtain ⟨G,hG⟩ := network (edges_symm hl) (edges_nn hn) (edges_diag L) (edges_le h he) hk hg
  obtain ⟨n,hn'⟩ := G.average s (x:=Nested.scale L) (fun i => ⟨h.lo i,h.hi i⟩) hs
  by_contra! hz
  rw [← hG] at hz
  exact (G.deficit _ hz (ratio_pos hp hu h) n).not_ge
    (hn'.trans (realized hf hp hu h hn hG n))

end Levels
end Lieb
