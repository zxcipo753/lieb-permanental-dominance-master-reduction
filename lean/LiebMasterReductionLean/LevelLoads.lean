module

public import LiebMasterReductionLean.LevelTrial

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
def coeff (G : Net (Fin b)) (s : Schedule) (n : ℕ) (i : Fin b) := atTime s.k (G.level i) n
def coeffs (G : Net (Fin b)) (s : Schedule) (L : Matrix (Fin b) (Fin b) ℝ)
    (n : ℕ) (i : Fin b) := Nested.scale L i * coeff G s n i

theorem coeff_nn (G : Net (Fin b)) (s : Schedule) (n : ℕ) (i : Fin b) :
    0 ≤ coeff G s n i := s.time_nn _ _

theorem coeff_hit {n : ℕ} {i : Fin b} (hi : i ∈ G.cut n) (s : Schedule) :
    coeff G s n i = s.k (n-G.level i) := ite_eq_left (G.mem_cut.mp hi)

theorem field_sum (h : Shape A L) (hn : ∀ i j, 0 ≤ L i j) (he : G.N = edges L)
    (s : Schedule) {n : ℕ} {i : Fin b} (hi : i ∈ G.cut n) :
    ∑ j, load L i j * coeff G s n j =
      s.k (n-G.level i)*threshold (Nested.scale L i)+G.field s i n := by
  rw [sum_load h hn,coeff_hit hi,Net.field,he]
  simp only [Net.cut,Finset.sum_filter,coeff,atTime,mul_ite,mul_zero]

theorem row_trial (hp : s.Fits) (h : Shape A L) (hu : ∀ r, A r r = 1)
    (hn : ∀ i j, 0 ≤ L i j) (he : G.N = edges L)
    {n : ℕ} {i : Fin b} (hi : i ∈ G.cut n) :
    s.F (Nested.scale L i) (n-G.level i) (G.field s i n) ≤
      trial A (coeffs G s L n) i - log (L i i) := by
  have hv := variances h hn (coeff_nn G s n) i
  rw [field_sum h hn he s hi,← add_assoc] at hv
  have hp' := increment_pos h hu (coeff_nn G s n)
    (by rw [coeff_hit hi]; exact s.pos _ : 0 < coeff G s n i)
  have ht : 0 ≤ G.field s i n :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (s.pos _).le
  have hh := grouped hp ⟨h.lo i,h.hi i⟩ ht hp' hv
  rw [scale_log h i] at hh
  rw [trial,show coeffs G s L n i = s.k (n-G.level i)*Nested.scale L i by
    rw [coeffs,coeff_hit hi,mul_comm],sub_eq_add_neg]
  exact hh

end Levels
end Lieb
