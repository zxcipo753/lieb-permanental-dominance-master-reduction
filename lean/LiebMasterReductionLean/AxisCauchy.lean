module

public import LiebMasterReductionLean.AxisLoss

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairAxes
open Real
variable {d : ℕ}

namespace Spectrum
variable (a c : Spectrum d)

variable {s t : ℝ}

theorem dot_nn {u v : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ a.dot c u v :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hu i) (hv j)) (a.entries_nonneg c i j)

theorem dot_cauchy {u v p q : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (he : ∀ i, a.f i ^ 2 ≤ u i * p i) (hf : ∀ j, c.f j ^ 2 ≤ v j * q j) :
    a.dot c a.f c.f ^ 2 ≤ a.dot c u v * a.dot c p q := by
  let F (x : Fin d × Fin d) := u x.1 * v x.2 * a.entries c x.1 x.2
  let G (x : Fin d × Fin d) := p x.1 * q x.2 * a.entries c x.1 x.2
  have hn (x) : 0 ≤ F x :=
    mul_nonneg (mul_nonneg (hu _) (hv _)) (a.entries_nonneg c _ _)
  have hm (x) : 0 ≤ G x :=
    mul_nonneg (mul_nonneg (hp _) (hq _)) (a.entries_nonneg c _ _)
  have h : a.dot c a.f c.f ≤ ∑ x, √(F x) * √(G x) := by
    rw [dot,Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sqrt_mul (hn _)]
    apply Real.le_sqrt_of_sq_le
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul (he i) (hf j) (sq_nonneg _) (mul_nonneg (hu _) (hp _)))
      (sq_nonneg (a.entries c i j))
    dsimp only [F,G]
    linarith only [hh]
  refine (pow_le_pow_left₀ (a.dot_nn c a.nn c.nn) h 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => √(F x))
    (fun x => √(G x))).trans_eq ?_
  simp_rw [sq_sqrt (hn _),sq_sqrt (hm _)]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type G]
  rfl

theorem left_control (hs : 0 ≤ s) (ht : s ≤ 0.1) :
    a.dot c a.f c.f ^ 2 ≤ a.dot c (a.G s) c.f * (a.dot c a.f c.f + 0.05) := by
  refine (a.dot_cauchy c (a.G_nn s) c.nn (a.E_nn s) c.nn (a.factor_le s)
    (fun _ => (sq _).le)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (a.dot_nn c (a.G_nn _) c.nn)
  exact (a.dot_loss c (by positivity) (a.E_excess hs ht) c.nn c.cap).trans
    (add_le_add le_rfl (by linarith))

theorem both_control (hs : 0 ≤ s) (ht : s ≤ 0.1) (ht' : 0 ≤ t) (hu : t ≤ 0.1) :
    a.dot c a.f c.f ^ 2 ≤ a.dot c (a.G s) (c.G t) * (a.dot c a.f c.f + 0.1) := by
  refine (a.dot_cauchy c (a.G_nn s) (c.G_nn t) (a.E_nn s) (c.E_nn t)
    (a.factor_le s) (c.factor_le t)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (a.dot_nn c (a.G_nn _) (c.G_nn _))
  have hm := a.dot_loss c (by positivity) (a.E_excess hs ht) (c.E_nn t) (c.E_le hu)
  have hn := c.dot_loss a (by positivity) (c.E_excess ht' hu) a.nn a.cap
  rw [dot_swap c a,dot_swap c a] at hn
  linarith only [hm,hn,ht,hu]

end Spectrum
end PairAxes
end Lieb
