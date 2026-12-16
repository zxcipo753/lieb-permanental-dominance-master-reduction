module

public import LiebMasterReductionLean.ClockTailMass

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Far
open Panels
def series (g : ℕ → Ramp) (l n : ℕ) :=
  mass (n+l)*(g (n+l)).eval (coefficient (n+l))

theorem append {g : ℕ → Ramp} {n l : ℕ} {b : ℝ} (r : Ramp) (h : l ≤ n)
    (hg : HasSum (series g n) b) :
    HasSum (series (fun i => if i < n then r else g i) l) (r.total l - r.total n + b) := by
  have ht := (hasSum_nat_add_iff' (n-l)).mpr (r.sum l)
  have he (i : ℕ) : i + (n-l) + l = i+n := by omega
  simp only [he] at ht
  have hs := ht.unique (r.sum n)
  apply (hasSum_nat_add_iff' (n-l)).mp
  have hp : (∑ i ∈ Finset.range (n-l), series (fun j => if j < n then r else g j) l i) =
      ∑ i ∈ Finset.range (n-l), mass (i+l)*r.eval (coefficient (i+l)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [series,ite_eq_left (by omega : i+l < n)]
  rw [hp,show r.total l - r.total n + b -
      (∑ i ∈ Finset.range (n-l), mass (i+l)*r.eval (coefficient (i+l))) = b by linarith only [hs]]
  refine hg.congr_fun fun i => ?_
  rw [series,series,he,ite_eq_right (by omega : ¬i+n<n)]

def Limits.total (p : Limits) :=
  ((p.band 0).total 0 - (p.band 0).total 80) +
    (((p.band 80).total 80 - (p.band 80).total 185) +
      (((p.band 185).total 185 - (p.band 185).total 320) + (p.band 320).total 320))

theorem Limits.sum (p : Limits) : HasSum (fun n => mass n*p.atAge n) p.total := by
  have h₃ : HasSum (series (fun _ => p.band 320) 320) ((p.band 320).total 320) :=
    (p.band 320).sum 320
  have h₂ := append (p.band 185) (by decide : 185 ≤ 320) h₃
  have h₁ := append (p.band 80) (by decide : 80 ≤ 185) h₂
  have h₀ := append (p.band 0) (by decide : 0 ≤ 80) h₁
  refine h₀.congr_fun fun n => ?_
  rw [series,Nat.add_zero,atAge]
  simp only [band,show 0 < (80:ℕ) by decide,show ¬(80:ℕ) < 80 by decide,
    show 80 < (185:ℕ) by decide,show ¬ (185:ℕ) < 80 by decide,
    show ¬(185:ℕ) < 185 by decide,show 185 < (320:ℕ) by decide,
    show ¬(320:ℕ) < 80 by decide,show ¬(320:ℕ) < 185 by decide,
    show ¬(320:ℕ) < 320 by decide,ite_true,ite_false]

theorem tail_sum (x : ℝ) :
    HasSum (fun n => mass n*tail x n) (mix x low.total high.total) := by
  refine (((low.sum).mul_left (1-shape x)).add ((high.sum).mul_left (shape x))).congr_fun fun n => ?_
  unfold tail mix blend
  ring

end Far

end Clock
end Lieb
