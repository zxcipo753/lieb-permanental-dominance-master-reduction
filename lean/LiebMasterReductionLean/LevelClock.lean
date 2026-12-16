module

public import LiebMasterReductionLean.LevelGlobal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
theorem mass_sum : HasSum mass 1 := by
  have hp : ρ^5 < 1 := by norm_num [ρ]
  have h := (hasSum_geometric_of_lt_one (pow_nonneg rho_pos.le 5) hp).mul_left (1-ρ^5)
  rw [mul_inv_cancel₀ (sub_pos.mpr hp).ne'] at h
  refine h.congr_fun fun n => ?_
  rw [mass,survive,scale,← pow_mul,← pow_mul,mul_comm 5]

theorem clock_sum (l : ℕ) {f : ℕ → ℝ} {a : ℝ} (h : HasSum (fun n => mass n*f n) a) :
    HasSum (fun n => if l ≤ n then mass n*f (n-l) else 0) (survive l*a) := by
  apply (hasSum_nat_add_iff' l).mp
  rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))),sub_zero]
  refine (h.mul_left (survive l)).congr_fun fun n => ?_
  rw [add_comm n l,ite_eq_left (Nat.le_add_right l n),Nat.add_sub_cancel_left,mass_add,mul_assoc]

namespace Net
variable {ι : Type} [Fintype ι] (G : Net ι)

theorem cut_sum {f : ι → ℕ → ℝ} {a : ι → ℝ} (h : ∀ i, HasSum (fun n => mass n*f i n) (a i)) :
    HasSum (fun n => mass n * ∑ i ∈ G.cut n, f i (n - G.level i))
      (∑ i, survive (G.level i) * a i) := by
  have hh := hasSum_sum (s:=Finset.univ) fun i _ => clock_sum (G.level i) (h i)
  refine hh.congr_fun fun n => ?_
  simp only [cut,Finset.mul_sum,Finset.sum_filter,mul_ite,mul_zero]

theorem bill_sum [LinearOrder ι] :
    HasSum (fun n => mass n * ∑ i ∈ G.cut n, G.bill i)
      (∑ i, survive (G.level i) * G.bill i) :=
  G.cut_sum (f:=fun i _ => G.bill i) fun i => by simpa using mass_sum.mul_right (G.bill i)

end Net

end Levels
end Lieb
