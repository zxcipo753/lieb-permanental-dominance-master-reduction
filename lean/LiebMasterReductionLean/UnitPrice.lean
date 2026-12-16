module

public import LiebMasterReductionLean.PacketFrame

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Balance
open Real

variable {a b : ℕ} {A : Pack a b} {L : Matrix (Fin b) (Fin b) ℝ}

def movingMatrix (L : Matrix (Fin b) (Fin b) ℝ) :=
  Matrix.of fun i j => if i = j then 0 else L i j

theorem moving_symm (hs : L.IsSymm) : (movingMatrix L).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [movingMatrix,of_apply,hs.apply i j,eq_comm (a:=j) (b:=i)]

theorem scaled_bound (hn : ∀ i j, 0 ≤ L i j) (hd : ∀ i, L i i ≤ 1)
    {u : Fin b → ℝ} (hp : ∀ i, 0 < u i) :
    L.permanent ≤ ∏ i, Real.sqrt (1+(∑ j, movingMatrix L i j * (u j/u i))^2) := by
  let V := Matrix.of fun i j => L i j * (u j/u i)
  have hv (i j) : 0 ≤ V i j := mul_nonneg (hn i j) (div_pos (hp j) (hp i)).le
  have he : V.permanent = L.permanent := by
    rw [scaled_perm (fun i => (u i)⁻¹) u (A:=V) (B:=L) (by
      intro i j
      rw [show V i j = L i j * (u j/u i) by rfl,div_eq_mul_inv]
      ring), Finset.prod_inv_distrib,inv_mul_cancel₀ (Finset.prod_pos (fun i _ => hp i)).ne',
      one_mul]
  refine he.ge.trans ((Reveal.product_bound hv).trans (Finset.prod_le_prod₀
    (fun _ _ => Real.sqrt_nonneg _) ?_))
  intro i _
  have hm : ∑ j, movingMatrix L i j * (u j/u i) = Reveal.moving V i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show movingMatrix L i i = 0 from ite_eq_left rfl,zero_mul,zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [movingMatrix,of_apply,ite_eq_right (Finset.mem_erase.mp hj).1.symm]
    rfl
  rw [hm, show V i i = L i i by simp [V,(hp i).ne']]
  exact Real.sqrt_le_sqrt (add_le_add (by simpa using pow_le_pow_left₀ (hn i i) (hd i) 2) le_rfl)

theorem unit_positive (hA : A.PosSemidef) (hu : ∀ r, A r r = 1) : 0 < A.permanent.re := by
  have hh := value_positive hA (fun i => lt_of_lt_of_le
    (show 0 < packetQ A i by simp [packetQ,block,hu]) (packet_sandwich hA i).2) Finset.univ
  rwa [value_univ] at hh

theorem row_frame (ha : 3 ≤ a) (hu : ∀ r, A r r = 1)
    (hn : ∀ i j, 0 ≤ L i j) (hc : ∀ i j, i ≠ j → L i j ≤ 1)
    (hr : ∀ i j, i ≠ j → L i j ^ 2 ≤ ∏ k, rowEnergy (block A i j) k) (i j : Fin b) :
    frame (fun _ => 0) (movingMatrix L) i j ^ a ≤ ∏ k, rowEnergy (block A i j) k := by
  by_cases h : i = j
  · subst j
    simp only [frame,movingMatrix,of_apply,ite_true,add_zero,one_pow]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => zero_le_one)
      (fun k _ => Five.unit_energy hu i k)
  simp only [frame,movingMatrix,of_apply,ite_eq_right h,zero_add]
  exact (pow_le_pow_of_le_one (hn i j) (hc i j h) (by omega : 2 ≤ a)).trans (hr i j h)

/-- Section 6 unit-price estimate, also valid for the first alternative of
Theorem 4.1 when all diagonal prices are one. -/
theorem unit_price (ha : 3 ≤ a) (hA : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j) (hd : ∀ i, L i i ≤ 1)
    (hc : ∀ i j, i ≠ j → L i j ≤ 1)
    (hr : ∀ i j, i ≠ j → L i j ^ 2 ≤ ∏ k, rowEnergy (block A i j) k) :
    (L.permanent : ℂ) ≤ A.permanent := by
  have : NeZero a := ⟨by omega⟩
  have hh (i j) : 0 ≤ movingMatrix L i j := ite_nonneg le_rfl (hn i j)
  obtain ⟨u,hp,hm⟩ := frame_gain hA hu (fun _ => le_rfl) hh (moving_symm hs) (row_frame ha hu hn hc hr)
  simp only [zero_add] at hm
  refine (cast_mono ((scaled_bound hn hd hp).trans ?_)).trans (real_cast (permanent_nonneg hA)).le
  apply (Real.log_le_log_iff (Finset.prod_pos fun _ _ => by positivity) (unit_positive hA hu)).mp
  rw [Real.log_prod (fun _ _ => by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 6)
  rw [Finset.mul_sum]
  refine le_trans ?_ hm
  apply Finset.sum_le_sum
  intro i _
  rw [Real.log_sqrt (by positivity)]
  rw [show ∀ t : ℝ, 6 * (t/2) = 3*t from fun t => by ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha : (3:ℝ) ≤ a)
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

end Balance
end Lieb
