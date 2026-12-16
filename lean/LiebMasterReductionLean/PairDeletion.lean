module

public import LiebMasterReductionLean.PairFace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Nested Route
variable {b : ℕ} {L : Matrix (Fin (b+1)) (Fin (b+1)) ℝ} {B : Pack 4 (b+1)}

theorem face_edges (L : Matrix (Fin (b+1)) (Fin (b+1)) ℝ) (z : Fin (b+1)) :
    edges (face L z) = face (edges L) z := by
  ext i j
  simp only [edges,face_apply,of_apply,Fin.succAbove_right_injective.eq_iff]

theorem face_data (h : Data B L) (z : Fin (b+1)) : Data (deletePacket B z) (face L z) := by
  exact ⟨fun _ => h.lower _,fun _ => h.upper _,fun _ _ => h.nn _ _,
    fun i j hij => h.cap _ _ (Fin.succAbove_right_injective.ne hij), fun _ _ => h.row _ _⟩

theorem face_sum (hs : L.IsSymm) (hd : ∀ i, L i i = 0) (z : Fin (b+1)) :
    ∑ i, L (z.succAbove i) z = radius L z := by
  rw [radius,Fin.sum_univ_succAbove _ z,hd,zero_add]
  exact Finset.sum_congr rfl fun i _ => hs.apply _ _

theorem face_cost_sum (hs : L.IsSymm) (hd : ∀ i, L i i = 0) (hn : ∀ i j, 0 ≤ L i j)
    (z : Fin (b+1)) :
    ∑ i, price (radius L i) ≤
      price (radius L z) + (∑ i, price (radius (face L z) i)) + radius L z/2 := by
  have hm (i : Fin b) : price (radius L (z.succAbove i)) ≤
      price (radius (face L z) i) + L (z.succAbove i) z/2 := by
    have he : radius L (z.succAbove i) = L (z.succAbove i) z + radius (face L z) i :=
      Fin.sum_univ_succAbove _ z
    rw [he]
    have ht := price_lipschitz
      (le_add_of_nonneg_left (hn (z.succAbove i) z) (a:=radius (face L z) i))
    linarith only [ht]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hm i
  rw [Finset.sum_add_distrib,← Finset.sum_div,face_sum hs hd z] at hh
  rw [Fin.sum_univ_succAbove _ z,add_assoc]
  exact add_le_add le_rfl hh

theorem small_cost (hn : ∀ i j, 0 ≤ L i j) (he : ∀ i j, L i j ≤ 1)
    {z : Fin (b+1)} (hz : signal L z ≤ 0.8) :
    price (radius L z) + radius L z/2 ≤ 0.54 := by
  obtain ⟨hr,ha,hb⟩ := radius_bounds hn he z
  have ht := hb.trans (pow_le_pow_left₀ (hr.trans ha) hz 2)
  unfold price
  linarith only [ht,pow_le_pow_left₀ hr ht 2,Real.log_le_sub_one_of_pos
    (by positivity : 0 < 1+radius L z^2)]

end Discount
end Lieb
