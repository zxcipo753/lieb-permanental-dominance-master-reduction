module

public import LiebMasterReductionLean.PairDeletion

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Nested Route

theorem dense_three {A : Pack 4 3} {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Data A L)
    (hs : ∀ i, 1.2 ≤ signal (edges L) i) :
    (∑ i, log (L i i)) + (∑ i, price (radius (edges L) i)) + 0.54 ≤ log A.permanent.re := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    face_margin (scale_lo h i) (scale_hi h i) (edges_diag L) (edges_nn h.nn) (edge_le h) i (hs i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hh := log_gain hp hu h
  rw [Finset.sum_add_distrib] at hh
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he,hh]

theorem deletion_bound {A : Pack 4 4} {L : Matrix (Fin 4) (Fin 4) ℝ}
    (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Data A L)
    (hs : L.IsSymm) (hd : ∀ i, L i i ≤ packetP A i) (he : 0 < excess (edges L))
    {z : Fin 4} (hz : signal (edges L) z ≤ 0.8) :
    L.permanent ≤ A.permanent.re := by
  have hn := edges_nn h.nn
  have hf : ∀ i, 1.2 ≤ signal (edges (face L z)) i := by
    rw [face_edges]
    exact face_dense (edges_symm hs) (edges_diag _) hn he hz
  have hb := delete_psd hp z
  have hu' (r) : deletePacket A z r r = 1 := hu _
  have ha := dense_three hb hu' (face_data h z) hf
  rw [face_edges] at ha
  have ht := face_cost_sum (edges_symm hs) (edges_diag _) hn z
  have hr := small_cost hn (edge_le h) hz
  have hc := Balance.unit_positive hb hu'
  have hj := Real.log_le_log (mul_pos (pos h z) hc)
    ((mul_le_mul_of_nonneg_right (hd z) hc.le).trans (delete_cut hp z))
  rw [Real.log_mul (pos h z).ne' hc.ne'] at hj
  apply of_log hp hu h
  rw [Finset.sum_add_distrib,Fin.sum_univ_succAbove (fun i => log (L i i)) z]
  simp_rw [face_apply] at ha
  linarith only [ha,ht,hr,hj]

end Discount
end Lieb
