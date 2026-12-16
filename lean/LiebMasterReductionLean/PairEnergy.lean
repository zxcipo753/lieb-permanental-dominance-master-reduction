module

public import LiebMasterReductionLean.PairReciprocal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs

variable {b : ℕ} {A : Pack 2 b}

def weight (M : Square 2) := (modulus M).permanent
def energy (M : Square 2) := ∑ r, ∑ s, ‖M r s‖^2

theorem weight_nonneg (C : Square 2) : 0 ≤ weight C := by
  simp only [weight,perm_two,modulus,map_apply]
  positivity

theorem weight_adj (C : Square 2) : weight Cᴴ = weight C := by
  rw [weight,weight,modulus_adjoint, permanent_transpose]

theorem weight_diag {G : Square 2} (hp : G.PosSemidef) :
    weight G = G.permanent.re := (congrArg Complex.re (two_modulus_diag hp))

theorem weight_energy (C : Square 2) : 2 * weight C ≤ energy C := by
  simp only [weight,perm_two,modulus,map_apply,energy,Fin.sum_univ_two]
  linarith only [sq_nonneg (‖C 0 0‖ - ‖C 1 1‖),sq_nonneg (‖C 0 1‖ - ‖C 1 0‖)]

theorem unit_energy {C : Square 2} (hp : C.PosSemidef) (hu : ∀ i, C i i = 1) :
    energy C = 2 * C.permanent.re := by
  rw [← weight_diag hp]
  simp only [weight,perm_two,modulus,map_apply,energy,Fin.sum_univ_two,hu,norm_one,
    ← hp.isHermitian.apply 1 0,norm_star]
  ring

theorem energy_kernel (hp : A.PosSemidef) :
    (Matrix.of fun i j => (↑(energy (block A i j)) : ℂ)).PosSemidef := by
  have hh := sum_fibres_psd (hp.hadamard hp.transpose)
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) hh
  ext i j
  simp only [Matrix.of_apply,Matrix.hadamard_apply,Matrix.transpose_apply,energy,
    Complex.ofReal_sum, norm_sq_complex]
  apply Finset.sum_congr rfl
  intro r _
  refine Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (A (i,r) (j,s) * ·) (hp.isHermitian.apply (j,s) (i,r)).symm

theorem unit_cross (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) (i j : Fin b) :
    weight (block A i j)^2 ≤ packetP A i * packetP A j := by
  have h := psd_edge (energy_kernel hp) i j
  have he : 0 ≤ energy (block A i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [of_apply, Complex.norm_of_nonneg he, Complex.ofReal_re,
    unit_energy (block_psd hp i) (fun k => hu (i,k)),
    unit_energy (block_psd hp j) (fun k => hu (j,k))] at h
  unfold packetP
  linarith only [h, pow_le_pow_left₀ (mul_nonneg (by norm_num) (weight_nonneg _))
    (weight_energy (block A i j)) 2]

theorem weight_scale {B : Pack 2 b} {w : Fin b × Fin 2 → ℝ}
    (he : Rescaling A B w) (hw : ∀ r, 0 ≤ w r) (i j : Fin b) :
    weight (block A i j) = packetWeight w i * packetWeight w j * weight (block B i j) := by
  apply scaled_perm (fun r => w (i,r)) (fun r => w (j,r))
  intro r s
  change ‖A (i,r) (j,s)‖ = w (i,r) * ‖B (i,r) (j,s)‖ * w (j,s)
  rw [he,norm_mul,norm_mul,Complex.norm_of_nonneg (hw _),Complex.norm_of_nonneg (hw _)]

theorem cross (hp : A.PosSemidef) (i j : Fin b) :
    weight (block A i j)^2 ≤ packetP A i * packetP A j := by
  obtain ⟨B,w,hB,hu,hw,he⟩ := normalize_all hp
  rw [weight_scale he hw,packetP_scale he,packetP_scale he,mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left (unit_cross hB hu i j)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)

end Pairs
end Lieb
