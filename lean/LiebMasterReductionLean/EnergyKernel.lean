module

public import LiebMasterReductionLean.PairTrace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs

variable {b : ℕ} {A : Pack 4 b}

def envelope (M : Square 4) : ℝ :=
  (prices (paired M) (fun C => energy C / 2)).permanent

theorem envelope_le {G : Square 4} (hp : G.PosSemidef) (hu : ∀ r, G r r = 1) :
    envelope G ≤ G.permanent.re := by
  have hb : (paired G).PosSemidef := hp.submatrix _
  have hn (r : Fin 2 × Fin 2) : paired G r r = 1 := hu _
  have hd (i) : energy (block (paired G) i i) = 2 * packetP (paired G) i :=
    unit_energy (block_psd hb i) (fun k => hn (i,k))
  have ha (C : Square 2) : energy Cᴴ = energy C := by
    simp only [energy,conjTranspose_apply,norm_star]
    rw [Finset.sum_comm]
  have he := energy_gain hb hn
  rw [show (paired G).permanent = G.permanent from perm_reindex _ _] at he
  rw [envelope,perm_two]
  simp only [prices,of_apply,hd,block_adjoint hb 0 1,ha]
  linarith only [he,sq_nonneg (energy (block (paired G) 0 1))]

theorem envelope_ge (M : Square 4) : pairAbs M ≤ envelope M := by
  rw [pair_unsigned,envelope]
  apply perm_mono
  · exact fun i j => weight_nonneg (block (paired M) i j)
  intro i j
  change weight (block (paired M) i j) ≤ energy (block (paired M) i j)/2
  linarith only [weight_energy (block (paired M) i j)]

def child (A : Pack 4 b) : Pack 2 b :=
  Matrix.of fun p q => (↑(energy (block (paired (block A p.1 q.1)) p.2 q.2)/2) : ℂ)

theorem child_psd (hp : A.PosSemidef) : (child A).PosSemidef := by
  let f := fun p : (Fin b × Fin 2) × Fin 2 => (p.1.1,pairing (p.1.2,p.2))
  let C := A.submatrix f f
  have hc : C.PosSemidef := hp.submatrix _
  let E := Matrix.of fun i j => ∑ r, ∑ s, (C ⊙ Cᵀ) (i,r) (j,s)
  have he : E.PosSemidef := sum_fibres_psd (hc.hadamard hc.transpose)
  have hx : child A = (↑(1/2 : ℝ) : ℂ) • E := by
    ext i j
    simp only [child,of_apply,energy,E,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_sum,norm_sq_complex,
      Matrix.hadamard_apply,transpose_apply]
    have hh (r s) : C (j,s) (i,r) = star (C (i,r) (j,s)) := (hc.isHermitian.apply (j,s) (i,r)).symm
    simp_rw [hh]
    rw [div_eq_inv_mul,one_div]
    rfl
  rw [hx]
  exact he.smul (cast_mono (by norm_num : (0:ℝ) ≤ 1/2))

theorem envelope_psd (hp : A.PosSemidef) :
    (prices A (fun M => (envelope M : ℂ))).PosSemidef := by
  have hh := signed_kernel_psd (child_psd hp)
  have he : prices A (fun M => (envelope M : ℂ)) = prices (child A) permanent := by
    ext i j
    simp only [prices,of_apply,envelope,perm_two,Complex.ofReal_add,Complex.ofReal_mul]
    rfl
  rwa [he]


theorem nonnegative (M : Square 4) : 0 ≤ pairAbs M :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem cross_unit (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) (i j : Fin b) :
    pairAbs (block A i j)^2 ≤ packetP A i * packetP A j := by
  have he := psd_edge (envelope_psd hp) i j
  simp only [prices,of_apply, Complex.ofReal_re,Complex.norm_real, Real.norm_eq_abs,sq_abs] at he
  have hd (k : Fin b) : envelope (block A k k) ≤ packetP A k :=
    envelope_le (block_psd hp k) (fun r => hu (k,r))
  exact ((pow_le_pow_left₀ (nonnegative _) (envelope_ge _) 2).trans he).trans
    (mul_le_mul (hd i) (hd j) ((nonnegative _).trans (envelope_ge _)) (packetP_nonneg hp i))

theorem scale_price {B : Pack 4 b} {u : Fin b × Fin 4 → ℝ}
    (he : Rescaling A B u) (hw : ∀ r, 0 ≤ u r) (i j : Fin b) :
    pairAbs (block A i j) = packetWeight u i * packetWeight u j * pairAbs (block B i j) := by
  rw [pairAbs,pairAbs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have ht : term (block A i j) g.val =
      ((packetWeight u i * packetWeight u j : ℝ) : ℂ) * term (block B i j) g.val := by
    simp only [packetWeight, Complex.ofReal_mul,Complex.ofReal_prod]
    exact scaled_term _ _ (fun k l => he (i,k) (j,l)) g.val
  rw [ht,norm_mul,Complex.norm_of_nonneg (mul_nonneg (packetWeight_nonneg hw i)
    (packetWeight_nonneg hw j))]

theorem cross_quartet (hp : A.PosSemidef) (i j : Fin b) :
    pairAbs (block A i j)^2 ≤ packetP A i * packetP A j := by
  obtain ⟨B,u,hB,hu,hw,he⟩ := normalize_all hp
  rw [scale_price he hw,packetP_scale he,packetP_scale he,mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left (cross_unit hB hu i j)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)

theorem reciprocal_quartet {d : ℕ} (X : Lists d 4 b) (i j : Fin b) :
    pairAbs (block (Xᴴ * X) i j) ≤ reciprocal X i j :=
  price_reciprocal X i j pairAbs fun _ hp => cross_quartet hp 0 1

end Pairs
end Lieb
