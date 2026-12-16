module

public import LiebMasterReductionLean.PairRows

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs

def half (G : Square 4) (i j : Fin 2) := energy (block (paired G) i j) / 2

theorem half_nonneg (G : Square 4) (i j : Fin 2) : 0 ≤ half G i j :=
  div_nonneg (energy_nonnegative _) (by norm_num)

theorem half_symm {G : Square 4} (hp : G.PosSemidef) (i j : Fin 2) :
    half G j i = half G i j := by
  have hb : (paired G).PosSemidef := hp.submatrix _
  rw [half,half,block_adjoint hb i j]
  simp only [energy,conjTranspose_apply,norm_star]
  rw [Finset.sum_comm]

theorem half_square {G : Square 4} (hp : G.PosSemidef) (i j : Fin 2) :
    half G i j ^ 2 ≤ half G i i * half G j j := by
  have hb : (paired G).PosSemidef := hp.submatrix _
  have he := psd_edge (energy_kernel hb) i j
  simp only [of_apply,Complex.norm_of_nonneg (energy_nonnegative _),Complex.ofReal_re] at he
  unfold half
  linarith only [he]

theorem half_diagonal {G : Square 4} (hp : G.PosSemidef) (hu : ∀ r, G r r = 1)
    (i r : Fin 2) : half G i i = rowEnergy (block (paired G) i i) r := by
  have hb : (paired G).PosSemidef := hp.submatrix _
  let C := block (paired G) i i
  have hx : C.PosSemidef := block_psd hb i
  have hn (k) : C k k = 1 := hu _
  change energy C / 2 = rowEnergy C r
  fin_cases r <;> norm_num [energy,rowEnergy,Fin.sum_univ_two,hn,← hx.isHermitian.apply 1 0,norm_star] <;> ring

theorem half_one {G : Square 4} (hp : G.PosSemidef) (hu : ∀ r, G r r = 1)
    (i : Fin 2) : 1 ≤ half G i i := by
  rw [half_diagonal hp hu i 0]
  exact Five.unit_energy (A:=paired G) (fun _ => hu _) _ _

theorem joined_energy (G : Square 4) (i j : Fin 2) (h : i ≠ j) (r : Fin 2) :
    rowEnergy G (pairing (i,r)) =
      rowEnergy (block (paired G) i i) r + rowEnergy (block (paired G) i j) r := by
  rw [rowEnergy, ← Equiv.sum_comp pairing (fun t => ‖G (pairing (i,r)) t‖^2),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl | rw [add_comm]; rfl

theorem half_product {G : Square 4} (hp : G.PosSemidef) (hu : ∀ r, G r r = 1)
    (i j : Fin 2) (h : i ≠ j) :
    half G i i^2 + 2 * half G i i * half G i j ≤ ∏ r : Fin 2, rowEnergy G (pairing (i,r)) := by
  rw [Fin.prod_univ_two,joined_energy G i j h,joined_energy G i j h,
    ← half_diagonal hp hu,← half_diagonal hp hu]
  let C := block (paired G) i j
  have he : half G i j = (rowEnergy C 0 + rowEnergy C 1)/2 := by
    rw [half,energy,Fin.sum_univ_two]; rfl
  rw [he]
  change _ ≤ (half G i i + rowEnergy C 0) * (half G i i + rowEnergy C 1)
  linarith only [mul_nonneg (energy_nonneg C 0) (energy_nonneg C 1)]

theorem envelope_value {G : Square 4} (hp : G.PosSemidef) :
    envelope G = half G 0 0 * half G 1 1 + half G 0 1^2 := by
  rw [envelope,perm_two,sq,← half_symm hp 0 1]
  change half G 0 0 * half G 1 1 + half G 0 1 * half G 1 0 = _
  rw [half_symm hp 0 1]

theorem envelope_one {G : Square 4} (hp : G.PosSemidef) (hu : ∀ r, G r r = 1) :
    1 ≤ envelope G := by
  rw [envelope_value hp]
  exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le (half_one hp hu 0)
    (half_one hp hu 1)) (sq_nonneg _)

theorem envelope_rows {G : Square 4} (hp : G.PosSemidef) (hu : ∀ r, G r r = 1) :
    envelope G ^ 2 ≤ ∏ k, rowEnergy G k := by
  rw [envelope_value hp, ← Equiv.prod_comp pairing (rowEnergy G), Fintype.prod_prod_type,
    Fin.prod_univ_two]
  have h₁ := half_product hp hu 0 1 (by decide)
  have h₂ := half_product hp hu 1 0 (by decide)
  rw [half_symm hp 0 1] at h₂
  have ha := half_nonneg G 0 0
  have hb := half_nonneg G 1 1
  have hc := half_nonneg G 0 1
  refine le_trans ?_ (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  linarith only [mul_le_mul_of_nonneg_right (half_square hp 0 1) (sq_nonneg (half G 0 1)),
    show 0 ≤ half G 0 0^2 * half G 1 1 * half G 0 1 by positivity,
    show 0 ≤ half G 1 1^2 * half G 0 0 * half G 0 1 by positivity, pow_nonneg hc 4]

end Pairs
end Lieb
