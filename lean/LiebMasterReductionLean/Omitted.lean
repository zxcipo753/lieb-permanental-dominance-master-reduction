module

public import LiebMasterReductionLean.Triangular

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {n : ℕ}

theorem omitted_psd {A : Square (n+1)} (hA : A.PosSemidef) : (omitted A).PosSemidef :=
  permanent_kernel_psd hA Fin.succAbove

theorem omitted_one : omitted (1 : Square (n+1)) = 1 := by
  have ht : (1 : Square (n+1)).IsUpperTriangular :=
    fun _ _ h => Matrix.one_apply_ne (ne_of_gt h)
  have hl := omitted_triangular ht
  have hh := (omitted_psd (PosSemidef.one (n := Fin (n+1)) (R := ℂ))).isHermitian
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · rw [hl h, Matrix.one_apply_ne h.ne]
  · change ((1 : Square (n+1)).submatrix i.succAbove i.succAbove).permanent = _
    rw [Matrix.submatrix_one _ (Fin.strictMono_succAbove i |>.injective), permanent_one, one_apply_eq]
  · rw [← hh.apply i j, hl h, star_zero, Matrix.one_apply_ne h.ne']

theorem omitted_adjoint (U : Square (n+1)) : omitted Uᴴ = (omitted U)ᴴ := by
  ext i j
  simp only [omitted, of_apply, Matrix.conjTranspose_apply, ← Matrix.conjTranspose_submatrix,
    perm_adjoint]

/-- Project the products with one slot omitted onto distinct-coordinate
products of an orthonormal basis. The residual Gram is positive. -/
theorem omitted_projection (U : Square (n+1)) :
    (omitted (Uᴴ * U) - (omitted U)ᴴ * omitted U).PosSemidef := by
  let W := fromCols (1 : Square (n+1)) U
  have hw : Wᴴ * W = fromBlocks 1 U Uᴴ (Uᴴ * U) := by
    have h : Wᴴ = fromRows 1 Uᴴ := by
      ext i j
      cases i <;> simp [W, Matrix.one_apply, eq_comm]
    rw [h, show W = _ from rfl, fromRows_mul_fromCols, one_mul, one_mul, mul_one]
  have hm := posSemidef_conjTranspose_mul_self W
  rw [hw] at hm
  let f : Fin (n+1) ⊕ Fin (n+1) → Fin n → Fin (n+1) ⊕ Fin (n+1) :=
    Sum.elim (fun i => Sum.inl ∘ i.succAbove) (fun j => Sum.inr ∘ j.succAbove)
  have hk := permanent_kernel_psd hm f
  have hb : (fromBlocks (omitted (1 : Square (n+1))) (omitted U) (omitted Uᴴ)
      (omitted (Uᴴ * U))).PosSemidef := by
    convert hk using 1
    ext i j
    cases i <;> cases j <;> rfl
  rw [omitted_one, omitted_adjoint] at hb
  let _ : Invertible (1 : Square (n+1)) := isUnit_one.invertible
  have he := (PosDef.fromBlocks₁₁ _ _ PosDef.one).mp hb
  simpa using he

theorem one_le_det_add {A : Square n} (hA : A.PosSemidef) :
    1 ≤ (1 + A).det := by
  let U := hA.isHermitian.eigenvectorUnitary
  let D : Square n := diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)
  have e : 1 + A = Unitary.conjStarAlgAut ℂ (Square n) U (1 + D) := by
    rw [map_add, map_one]
    exact congrArg (1 + ·) hA.isHermitian.spectral_theorem
  rw [e, Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_comm _ (1 + D).det,
    mul_assoc, ← det_mul, U.property.2, det_one, mul_one]
  unfold D
  rw [← Matrix.diagonal_one, diagonal_add, det_diagonal]
  refine Finset.prod_le_prod₀ (f := fun _ => (1 : ℂ)) (fun _ _ => zero_le_one)
    (fun i _ => le_add_of_nonneg_right (Complex.nonneg_iff.mpr ⟨hA.eigenvalues_nonneg i, rfl⟩)) |>.trans' ?_
  simp

theorem gram_det_lower {A V : Square n} (hA : A.PosSemidef)
    (h : (A - Vᴴ * V).PosSemidef) : (Vᴴ * V).det ≤ A.det := by
  by_cases hv : V.det = 0
  · rw [det_mul, hv, mul_zero]
    exact hA.det_nonneg
  have hV := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hv)
  have hv' := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hv)
  let B := V⁻¹ᴴ * (A - Vᴴ * V) * V⁻¹
  have hb : B.PosSemidef := h.conjTranspose_mul_mul_same _
  have he : Vᴴ * (1 + B) * V = A := by
    rw [Matrix.mul_add, mul_one, Matrix.add_mul]
    unfold B
    rw [← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, ← Matrix.conjTranspose_mul, hv',
      conjTranspose_one, one_mul, Matrix.mul_assoc, hv', mul_one, add_sub_cancel]
  have hl := mul_le_mul_of_nonneg_left (one_le_det_add hb)
    (posSemidef_conjTranspose_mul_self V).det_nonneg
  rw [mul_one] at hl
  refine hl.trans (le_of_eq ?_)
  conv_rhs => rw [← he, det_mul, det_mul]
  rw [det_mul]
  ring

/-- Determinant estimate for the omitted-root kernel, in every order.
The triangular argument avoids a limiting step at singular inputs. -/
theorem omitted_volume {G : Square (n+1)} (hG : G.PosSemidef) :
    G.det ^ n ≤ (omitted G).det := by
  obtain ⟨U,hu,rfl⟩ := triangular_factor hG
  cases n with
  | zero =>
    simp [omitted, permanent_isEmpty]
  | succ n =>
    by_cases h0 : U.det = 0
    · rw [det_mul, h0, mul_zero, zero_pow (by omega)]
      exact (omitted_psd hG).det_nonneg
    have h := gram_det_lower (omitted_psd hG) (omitted_projection U)
    rw [det_mul, det_conjTranspose, omitted_det hu h0, star_pow] at h
    rwa [det_mul, det_conjTranspose, mul_pow]

end Lieb
