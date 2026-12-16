module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

open Classical in
/-! ### Core Definitions: Permanent, Subgroup Immanant, and Irreducible Characters -/

/-- The permanent of an `n × n` complex matrix. -/
def permanent {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℂ :=
  ∑ σ : Equiv.Perm n, ∏ i : n, A i (σ i)

/-- The generalized matrix function (subgroup immanant) associated to `H ≤ S_n` and `χ : H → ℂ`. -/
noncomputable def immanant {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Equiv.Perm n)) (χ : H → ℂ) (A : Matrix n n ℂ) : ℂ :=
  letI := Classical.decPred (· ∈ H)
  ∑ σ : H, χ σ * ∏ i : n, A i (σ.1 i)

/-- The character of a complex matrix representation `ρ : G →* M_d(ℂ)`. -/
def repChar {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) : ℂ :=
  (ρ g).trace

/-- A complex matrix representation `ρ : G →* M_d(ℂ)` of a finite group `G` is irreducible
if and only if its character has unit `L²` norm: `∑_{g ∈ G} |χ_ρ(g)|² = |G|`. -/
def IsIrredMatrixRep {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∑ g : G, Complex.normSq (repChar ρ g) = (Fintype.card G : ℝ)

/-- Degree of a representation: `χ_ρ(1) = d`. -/
lemma repChar_one {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    repChar ρ 1 = (d : ℂ) := by
  simp [repChar, Matrix.trace_one]

/-- Every irreducible matrix representation has strictly positive degree `d > 0`. -/
lemma IsIrredMatrixRep.pos_deg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (hρ : IsIrredMatrixRep ρ) : 0 < d := by
  by_contra h0
  have hd : d = 0 := Nat.eq_zero_of_not_pos h0
  subst hd
  have hsum : ∑ g : G, Complex.normSq (repChar ρ g) = 0 := by
    simp [repChar, Matrix.trace]
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  linarith [hρ.symm]

/-- `repChar` is a class function. -/
lemma repChar_conj {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g h : G) :
    repChar ρ (g * h * g⁻¹) = repChar ρ h := by
  simp only [repChar, map_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

/-! ### Gram Factorization and Weyl's Unitarian Trick -/

/-- Every Hermitian positive-semidefinite matrix admits a Gram factorization `A = Vᴴ * V`. -/
lemma posSemidef_exists_gram {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ V : Matrix n n ℂ, A = Vᴴ * V := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))
  refine ⟨D * Uᴴ, ?_⟩
  have hD_herm : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    split_ifs with h
    · norm_cast
      exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    · rfl
  calc
    A = ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ)) hA.isHermitian.eigenvectorUnitary)
          (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)) :=
        hA.isHermitian.spectral_theorem
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ := rfl
    _ = U * (D * D) * Uᴴ := by rw [hDD]
    _ = (U * Dᴴ) * (D * Uᴴ) := by rw [hD_herm]; simp [Matrix.mul_assoc]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Weyl's unitarian trick: every finite-dimensional complex matrix representation of a finite group
is similar to a unitary representation (hence shares the exact same character). -/
theorem weyl_unitarian_trick {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    ∃ σ : G →* Matrix (Fin d) (Fin d) ℂ,
      (∀ g : G, (σ g)ᴴ * (σ g) = 1) ∧ (∀ g : G, repChar σ g = repChar ρ g) := by
  let M : Matrix (Fin d) (Fin d) ℂ := ∑ g : G, (ρ g)ᴴ * (ρ g)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro g _
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hM_quad : ∀ x : Fin d → ℂ, (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ M.mulVec x).re := by
    intro x
    have hsum : star x ⬝ᵥ M.mulVec x = ∑ g : G, star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ x) := by
      simp only [M, Matrix.sum_mulVec, dotProduct_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
      simp [Matrix.star_mulVec]
    rw [hsum, Complex.re_sum]
    have hnonneg : ∀ g : G, 0 ≤ (star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ x)).re := by
      intro g
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      refine Finset.sum_nonneg fun i _ => ?_
      nlinarith [sq_nonneg ((ρ g *ᵥ x) i).re, sq_nonneg ((ρ g *ᵥ x) i).im]
    have h1 : (star x ⬝ᵥ x).re = (star (ρ 1 *ᵥ x) ⬝ᵥ (ρ 1 *ᵥ x)).re := by
      simp [map_one]
    rw [h1]
    exact Finset.single_le_sum (fun g _ => hnonneg g) (Finset.mem_univ 1)
  have hM_eig_ge_one : ∀ i : Fin d, 1 ≤ hM_herm.eigenvalues i := by
    intro i
    let v : Fin d → ℂ := ⇑(hM_herm.eigenvectorBasis i)
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h := hM_herm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h
      have hsq : ∑ j : Fin d, ‖v j‖ ^ 2 = 1 := by
        have h2 := congrArg (fun r => r ^ 2) h
        simp only [one_pow] at h2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h2
        exact h2
      have hdot : (star v ⬝ᵥ v) = ((∑ j : Fin d, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hdot, hsq, Complex.ofReal_one]
    have hv_eig : M.mulVec v = (hM_herm.eigenvalues i : ℂ) • v :=
      hM_herm.mulVec_eigenvectorBasis i
    have hq := hM_quad v
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, Complex.one_re,
      Complex.ofReal_re] at hq
    exact hq
  let U : Matrix (Fin d) (Fin d) ℂ := hM_herm.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hM_herm.eigenvalues i) : ℝ) : ℂ))
  let Dinv : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => (((Real.sqrt (hM_herm.eigenvalues i))⁻¹ : ℝ) : ℂ))
  let S : Matrix (Fin d) (Fin d) ℂ := U * D * Uᴴ
  let Sinv : Matrix (Fin d) (Fin d) ℂ := U * Dinv * Uᴴ
  have hD_herm : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hDinv_herm : Dinvᴴ = Dinv := by
    ext i j
    simp only [Dinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · have hpos : 0 < Real.sqrt (hM_herm.eigenvalues i) :=
        Real.sqrt_pos.mpr (by linarith [hM_eig_ge_one i])
      norm_cast
      exact mul_inv_cancel₀ hpos.ne'
    · rfl
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · have hpos : 0 < Real.sqrt (hM_herm.eigenvalues i) :=
        Real.sqrt_pos.mpr (by linarith [hM_eig_ge_one i])
      norm_cast
      exact inv_mul_cancel₀ hpos.ne'
    · rfl
  have hSSinv : S * Sinv = 1 := by
    calc S * Sinv = U * D * (Uᴴ * U) * Dinv * Uᴴ := by simp [S, Sinv, Matrix.mul_assoc]
    _ = U * (D * Dinv) * Uᴴ := by rw [hU_mul]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [hDDinv, Matrix.mul_one, hU_mul']
  have hSinvS : Sinv * S = 1 := by
    calc Sinv * S = U * Dinv * (Uᴴ * U) * D * Uᴴ := by simp [S, Sinv, Matrix.mul_assoc]
    _ = U * (Dinv * D) * Uᴴ := by rw [hU_mul]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [hDinvD, Matrix.mul_one, hU_mul']
  have hS_herm : Sᴴ = S := by
    simp [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm, Matrix.mul_assoc]
  have hSinv_herm : Sinvᴴ = Sinv := by
    simp [Sinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDinv_herm, Matrix.mul_assoc]
  have hSS : S * S = M := by
    have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      split_ifs with h
      · norm_cast
        exact Real.mul_self_sqrt (by linarith [hM_eig_ge_one i])
      · rfl
    calc S * S = U * D * (Uᴴ * U) * D * Uᴴ := by simp [S, Matrix.mul_assoc]
    _ = U * (D * D) * Uᴴ := by rw [hU_mul]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues) * Uᴴ := by rw [hDD]
    _ = M := hM_herm.spectral_theorem.symm
  have hM_inv : ∀ h : G, (ρ h)ᴴ * M * (ρ h) = M := by
    intro h
    simp only [M, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => ?_)
    simp [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  let σ : G →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun g => S * ρ g * Sinv
      map_one' := by simp [map_one, hSSinv]
      map_mul' := fun g h => by
        calc S * ρ (g * h) * Sinv
            = S * ρ g * (Sinv * S) * ρ h * Sinv := by rw [hSinvS]; simp [map_mul, Matrix.mul_assoc]
          _ = (S * ρ g * Sinv) * (S * ρ h * Sinv) := by simp [Matrix.mul_assoc] }
  refine ⟨σ, ?_, ?_⟩
  · intro g
    calc (σ g)ᴴ * (σ g)
        = (Sinvᴴ * (ρ g)ᴴ * Sᴴ) * (S * ρ g * Sinv) := by
          simp [σ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Sinv * ((ρ g)ᴴ * (S * S) * ρ g) * Sinv := by
          rw [hS_herm, hSinv_herm]; simp [Matrix.mul_assoc]
      _ = Sinv * M * Sinv := by rw [hSS, hM_inv]
      _ = (Sinv * S) * (S * Sinv) := by rw [← hSS]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hSinvS, hSSinv, Matrix.mul_one]
  · intro g
    change (S * ρ g * Sinv).trace = (ρ g).trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSinvS, Matrix.one_mul]

/-- Character of an inverse equals complex conjugate of the character. -/
lemma repChar_inv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    repChar ρ g⁻¹ = starRingEnd ℂ (repChar ρ g) := by
  obtain ⟨σ, hU, hχ⟩ := weyl_unitarian_trick ρ
  rw [← hχ g⁻¹, ← hχ g]
  have hinv : σ g⁻¹ = (σ g)ᴴ := by
    have h1 : σ g * σ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc σ g⁻¹ = 1 * σ g⁻¹ := (Matrix.one_mul _).symm
    _ = ((σ g)ᴴ * σ g) * σ g⁻¹ := by rw [hU g]
    _ = (σ g)ᴴ * (σ g * σ g⁻¹) := by rw [Matrix.mul_assoc]
    _ = (σ g)ᴴ := by rw [h1, Matrix.mul_one]
  simp only [repChar, hinv, Matrix.trace_conjTranspose, RCLike.star_def]

/-! ### Diagonal Scaling, Zero-Diagonal Reduction, and Conjugacy Invariance -/

/-- If `A` is PSD and `A k k = 0`, then row `k` and column `k` of `A` are identically zero. -/
lemma posSemidef_row_zero_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {k : n} (hk : A k k = 0) (j : n) :
    A k j = 0 ∧ A j k = 0 := by
  obtain ⟨V, hV⟩ := posSemidef_exists_gram hA
  have hcol : ∀ r : n, V r k = 0 := by
    have hkk : A k k = ∑ r : n, starRingEnd ℂ (V r k) * V r k := by
      rw [hV, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
    rw [hk] at hkk
    have hre := congrArg Complex.re hkk
    simp only [Complex.zero_re, Complex.re_sum] at hre
    have hterm : ∀ r : n, (starRingEnd ℂ (V r k) * V r k).re = Complex.normSq (V r k) := by
      intro r
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hterm] at hre
    intro r
    have hle : Complex.normSq (V r k) ≤ 0 := by
      have := Finset.single_le_sum (f := fun r => Complex.normSq (V r k))
        (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ r)
      linarith
    exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  constructor
  · rw [hV, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ => by simp [Matrix.conjTranspose_apply, hcol r]
  · rw [hV, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ => by simp [hcol r]

/-- If `A` is PSD and `A k k = 0`, then `permanent A = 0` and `immanant H χ A = 0`. -/
lemma permanent_eq_zero_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {k : n} (hk : A k k = 0) :
    permanent A = 0 := by
  unfold permanent
  apply Finset.sum_eq_zero
  intro σ _
  exact Finset.prod_eq_zero (Finset.mem_univ k) (posSemidef_row_zero_of_diag_zero hA hk (σ k)).1

lemma immanant_eq_zero_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Equiv.Perm n)) (χ : H → ℂ)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {k : n} (hk : A k k = 0) :
    immanant H χ A = 0 := by
  classical
  unfold immanant
  apply Finset.sum_eq_zero
  intro σ _
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (posSemidef_row_zero_of_diag_zero hA hk (σ.1 k)).1,
    mul_zero]

/-- Diagonal congruence scaling of `permanent` and `immanant`. -/
lemma permanent_diag_conj {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (A : Matrix n n ℂ) :
    permanent (Matrix.diagonal (star d) * A * Matrix.diagonal d) =
      (∏ i : n, star (d i) * d i) * permanent A := by
  unfold permanent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hentry : ∀ i : n, (Matrix.diagonal (star d) * A * Matrix.diagonal d) i (σ i) =
      star (d i) * d (σ i) * A i (σ i) := by
    intro i
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  simp_rw [hentry, Finset.prod_mul_distrib]
  have hperm : ∏ i : n, d (σ i) = ∏ i : n, d i :=
    Fintype.prod_equiv σ (fun i => d (σ i)) d (fun _ => rfl)
  rw [hperm]

lemma immanant_diag_conj {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Equiv.Perm n)) (χ : H → ℂ)
    (d : n → ℂ) (A : Matrix n n ℂ) :
    immanant H χ (Matrix.diagonal (star d) * A * Matrix.diagonal d) =
      (∏ i : n, star (d i) * d i) * immanant H χ A := by
  classical
  unfold immanant
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hentry : ∀ i : n, (Matrix.diagonal (star d) * A * Matrix.diagonal d) i (σ.1 i) =
      star (d i) * d (σ.1 i) * A i (σ.1 i) := by
    intro i
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  simp_rw [hentry, Finset.prod_mul_distrib]
  have hperm : ∏ i : n, d (σ.1 i) = ∏ i : n, d i :=
    Fintype.prod_equiv σ.1 (fun i => d (σ.1 i)) d (fun _ => rfl)
  rw [hperm]
  ring

/-- A PSD matrix `A` with strictly positive diagonal reduces to a correlation matrix `B`
(`B.PosSemidef` and `∀ i, B i i = 1`) via real positive diagonal scaling. -/
lemma reduce_to_correlation {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Equiv.Perm n)) (χ : H → ℂ)
    {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (hcorr : ∀ B : Matrix n n ℂ, B.PosSemidef → (∀ i, B i i = 1) →
      (immanant H χ B).re ≤ (permanent B).re) :
    (immanant H χ A).re ≤ (permanent A).re := by
  by_cases hzero : ∃ k : n, A k k = 0
  · obtain ⟨k, hk⟩ := hzero
    rw [immanant_eq_zero_of_diag_zero H χ hA hk, permanent_eq_zero_of_diag_zero hA hk]
  · push Not at hzero
    have hdiag_pos : ∀ i : n, 0 < (A i i).re := by
      intro i
      have hge := hA.diag_nonneg (i := i)
      rw [Complex.le_def] at hge
      rcases lt_or_eq_of_le hge.1 with hlt | heq
      · exact hlt
      · exfalso
        apply hzero i
        exact Complex.ext heq.symm hge.2.symm
    have hdiag_im : ∀ i : n, (A i i).im = 0 := by
      intro i
      have hge := hA.diag_nonneg (i := i)
      rw [Complex.le_def] at hge
      exact hge.2.symm
    let d : n → ℂ := fun i => ((Real.sqrt (A i i).re : ℝ) : ℂ)
    let dinv : n → ℂ := fun i => (((Real.sqrt (A i i).re)⁻¹ : ℝ) : ℂ)
    let B : Matrix n n ℂ := Matrix.diagonal (star dinv) * A * Matrix.diagonal dinv
    have hB_psd : B.PosSemidef := by
      have h1 : (Matrix.diagonal dinv)ᴴ = Matrix.diagonal (star dinv) := by
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Pi.star_apply, RCLike.star_def]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [show B = (Matrix.diagonal dinv)ᴴ * A * Matrix.diagonal dinv by rw [h1]]
      exact hA.conjTranspose_mul_mul_same (Matrix.diagonal dinv)
    have hB_diag : ∀ i : n, B i i = 1 := by
      intro i
      simp only [B, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, RCLike.star_def,
        dinv, Complex.conj_ofReal]
      have hAeq : A i i = ((A i i).re : ℂ) := Complex.ext rfl (hdiag_im i)
      rw [hAeq]
      have hpos := Real.sqrt_pos.mpr (hdiag_pos i)
      norm_cast
      have hsq : Real.sqrt (A i i).re * Real.sqrt (A i i).re = (A i i).re :=
        Real.mul_self_sqrt (le_of_lt (hdiag_pos i))
      field_simp [hpos.ne']
      linarith [hsq]
    have hA_eq : A = Matrix.diagonal (star d) * B * Matrix.diagonal d := by
      ext i j
      simp only [B, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, RCLike.star_def,
        d, dinv, Complex.conj_ofReal, Complex.ofReal_inv, map_inv₀]
      have hi : (Real.sqrt (A i i).re : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hdiag_pos i)).ne'
      have hj : (Real.sqrt (A j j).re : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hdiag_pos j)).ne'
      field_simp [hi, hj]
    have hprod_eq : (∏ i : n, star (d i) * d i) = ((∏ i : n, (A i i).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro i _
      simp only [d, RCLike.star_def, Complex.conj_ofReal]
      norm_cast
      exact Real.mul_self_sqrt (le_of_lt (hdiag_pos i))
    have hprod_nonneg : 0 ≤ ∏ i : n, (A i i).re :=
      Finset.prod_nonneg fun i _ => le_of_lt (hdiag_pos i)
    rw [hA_eq, immanant_diag_conj, permanent_diag_conj, hprod_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hcorr B hB_psd hB_diag) hprod_nonneg

/-- Permutation conjugation invariance of `permanent` and `immanant`. -/
lemma permanent_submatrix_perm {n : Type*} [Fintype n] [DecidableEq n]
    (g : Equiv.Perm n) (A : Matrix n n ℂ) :
    permanent (A.submatrix g g) = permanent A := by
  unfold permanent
  refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ (fun σ => ?_)
  simp only [Matrix.submatrix_apply]
  refine Fintype.prod_equiv g (fun i => A (g i) (g (σ i))) (fun j => A j (g (σ (g⁻¹ j)))) (fun i => ?_)
  simp

lemma immanant_conj_subgroup {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Equiv.Perm n)) (g : Equiv.Perm n)
    (χ : (H.map (MulAut.conj g).toMonoidHom) → ℂ) (A : Matrix n n ℂ) :
    immanant (H.map (MulAut.conj g).toMonoidHom) χ A =
      immanant H
        (fun σ => χ ⟨g * σ.1 * g⁻¹, ⟨σ.1, σ.2, rfl⟩⟩)
        (A.submatrix g g) := by
  classical
  unfold immanant
  let e : H ≃ H.map (MulAut.conj g).toMonoidHom :=
    { toFun := fun σ => ⟨g * σ.1 * g⁻¹, ⟨σ.1, σ.2, rfl⟩⟩
      invFun := fun τ => ⟨g⁻¹ * τ.1 * g, by
        rcases τ.2 with ⟨s, hs, hEq⟩
        have : g⁻¹ * τ.1 * g = s := by
          rw [← hEq]; simp [MulAut.conj_apply, mul_assoc]
        rwa [this]⟩
      left_inv := fun σ => by ext; simp [mul_assoc]
      right_inv := fun τ => by ext; simp [mul_assoc] }
  symm
  refine Fintype.sum_equiv e _ _ (fun σ => ?_)
  congr 1
  simp only [e, Equiv.coe_fn_mk, Matrix.submatrix_apply]
  refine Fintype.prod_equiv g (fun i => A (g i) (g (σ.1 i)))
    (fun j => A j ((g * σ.1 * g⁻¹) j)) (fun i => ?_)
  simp [Equiv.Perm.mul_apply]

/-- Pulling back an irreducible representation along a group equivalence preserves irreducibility. -/
lemma isIrredMatrixRep_comp_equiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    {d : ℕ} (e : G₁ ≃* G₂) {ρ : G₂ →* Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsIrredMatrixRep ρ) :
    IsIrredMatrixRep (ρ.comp e.toMonoidHom) := by
  unfold IsIrredMatrixRep at hρ ⊢
  rw [Fintype.card_congr e.toEquiv]
  rw [← hρ]
  exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)

/-- Index-2 Clifford averaging lemma: if `H ≤ K` and two characters `χ₁, χ₂` of `K` sum to `2 χ`
on `H` and cancel on `K \ H`, then `2 d_χ^H(A) = d_{χ₁}^K(A) + d_{χ₂}^K(A)`. -/
lemma immanant_index_two_avg {n : Type*} [Fintype n] [DecidableEq n]
    {H K : Subgroup (Equiv.Perm n)} (hHK : H ≤ K)
    (χ : H → ℂ) (χ₁ χ₂ : K → ℂ)
    (h_in : ∀ σ : H, χ₁ ⟨σ.1, hHK σ.2⟩ + χ₂ ⟨σ.1, hHK σ.2⟩ = 2 * χ σ)
    (h_out : ∀ τ : K, τ.1 ∉ H → χ₁ τ + χ₂ τ = 0)
    (A : Matrix n n ℂ) :
    2 * immanant H χ A = immanant K χ₁ A + immanant K χ₂ A := by
  classical
  unfold immanant
  rw [← Finset.sum_add_distrib]
  have hcomb : ∑ τ : K, (χ₁ τ * ∏ i, A i (τ.1 i) + χ₂ τ * ∏ i, A i (τ.1 i)) =
      ∑ τ : K, (χ₁ τ + χ₂ τ) * ∏ i, A i (τ.1 i) := by
    apply Finset.sum_congr rfl; intro τ _; ring
  rw [hcomb, Finset.mul_sum]
  symm
  let f : K → ℂ := fun τ => (χ₁ τ + χ₂ τ) * ∏ i, A i (τ.1 i)
  change ∑ τ : K, f τ = ∑ σ : H, 2 * (χ σ * ∏ i, A i (σ.1 i))
  let inc : H → K := fun σ => ⟨σ.1, hHK σ.2⟩
  have hinc_inj : Function.Injective inc := fun a b hab =>
    Subtype.ext (congrArg (fun x : K => x.1) hab)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image inc))]
  · rw [Finset.sum_image (fun a _ b _ hab => hinc_inj hab)]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [f, inc, h_in σ]
    ring
  · intro τ _ hnot
    have hnotH : τ.1 ∉ H := by
      intro hmem
      apply hnot
      exact Finset.mem_image.mpr ⟨⟨τ.1, hmem⟩, Finset.mem_univ _, rfl⟩
    simp [f, h_out τ hnotH]

/-! ### Idempotent-Trace Character Completeness Theorem -/

/-- The trace of an idempotent linear endomorphism on a finite-dimensional `ℂ`-vector space
is a natural number (equal to the dimension of its range). -/
lemma trace_idempotent_eq_nat {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = P) :
    ∃ m : ℕ, LinearMap.trace ℂ V P = (m : ℂ) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨y, rfl⟩, hx⟩
        have hPy : P (P y) = P y := LinearMap.congr_fun hP y
        rw [← hPy, hx]
      · rintro rfl; exact ⟨⟨0, map_zero P⟩, map_zero P⟩
    · rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_top, iff_true, Submodule.mem_sup, LinearMap.mem_range,
        LinearMap.mem_ker]
      refine ⟨P x, ⟨x, rfl⟩, x - P x, ?_, by abel⟩
      have hPx : P (P x) = P x := LinearMap.congr_fun hP x
      rw [map_sub, hPx, sub_self]
  let e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  have htr : LinearMap.trace ℂ V P =
      LinearMap.trace ℂ (LinearMap.range P × LinearMap.ker P) (e.symm.conj P) :=
    (LinearMap.trace_conj' P e.symm).symm
  let Q : (LinearMap.range P × LinearMap.ker P) →ₗ[ℂ] (LinearMap.range P × LinearMap.ker P) :=
    LinearMap.prodMap LinearMap.id 0
  have hQ : e.symm.conj P = Q := by
    apply LinearMap.ext
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    apply e.injective
    rcases hx with ⟨z, rfl⟩
    have hPz : P (P z) = P z := LinearMap.congr_fun hP z
    have hy0 : P y = 0 := LinearMap.mem_ker.mp hy
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, Q, LinearMap.prodMap_apply,
      LinearMap.id_apply, LinearMap.zero_apply]
    change P (P z + y) = P z + 0
    rw [map_add, hPz, hy0]
  rw [htr, hQ]
  refine ⟨Module.finrank ℂ (LinearMap.range P), ?_⟩
  let b1 := Module.finBasis ℂ (LinearMap.range P)
  let b2 := Module.finBasis ℂ (LinearMap.ker P)
  let b := b1.prod b2
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type, LinearMap.toMatrix_apply,
    Q, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.zero_apply]
  have h1 : ∀ i, (b.repr ((b (Sum.inl i)).1, (0 : LinearMap.ker P))) (Sum.inl i) = 1 := by
    intro i
    have hEq : ((b (Sum.inl i)).1, (0 : LinearMap.ker P)) = b (Sum.inl i) := by
      simp [b, Module.Basis.prod_apply]
    rw [hEq, b.repr_self]
    simp
  have h2 : ∀ j, (b.repr ((b (Sum.inr j)).1, (0 : LinearMap.ker P))) (Sum.inr j) = 0 := by
    intro j
    have hEq : ((b (Sum.inr j)).1, (0 : LinearMap.ker P)) = 0 := by
      simp [b, Module.Basis.prod_apply]
    rw [hEq, map_zero]
    rfl
  simp_rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_zero, add_zero]

/-- Inner product of two functions `f, g : G → ℂ` on a finite group `G`. -/
noncomputable def charInner {G : Type*} [Fintype G] (f g : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * starRingEnd ℂ (g x)

/-- For any two complex matrix representations `ρ, σ` of a finite group `G`,
the character inner product `⟨χ_ρ, χ_σ⟩_G` is a natural number! -/
lemma charInner_rep_eq_nat {G : Type*} [Group G] [Fintype G] {d k : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (σ : G →* Matrix (Fin k) (Fin k) ℂ) :
    ∃ m : ℕ, charInner (repChar ρ) (repChar σ) = (m : ℂ) := by
  let V := Matrix (Fin d) (Fin k) ℂ
  let c : ℂ := (Fintype.card G : ℂ)⁻¹
  have hsmul_conj : ∀ (g : G) (a : ℂ) (X : V), ρ g * (a • X) * σ g⁻¹ = a • (ρ g * X * σ g⁻¹) := by
    intro g a X
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    change ρ g i y * (a * X y x) * σ g⁻¹ x j = a * (ρ g i y * X y x * σ g⁻¹ x j)
    ring
  have hadd_conj : ∀ (g : G) (X Y : V), ρ g * (X + Y) * σ g⁻¹ = ρ g * X * σ g⁻¹ + ρ g * Y * σ g⁻¹ := by
    intro g X Y
    rw [Matrix.mul_add, Matrix.add_mul]
  let P : V →ₗ[ℂ] V :=
    { toFun := fun X => c • ∑ g : G, ρ g * X * σ g⁻¹
      map_add' := fun X Y => by
        simp_rw [hadd_conj]
        rw [Finset.sum_add_distrib, smul_add]
      map_smul' := fun a X => by
        simp only [RingHom.id_apply, hsmul_conj, ← Finset.smul_sum, smul_comm c a] }
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hP_idem : P ∘ₗ P = P := by
    apply LinearMap.ext
    intro X
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, P]
    have hinner : ∑ g : G, ρ g * (c • ∑ h : G, ρ h * X * σ h⁻¹) * σ g⁻¹ =
        c • ∑ g : G, ∑ h : G, ρ (g * h) * X * σ (g * h)⁻¹ := by
      simp_rw [hsmul_conj]
      rw [← Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      rw [map_mul, _root_.mul_inv_rev, map_mul]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (ρ g) (ρ h) X]
    have hreindex : ∑ g : G, ∑ h : G, ρ (g * h) * X * σ (g * h)⁻¹ =
        (Fintype.card G : ℂ) • ∑ u : G, ρ u * X * σ u⁻¹ := by
      have h1 : ∀ g : G, ∑ h : G, ρ (g * h) * X * σ (g * h)⁻¹ = ∑ u : G, ρ u * X * σ u⁻¹ := by
        intro g
        exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
      simp_rw [h1, Finset.sum_const, Finset.card_univ]
      ext a b
      simp [Matrix.smul_apply, nsmul_eq_mul]
    rw [hinner, hreindex, smul_smul, smul_smul]
    have hc : c * c * (Fintype.card G : ℂ) = c := by
      simp only [c]; field_simp [hcard_ne]
    rw [hc]
  obtain ⟨m, hm⟩ := trace_idempotent_eq_nat P hP_idem
  refine ⟨m, ?_⟩
  rw [← hm]
  let eMat : (Fin d × Fin k → ℂ) ≃ₗ[ℂ] V :=
    { toFun := fun f i j => f (i, j)
      invFun := fun M p => M p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b : Module.Basis (Fin d × Fin k) ℂ V := (Pi.basisFun ℂ (Fin d × Fin k)).map eMat
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, charInner]
  have hbasis : ∀ p : Fin d × Fin k,
      (b.repr (P (b p))) p = c * ∑ g : G, (ρ g) p.1 p.1 * (σ g⁻¹) p.2 p.2 := by
    intro ⟨i, j⟩
    have hrepr : ∀ M : V, (b.repr M) (i, j) = M i j := fun _ => rfl
    have hbval : ∀ a b', (b (i, j)) a b' = if a = i ∧ b' = j then 1 else 0 := by
      intro a b'
      change eMat (Pi.basisFun ℂ (Fin d × Fin k) (i, j)) a b' = if a = i ∧ b' = j then 1 else 0
      rw [Pi.basisFun_apply]
      change Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ) (a, b') = if a = i ∧ b' = j then 1 else 0
      simp [Pi.single_apply, Prod.mk.injEq, eq_comm]
    rw [hrepr]
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [hbval]
      · intro a _ hai; simp [hbval, hai]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro b' _ hbj
      rw [Matrix.mul_apply]
      have h0 : ∑ a : Fin d, (ρ g) i a * (b (i, j)) a b' = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [hbval, hbj]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hbasis]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  symm
  have hswap : ∀ i : Fin d, ∑ j : Fin k, ∑ g : G, (ρ g) i i * (σ g⁻¹) j j =
      ∑ g : G, (ρ g) i i * ∑ j : Fin k, (σ g⁻¹) j j := by
    intro i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
  calc
    ∑ i : Fin d, ∑ j : Fin k, ∑ g : G, (ρ g) i i * (σ g⁻¹) j j
        = ∑ i : Fin d, ∑ g : G, (ρ g) i i * ∑ j : Fin k, (σ g⁻¹) j j :=
          Finset.sum_congr rfl fun i _ => hswap i
    _ = ∑ g : G, ∑ i : Fin d, (ρ g) i i * ∑ j : Fin k, (σ g⁻¹) j j := Finset.sum_comm
    _ = ∑ g : G, (∑ i : Fin d, (ρ g) i i) * (∑ j : Fin k, (σ g⁻¹) j j) :=
          Finset.sum_congr rfl fun g _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ g : G, repChar ρ g * starRingEnd ℂ (repChar σ g) := by
          apply Finset.sum_congr rfl
          intro g _
          change repChar ρ g * repChar σ g⁻¹ = repChar ρ g * starRingEnd ℂ (repChar σ g)
          rw [repChar_inv]

/-- Master Character Completeness Lemma:
If `reps` is a finite family of representations of `G` whose characters satisfy the
Parseval / class-function completeness identity
`∑_i |⟨f, χ_{reps i}⟩_G|² = (|G|)⁻¹ ∑_g |f(g)|²` for every class function `f : G → ℂ`,
then EVERY irreducible matrix representation `ρ` of `G` has `repChar ρ = repChar (reps i₀)`
for some `i₀ : Fin r`! -/
theorem irredChar_mem_of_parseval {G : Type*} [Group G] [Fintype G] {r : ℕ}
    (degs : Fin r → ℕ)
    (reps : ∀ i : Fin r, G →* Matrix (Fin (degs i)) (Fin (degs i)) ℂ)
    (h_parseval : ∀ f : G → ℂ, (∀ g h : G, f (g * h * g⁻¹) = f h) →
      ∑ i : Fin r, Complex.normSq (charInner f (repChar (reps i))) =
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, Complex.normSq (f g))
    {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ) :
    ∃ i : Fin r, repChar ρ = repChar (reps i) := by
  have hnat : ∀ i : Fin r, ∃ m : ℕ, charInner (repChar ρ) (repChar (reps i)) = (m : ℂ) :=
    fun i => charInner_rep_eq_nat ρ (reps i)
  choose m hm using hnat
  have hP := h_parseval (repChar ρ) (repChar_conj ρ)
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hsum_one : ∑ i : Fin r, (m i : ℝ) ^ 2 = 1 := by
    have hrhs : (Fintype.card G : ℝ)⁻¹ * ∑ g : G, Complex.normSq (repChar ρ g) = 1 := by
      rw [hρ, inv_mul_cancel₀ hcard_pos.ne']
    rw [hrhs] at hP
    rw [← hP]
    apply Finset.sum_congr rfl
    intro i _
    rw [hm i, Complex.normSq_natCast]
    ring
  have hsum_nat : ∑ i : Fin r, m i ^ 2 = 1 := by
    exact_mod_cast hsum_one
  have hex : ∃ i₀ : Fin r, m i₀ = 1 ∧ ∀ i : Fin r, i ≠ i₀ → m i = 0 := by
    by_contra hall
    push Not at hall
    have hgt : ∃ i₀ : Fin r, 1 ≤ m i₀ := by
      by_contra h0
      push Not at h0
      have : ∑ i : Fin r, m i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [Nat.lt_one_iff.mp (h0 i)]; simp
      omega
    obtain ⟨i₀, hi₀⟩ := hgt
    have hle1 : m i₀ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => m i ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    have heq1 : m i₀ = 1 := by nlinarith
    obtain ⟨j, hne, hj⟩ := hall i₀ heq1
    have h1j : m i₀ ^ 2 + m j ^ 2 ≤ ∑ i : Fin r, m i ^ 2 := by
      have hpair : ({i₀, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun i => m i ^ 2) hpair
      rw [Finset.sum_pair hne.symm] at this
      exact this
    have hj1 : 1 ≤ m j := Nat.pos_of_ne_zero hj
    nlinarith
  obtain ⟨i₀, hi₀, hother⟩ := hex
  have hnorm_eq : ∀ f : G → ℂ, (charInner f f).re = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, Complex.normSq (f g) := by
    intro f
    simp only [charInner]
    have hsum : ∑ x : G, f x * starRingEnd ℂ (f x) = ((∑ x : G, Complex.normSq (f x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact Complex.mul_conj (f x)
    rw [hsum]
    simp [Complex.mul_re]
  have hnat_j : ∀ i : Fin r, ∃ n : ℕ, charInner (repChar (reps i₀)) (repChar (reps i)) = (n : ℂ) :=
    fun i => charInner_rep_eq_nat (reps i₀) (reps i)
  choose nj hnj using hnat_j
  have hP0 := h_parseval (repChar (reps i₀)) (repChar_conj (reps i₀))
  rw [← hnorm_eq, hnj i₀, Complex.natCast_re] at hP0
  have hsum_nj : ∑ i : Fin r, nj i ^ 2 = nj i₀ := by
    have : ∑ i : Fin r, (nj i : ℝ) ^ 2 = (nj i₀ : ℝ) := by
      rw [← hP0]; apply Finset.sum_congr rfl; intro i _; rw [hnj i, Complex.normSq_natCast]; ring
    exact_mod_cast this
  have hnji₀_pos : 0 < nj i₀ := by
    by_contra h0
    have hzero : nj i₀ = 0 := Nat.eq_zero_of_not_pos h0
    have hre0 : (Fintype.card G : ℝ)⁻¹ * ∑ g : G, Complex.normSq (repChar (reps i₀) g) = 0 := by
      rw [← hnorm_eq, hnj i₀, hzero]; simp
    have hsq0 : ∑ g : G, Complex.normSq (repChar (reps i₀) g) = 0 := by
      have := mul_eq_zero.mp hre0
      exact this.resolve_left (inv_ne_zero hcard_pos.ne')
    have h1zero : repChar (reps i₀) 1 = 0 := by
      have hle : Complex.normSq (repChar (reps i₀) 1) ≤ 0 := by
        have := Finset.single_le_sum (f := fun g => Complex.normSq (repChar (reps i₀) g))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ 1)
        linarith
      exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
    have hdeg0 : degs i₀ = 0 := by
      rw [repChar_one] at h1zero
      exact_mod_cast h1zero
    have hmi0 : charInner (repChar ρ) (repChar (reps i₀)) = 0 := by
      simp only [charInner]
      have : ∀ g : G, repChar (reps i₀) g = 0 := fun g => by
        simp [repChar, Matrix.trace, hdeg0]
      simp [this]
    rw [hm i₀, hi₀] at hmi0
    norm_num at hmi0
  have hnji₀_eq1 : nj i₀ = 1 := by
    have hle : nj i₀ ^ 2 ≤ nj i₀ := by
      have := Finset.single_le_sum (f := fun i => nj i ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    nlinarith
  have hnj_other : ∀ i : Fin r, i ≠ i₀ → nj i = 0 := by
    intro i hne
    by_contra hne0
    have hi1 : 1 ≤ nj i := Nat.pos_of_ne_zero hne0
    have hpair : nj i₀ ^ 2 + nj i ^ 2 ≤ ∑ j : Fin r, nj j ^ 2 := by
      have := Finset.sum_le_sum_of_subset (f := fun j => nj j ^ 2)
        (Finset.subset_univ ({i₀, i} : Finset (Fin r)))
      rw [Finset.sum_pair hne.symm] at this
      exact this
    nlinarith
  refine ⟨i₀, ?_⟩
  let diff : G → ℂ := fun g => repChar ρ g - repChar (reps i₀) g
  have hdiff_class : ∀ g h : G, diff (g * h * g⁻¹) = diff h := fun g h => by
    simp [diff, repChar_conj]
  have hdiff_inner : ∀ i : Fin r, charInner diff (repChar (reps i)) = 0 := by
    intro i
    have hlin : charInner diff (repChar (reps i)) =
        charInner (repChar ρ) (repChar (reps i)) - charInner (repChar (reps i₀)) (repChar (reps i)) := by
      simp only [charInner, diff, sub_mul, Finset.sum_sub_distrib, mul_sub]
    rw [hlin, hm i, hnj i]
    by_cases hi : i = i₀
    · subst hi; rw [hi₀, hnji₀_eq1, sub_self]
    · rw [hother i hi, hnj_other i hi, sub_self]
  have hPdiff := h_parseval diff hdiff_class
  simp_rw [hdiff_inner, Complex.normSq_zero, Finset.sum_const_zero] at hPdiff
  have hsum_diff : ∑ g : G, Complex.normSq (diff g) = 0 := by
    have := mul_eq_zero.mp hPdiff.symm
    exact this.resolve_left (inv_ne_zero hcard_pos.ne')
  funext g
  have hle : Complex.normSq (diff g) ≤ 0 := by
    have := Finset.single_le_sum (f := fun x => Complex.normSq (diff x))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ g)
    linarith
  have hdg : diff g = 0 := Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  exact sub_eq_zero.mp hdg

end LiebSubgroup
