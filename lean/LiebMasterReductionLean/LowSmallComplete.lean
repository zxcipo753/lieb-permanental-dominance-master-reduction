module

public import LiebMasterReductionLean.LowCoverAll
public import LiebMasterReductionLean.LowAffinity
public import LiebMasterReductionLean.SubpackInduction

/-!
# Proof of `Lieb.Subpack.Small` (Section 4.4 & Appendix B.2)

Combines all seven analytic bounds `(aA.4)`–`(aA.10)` with the kernel-verified
finite certificate `LowCoverAll.edge_win_all` and `LowTimeCert.return_bound_certified`
by strong induction on the number of packets `b`, closing `Lieb.Subpack.Small`
unconditionally.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical Matrix.Norms.L2Operator

namespace Lieb
namespace Low

open Cert

private lemma scaled_diag_perm {n : ℕ} {A : Pack 4 n} {L : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ r, 0 < packetP A r) (hdiag : ∀ r, L r r = packetP A r) :
    L.permanent = (∏ r : Fin n, packetP A r) * (1 + normalizedEdges A L).permanent := by
  let f (r : Fin n) : ℝ := Real.sqrt (packetP A r)
  have hmat : ∀ r s, L r s = f r * (1 + normalizedEdges A L) r s * f s := by
    intro r s
    have hfr : 0 < f r := Real.sqrt_pos.mpr (hp r)
    have hfs : 0 < f s := Real.sqrt_pos.mpr (hp s)
    rw [Matrix.add_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [hdiag r, Matrix.one_apply_eq, normalizedEdges, Matrix.of_apply, ite_true,
        add_zero, mul_one, f]
      exact (Real.mul_self_sqrt (hp r).le).symm
    · simp only [Matrix.one_apply_ne hrs, zero_add, normalizedEdges, Matrix.of_apply,
        ite_eq_right hrs, f]
      rw [Real.sqrt_mul (hp r).le]
      have hfr' : Real.sqrt (packetP A r) ≠ 0 := hfr.ne'
      have hfs' : Real.sqrt (packetP A s) ≠ 0 := hfs.ne'
      field_simp [hfr', hfs']
  rw [scaled_perm f f (A := L) (B := 1 + normalizedEdges A L) hmat, ← sq, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun r _ => Real.sq_sqrt (hp r).le

private lemma one_add_perm_pos {I : Type} [Fintype I] [DecidableEq I] {C : Matrix I I ℝ}
    (hn : ∀ a c, 0 ≤ C a c) : 0 < (1 + C).permanent := by
  have h1 : (1 : ℝ) ≤ (1 + C).permanent := by
    rw [perm_rows]
    have hnn : ∀ σ ∈ (Finset.univ : Finset (Perm I)), 0 ≤ ∏ a : I, (1 + C) a (σ a) := fun σ _ =>
      Finset.prod_nonneg fun a _ => by
        rw [Matrix.add_apply, Matrix.one_apply]
        split_ifs
        · linarith [hn a (σ a)]
        · linarith [hn a (σ a)]
    have hsingle := Finset.single_le_sum hnn (Finset.mem_univ (1 : Perm I))
    have hid : (1 : ℝ) ≤ ∏ a : I, (1 + C) a ((1 : Perm I) a) := by
      have hsub : ∀ s : Finset I, (1 : ℝ) ≤ ∏ a ∈ s, (1 + C) a ((1 : Perm I) a) := fun s =>
        Finset.induction_on s (by simp) fun a s ha ih => by
          rw [Finset.prod_insert ha]
          have ha1 : (1 : ℝ) ≤ (1 + C) a ((1 : Perm I) a) := by simp [Matrix.add_apply, hn a a]
          nlinarith
      exact hsub Finset.univ
    exact hid.trans hsingle
  linarith

private lemma compl_pair_submatrix_perm {b : ℕ} (N : Matrix (Fin b) (Fin b) ℝ) (i j : Fin b) :
    let S : Finset (Fin b) := ({i, j} : Finset (Fin b))ᶜ
    (1 + N.submatrix (Subpack.put S) (Subpack.put S)).permanent =
      (1 + N.submatrix (Subtype.val : {k : Fin b // k ≠ i ∧ k ≠ j} → Fin b) Subtype.val).permanent := by
  intro S
  let eSub : Fin S.card ≃ {k : Fin b // k ≠ i ∧ k ≠ j} :=
    (Subpack.idx S).trans
      { toFun := fun x => ⟨x.val, by
          have hx := Finset.mem_compl.mp x.property
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          exact hx⟩
        invFun := fun x => ⟨x.val, by
          rw [Finset.mem_compl]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsub_eq : (1 + N.submatrix (Subpack.put S) (Subpack.put S)) =
      (1 + N.submatrix (Subtype.val : {k : Fin b // k ≠ i ∧ k ≠ j} → Fin b) Subtype.val).submatrix
        eSub eSub := by
    ext r s
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.one_apply, eSub,
      Equiv.trans_apply, Subpack.put]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : (Subpack.idx S r).val ≠ (Subpack.idx S s).val := fun h =>
        hrs ((Subpack.idx S).injective (Subtype.ext h))
      simp [hrs, Subtype.ext_iff, hne]
  rw [hsub_eq]
  exact permanent_submatrix_equiv _ eSub

private lemma fail_ratio_of_sub {Vij VS Ptot Vij_p PS Ztot Zsub : ℝ}
    (hVij_nn : 0 ≤ Vij) (hVij_p : 0 < Vij_p) (hPS_pos : 0 < PS) (hZsub_pos : 0 < Zsub)
    (hvu : Vij * VS ≤ Ptot) (hIH : PS * Zsub ≤ VS)
    (hP_split : Ptot < Vij_p * PS * Ztot) :
    Vij / Vij_p < Ztot / Zsub := by
  have hmul1 : Vij * (PS * Zsub) ≤ Ptot := (mul_le_mul_of_nonneg_left hIH hVij_nn).trans hvu
  have h1 : PS * (Vij * Zsub) < PS * (Vij_p * Ztot) := by linarith
  have hstrict : Vij * Zsub < Vij_p * Ztot := lt_of_mul_lt_mul_left h1 hPS_pos.le
  rw [div_lt_div_iff₀ hVij_p hZsub_pos]
  rwa [mul_comm Ztot Vij_p]

private theorem two_delete_of_ih {d b : ℕ}
    (ih : ∀ m < b, ∀ (X : Lists d 4 m),
      (∀ r, (Xᴴ * X) r r = 1) →
      ∀ L : Matrix (Fin m) (Fin m) ℝ, L.IsSymm → (∀ i j, 0 ≤ L i j) →
      (∀ i, L i i ≤ packetP (Xᴴ * X) i) → (∀ i j, i ≠ j → L i j ≤ reciprocal X i j) →
      ‖normalizedEdges (Xᴴ * X) L‖ ≤ 7 / 10 → (L.permanent : ℂ) ≤ (Xᴴ * X).permanent)
    {X : Lists d 4 b} (hu : ∀ r, (Xᴴ * X) r r = 1)
    {L : Matrix (Fin b) (Fin b) ℝ} (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (hnorm : ‖normalizedEdges (Xᴴ * X) L‖ ≤ 7 / 10)
    (hlt : (Xᴴ * X).permanent.re <
      (∏ i : Fin b, packetP (Xᴴ * X) i) * (1 + normalizedEdges (Xᴴ * X) L).permanent)
    {P : Fin b → PairCov.Trial d}
    (hP_r : ∀ i, (P i).T = (packetP (Xᴴ * X) i)⁻¹ • Marginal.density (packet X i))
    {i j : Fin b} (hij : i ≠ j) :
    let N := normalizedEdges (Xᴴ * X) L
    let t := N i j
    let p := t ^ 2
    let x := (∑ k : Fin b, N i k ^ 2) - p
    let y := (∑ k : Fin b, N j k ^ 2) - p
    let v := x + y
    let H := (7 / 10 : ℝ) * (7 / 10 - t)
    let Astar := min H (v / (2 * (1 - 7 / 10)))
    4 * p ≤ ((P i).T * (P j).T).trace.re ∧
    ((P i).T * (P j).T).trace.re < p + H ^ 2 + 2 * (Astar + t * (H - Astar)) ∧
    t < 4 / 10 := by
  have hA := posSemidef_conjTranspose_mul_self X
  have hp : ∀ r : Fin b, 0 < packetP (Xᴴ * X) r := fun r => packetP_pos hu r
  set N : Matrix (Fin b) (Fin b) ℝ := normalizedEdges (Xᴴ * X) L
  have hN_sym : N.IsSymm := Four.symm_edges _ hs
  have hN_diag : ∀ r, N r r = 0 := Four.diagonal_zero _ _
  have hN_nn : ∀ r s, 0 ≤ N r s := fun r s => by
    dsimp only [N, normalizedEdges, Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hn r s) (Real.sqrt_nonneg _)
  let S : Finset (Fin b) := ({i, j} : Finset (Fin b))ᶜ
  have hdisj : Disjoint ({i, j} : Finset (Fin b)) S := disjoint_compl_right
  have hunion : ({i, j} : Finset (Fin b)) ∪ S = Finset.univ := Finset.union_compl _
  have hScard : S.card < b := by
    have hsum : ({i, j} : Finset (Fin b)).card + S.card = b := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hpair : ({i, j} : Finset (Fin b)).card = 2 := Finset.card_pair hij
    omega
  let XS := Subpack.slice X S
  have hXS_gram : XSᴴ * XS = Subpack.sub (Xᴴ * X) S := Subpack.gram X S
  have hXS_u : ∀ r, (XSᴴ * XS) r r = 1 := fun r => by
    rw [hXS_gram]; exact Subpack.sub_unit hu S r
  have hP_sub : ∀ r : Fin S.card, packetP (XSᴴ * XS) r = packetP (Xᴴ * X) (Subpack.put S r) :=
    fun r => by rw [hXS_gram]; rfl
  let LS : Matrix (Fin S.card) (Fin S.card) ℝ :=
    replaceDiag (Subpack.price L S) (fun r => packetP (XSᴴ * XS) r)
  have hLS_sym : LS.IsSymm := by
    apply Matrix.IsSymm.ext; intro r s
    simp only [LS, replaceDiag, Subpack.price, Matrix.of_apply, Matrix.submatrix_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs, hs.apply]
  have hLS_nn : ∀ r s, 0 ≤ LS r s := fun r s => by
    simp only [LS, replaceDiag, Subpack.price, Matrix.of_apply, Matrix.submatrix_apply]
    split_ifs
    · rw [hP_sub]; exact (hp _).le
    · exact hn _ _
  have hLS_diag : ∀ r, LS r r ≤ packetP (XSᴴ * XS) r := fun r => by
    simp [LS, replaceDiag]
  have hLS_hw : ∀ r s, r ≠ s → LS r s ≤ reciprocal XS r s := fun r s hrs => by
    simp only [LS, replaceDiag, Subpack.price, Matrix.of_apply, Matrix.submatrix_apply,
      ite_eq_right hrs, XS, Subpack.reciprocal_sub]
    exact hw _ _ (fun e => hrs (Subpack.injective S e))
  have hNS_eq : normalizedEdges (XSᴴ * XS) LS = N.submatrix (Subpack.put S) (Subpack.put S) := by
    ext r s
    simp only [normalizedEdges, N, Matrix.of_apply, Matrix.submatrix_apply, LS, replaceDiag,
      Subpack.price, hP_sub]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : Subpack.put S r ≠ Subpack.put S s := fun e => hrs (Subpack.injective S e)
      simp [hrs, hne]
  have hNS_norm : ‖normalizedEdges (XSᴴ * XS) LS‖ ≤ 7 / 10 := by
    rw [hNS_eq]
    exact (submatrix_norm_le hN_sym hN_nn (Subpack.injective S)).trans hnorm
  have hIH_c : (LS.permanent : ℂ) ≤ (XSᴴ * XS).permanent :=
    ih S.card hScard XS hXS_u LS hLS_sym hLS_nn hLS_diag hLS_hw hNS_norm
  have hIH_r : LS.permanent ≤ packetValue (Xᴴ * X) S := by
    have hre : LS.permanent ≤ (XSᴴ * XS).permanent.re := by
      have := Complex.le_def.mp hIH_c
      simpa using this.1
    rw [hXS_gram, Subpack.value_sub] at hre
    exact hre
  -- Compute LS.permanent = (∏ r ∈ S, packetP r) * (1 + N[-i-j]).permanent
  have hpS : ∀ r : Fin S.card, 0 < packetP (XSᴴ * XS) r := fun r => by
    rw [hP_sub r]; exact hp _
  have hscaled : LS.permanent =
      (∏ r : Fin S.card, packetP (XSᴴ * XS) r) * (1 + normalizedEdges (XSᴴ * XS) LS).permanent :=
    scaled_diag_perm hpS (fun r => by simp [LS, replaceDiag])
  have hLS_perm : LS.permanent =
      (∏ r ∈ S, packetP (Xᴴ * X) r) *
      (1 + N.submatrix (Subtype.val : {k : Fin b // k ≠ i ∧ k ≠ j} → Fin b) Subtype.val).permanent := by
    rw [hscaled, hNS_eq, compl_pair_submatrix_perm N i j]
    congr 1
    simp_rw [hP_sub]
    exact Finset.prod_bij (fun (r : Fin S.card) _ => Subpack.put S r)
      (fun r _ => (Subpack.idx S r).property)
      (fun _ _ _ _ h => Subpack.injective S h)
      (fun x hx => ⟨(Subpack.idx S).symm ⟨x, hx⟩, Finset.mem_univ _, by simp [Subpack.put]⟩)
      (fun _ _ => rfl)
  have hfail : packetValue (Xᴴ * X) {i, j} / (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) <
      (1 + N).permanent /
      (1 + N.submatrix (Subtype.val : {k : Fin b // k ≠ i ∧ k ≠ j} → Fin b) Subtype.val).permanent := by
    have hvu : packetValue (Xᴴ * X) {i, j} * packetValue (Xᴴ * X) S ≤ (Xᴴ * X).permanent.re := by
      have := value_union hA hdisj
      rwa [hunion, value_univ] at this
    have hP_split : ∏ r : Fin b, packetP (Xᴴ * X) r =
        (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) * ∏ r ∈ S, packetP (Xᴴ * X) r := by
      rw [← hunion, Finset.prod_union hdisj, Finset.prod_pair hij]
    have hIH_sub : (∏ r ∈ S, packetP (Xᴴ * X) r) *
        (1 + N.submatrix (Subtype.val : {k : Fin b // k ≠ i ∧ k ≠ j} → Fin b) Subtype.val).permanent ≤
        packetValue (Xᴴ * X) S := by
      rw [← hLS_perm]; exact hIH_r
    have hlt_sub : (Xᴴ * X).permanent.re <
        (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) * (∏ r ∈ S, packetP (Xᴴ * X) r) *
          (1 + N).permanent := by
      rw [← hP_split]; exact hlt
    exact fail_ratio_of_sub (value_nonneg hA _) (mul_pos (hp i) (hp j))
      (Finset.prod_pos fun r _ => hp r) (one_add_perm_pos fun a c => hN_nn a.val c.val)
      hvu hIH_sub hlt_sub
  exact two_delete_bound hu hs hn hw hP_r hnorm hij hfail

/-- Strong-induction closure of `Lieb.Subpack.Small`. -/
theorem small_proved : Subpack.Small := by
  intro d b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro X hu L hs hn hd hw hnorm
    have hA := posSemidef_conjTranspose_mul_self X
    have hp : ∀ i : Fin b, 0 < packetP (Xᴴ * X) i := fun i => packetP_pos hu i
    set N : Matrix (Fin b) (Fin b) ℝ := normalizedEdges (Xᴴ * X) L
    have hN_sym : N.IsSymm := Four.symm_edges _ hs
    have hN_diag : ∀ i, N i i = 0 := Four.diagonal_zero _ _
    have hN_nn : ∀ i j, 0 ≤ N i j := fun i j => by
      dsimp only [N, normalizedEdges, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hn i j) (Real.sqrt_nonneg _)
    suffices hmain : (∏ i : Fin b, packetP (Xᴴ * X) i) * (1 + N).permanent ≤
        (Xᴴ * X).permanent.re by
      refine (cast_mono ((Four.normalize_price hp hn hd).trans hmain)).trans
        (real_cast (permanent_nonneg hA)).le
    by_contra hlt
    push Not at hlt
    have hPprod_pos : 0 < ∏ i : Fin b, packetP (Xᴴ * X) i :=
      Finset.prod_pos fun i _ => hp i
    set R : ℝ := packetValue (Xᴴ * X) Finset.univ / ∏ i : Fin b, packetP (Xᴴ * X) i
    have hR_eq : R = (Xᴴ * X).permanent.re / ∏ i : Fin b, packetP (Xᴴ * X) i := by
      dsimp only [R]; rw [value_univ]
    have hR_lt_Z : R < (1 + N).permanent := by
      rw [hR_eq, div_lt_iff₀ hPprod_pos]; linarith
    have hR_ge_one : 1 ≤ R := by
      dsimp only [R]
      rw [one_le_div hPprod_pos]
      exact value_product hA Finset.univ
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
    have hexists_pos_edge : ∃ i j : Fin b, i < j ∧ 0 < N i j ^ 2 := by
      by_contra hnone
      push Not at hnone
      have hN0 : N = 0 := by
        ext i j
        simp only [Matrix.zero_apply]
        by_cases hij : i = j
        · subst hij; exact hN_diag i
        · rcases lt_or_gt_of_ne hij with hlt' | hgt'
          · have hle := hnone i j hlt'
            exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
          · have hle := hnone j i hgt'
            rw [hN_sym.apply j i]
            exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      rw [hN0, add_zero, Matrix.permanent_one] at hR_lt_Z
      linarith
    have htrial_ex : ∀ i : Fin b, ∃ Pi : PairCov.Trial d,
        Pi.T = (((packetP (Xᴴ * X) i)⁻¹ : ℝ) : ℂ) • Marginal.density (packet X i) ∧
        few Pi.t ∧ ∑ k, Pi.t k = 4 := fun i => by
      have hp_gram : 0 < ((packet X i)ᴴ * packet X i).permanent.re := by
        rw [← packet_gram]; exact hp i
      obtain ⟨Pi, hT, hf, htr⟩ := trial_of_density (packet X i) hp_gram
      rw [← packet_gram] at hT
      exact ⟨Pi, hT, hf, htr⟩
    let P : Fin b → PairCov.Trial d := fun i => (htrial_ex i).choose
    have hP_c : ∀ i, (P i).T = (((packetP (Xᴴ * X) i)⁻¹ : ℝ) : ℂ) • Marginal.density (packet X i) :=
      fun i => (htrial_ex i).choose_spec.1
    have hP_r : ∀ i, (P i).T = (packetP (Xᴴ * X) i)⁻¹ • Marginal.density (packet X i) := fun i => by
      rw [hP_c i]; ext a c; simp [Complex.real_smul]
    have hP_few : ∀ i, few (P i).t := fun i => (htrial_ex i).choose_spec.2.1
    have hP_tr : ∀ i, ∑ k, (P i).t k = 4 := fun i => (htrial_ex i).choose_spec.2.2
    have htwo_del : ∀ {i j : Fin b} (hij : i ≠ j),
        let t := N i j
        let p := t ^ 2
        let x := (∑ k : Fin b, N i k ^ 2) - p
        let y := (∑ k : Fin b, N j k ^ 2) - p
        let v := x + y
        let H := (7 / 10 : ℝ) * (7 / 10 - t)
        let Astar := min H (v / (2 * (1 - 7 / 10)))
        4 * p ≤ ((P i).T * (P j).T).trace.re ∧
        ((P i).T * (P j).T).trace.re < p + H ^ 2 + 2 * (Astar + t * (H - Astar)) ∧
        t < 4 / 10 := fun hij =>
      two_delete_of_ih ih hu hs hn hw hnorm hlt hP_r hij
    have hN_z0 : ∀ i j, N i j ≤ z0 := fun i j => by
      by_cases hij : i = j
      · subst hij; rw [hN_diag i]; unfold z0; norm_num
      · exact (htwo_del hij).2.2.le
    let e (i : Fin b) : ℝ := ∑ r : Fin b, N i r ^ 2
    let p (i j : Fin b) : ℝ := N i j ^ 2
    have hrow_energy (i : Fin b) : e i ≤ 49 / 100 := by
      have h1 := row_energy_le hN_sym i
      have h2 : ‖N‖ ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg N) hnorm 2
      dsimp only [e]; linarith
    have hedge_choice : ∀ i j : Fin b, i < j → 0 < p i j →
        ∃ k : ℝ, 164 / 100 ≤ k ∧ 2 * k * p i j ≤ kernelK P i j ∧
          Ufn (e i) (e j - p i j) + Ufn (e j) (e i - p i j) <
            Real.log (1 + 2 * (164 / 100) * ((e i - p i j) + (e j - p i j) + p i j)) /
              (2 * ((e i - p i j) + (e j - p i j) + p i j)) +
            (k - 164 / 100) / ((1 + k * ((e i - p i j) + (e j - p i j))) ^ 2 + 2 * k * p i j) := by
      intro i j hij hp_pos
      have hne : i ≠ j := hij.ne
      have ht_pos : 0 < N i j := lt_of_le_of_ne (hN_nn i j) (fun h0 => by
        dsimp only [p] at hp_pos; rw [← h0, zero_pow (by norm_num)] at hp_pos; exact lt_irrefl 0 hp_pos)
      have h2d := htwo_del hne
      dsimp only at h2d
      set t' := N i j
      set xi := e i - p i j
      set yj := e j - p i j
      set B' := ((P i).T * (P j).T).trace.re
      have hxi_nn : 0 ≤ xi := by
        dsimp only [xi, e, p]
        exact sub_nonneg.mpr (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      have hyj_nn : 0 ≤ yj := by
        dsimp only [yj, e, p]; rw [hN_sym.apply j i]
        exact sub_nonneg.mpr (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      have hxi_add : xi + t' ^ 2 = e i := by dsimp only [xi, p, t']; ring
      have hyj_add : yj + t' ^ 2 = e j := by dsimp only [yj, p, t']; ring
      have haff : 4 * t' ≤ ∑ a, ∑ c, overlap (P i) (P j) a c * √((P i).t a * (P j).t c) := by
        have ha := affinity_bound X i j (hp i) (hp j) (P i) (P j) (hP_c i) (hP_c j)
        have hrec_ge : t' ≤ reciprocal X i j / √(packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) := by
          dsimp only [t', N, normalizedEdges, Matrix.of_apply]
          rw [ite_eq_right hne]
          exact div_le_div_of_nonneg_right (hw i j hne) (Real.sqrt_nonneg _)
        have h4 : 4 * t' ≤ 4 * reciprocal X i j / √(packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrec_ge (by norm_num)
        exact h4.trans ha
      have hwin : EdgeWin Ufn t' (min xi yj) (max xi yj) B' := by
        apply edge_win_all
        refine ⟨ht_pos, h2d.2.2, le_min hxi_nn hyj_nn, min_le_max, ?_, ?_, ?_⟩
        · rcases le_total xi yj with hle | hle
          · rw [min_eq_left hle, hxi_add]; exact hrow_energy i
          · rw [min_eq_right hle, hyj_add]; exact hrow_energy j
        · rcases le_total xi yj with hle | hle
          · rw [max_eq_right hle, hyj_add]; exact hrow_energy j
          · rw [max_eq_left hle, hxi_add]; exact hrow_energy i
        · rw [min_add_max]; exact h2d.2.1
      obtain ⟨k, hk_ge, hk_src, hstrict⟩ := hwin
      refine ⟨k, hk_ge, ?_, ?_⟩
      · rcases hk_src with ⟨ht17, hk2059⟩ | ⟨idx, hrow_bd⟩
        · have hsm := kernelK_small_t P hP_few hP_tr ht_pos.le (by linarith : t' ≤ 0.17) haff
          have h1 : 2 * k * p i j ≤ 2 * 2.059 * t' ^ 2 := by
            dsimp only [p, t']; nlinarith [sq_nonneg t']
          exact h1.trans hsm
        · have hr_nn : 0 ≤ (rowList idx).h ∧ 0 ≤ (rowList idx).d ∧ 0 ≤ (rowList idx).a := by
            fin_cases idx <;> (dsimp only [rowList]; norm_num)
          have hkK := kernelK_lower_of_row P hP_few hP_tr haff hr_nn.1 hr_nn.2.1 hr_nn.2.2 (row_valid idx)
          exact hrow_bd.trans hkK
      · rw [min_add_max] at hstrict
        rcases le_total xi yj with hle | hle
        · rw [min_eq_left hle, max_eq_right hle, hxi_add, hyj_add] at hstrict
          exact hstrict
        · rw [min_eq_right hle, max_eq_left hle, hxi_add, hyj_add, add_comm (Ufn (e j) xi)] at hstrict
          exact hstrict
    let kmat (i j : Fin b) : ℝ :=
      if h : i < j ∧ 0 < p i j then (hedge_choice i j h.1 h.2).choose
      else if h' : j < i ∧ 0 < p j i then (hedge_choice j i h'.1 h'.2).choose
      else 164 / 100
    have hk_sym : ∀ i j, kmat i j = kmat j i := fun i j => by
      dsimp only [kmat]
      by_cases h1 : i < j ∧ 0 < p i j
      · have h2 : ¬(j < i ∧ 0 < p j i) := fun h => not_lt_of_gt h1.1 h.1
        simp [h1, h2]
      · by_cases h2 : j < i ∧ 0 < p j i
        · simp [h1, h2]
        · simp [h1, h2]
    have hk_ge : ∀ i j, i ≠ j → 164 / 100 ≤ kmat i j := fun i j _ => by
      dsimp only [kmat]
      split_ifs with h1 h2
      · exact (hedge_choice i j h1.1 h1.2).choose_spec.1
      · exact (hedge_choice j i h2.1 h2.2).choose_spec.1
      · exact le_rfl
    have hK_sym : ∀ i j, kernelK P i j = kernelK P j i := fun i j => by
      unfold kernelK
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      have hov : overlap (P i) (P j) k l = overlap (P j) (P i) l k := by
        unfold overlap
        have hconj : (((P i).U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (P j).U) k l =
            star ((((P j).U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (P i).U) l k) := by
          have h := congrFun (congrFun (Matrix.conjTranspose_mul ((P j).U : Matrix (Fin d) (Fin d) ℂ)ᴴ (P i).U) k) l
          simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hconj, norm_star]
      rw [hov, L1_symm]
    have hK_ge : ∀ i j, i ≠ j → 2 * kmat i j * p i j ≤ kernelK P i j := fun i j hij => by
      dsimp only [kmat]
      split_ifs with h1 h2
      · exact (hedge_choice i j h1.1 h1.2).choose_spec.2.1
      · have hp_eq : p i j = p j i := by dsimp only [p]; rw [hN_sym.apply i j]
        rw [hp_eq, hK_sym i j]
        exact (hedge_choice j i h2.1 h2.2).choose_spec.2.1
      · have hp0 : p i j = 0 := by
          rcases lt_or_gt_of_ne hij with hlt' | hgt'
          · have : ¬(0 < p i j) := fun hp' => h1 ⟨hlt', hp'⟩
            exact le_antisymm (not_lt.mp this) (sq_nonneg _)
          · have : ¬(0 < p j i) := fun hp' => h2 ⟨hgt', hp'⟩
            have h0 : p j i = 0 := le_antisymm (not_lt.mp this) (sq_nonneg _)
            dsimp only [p] at h0 ⊢; rw [hN_sym.apply j i]; exact h0
        rw [hp0, mul_zero]
        have haff0 : 4 * (0 : ℝ) ≤ ∑ a, ∑ c, overlap (P i) (P j) a c * √((P i).t a * (P j).t c) := by
          have ha := affinity_bound X i j (hp i) (hp j) (P i) (P j) (hP_c i) (hP_c j)
          have hrec_nn : 0 ≤ reciprocal X i j := (maxPD_nonneg _).trans (pd_reciprocal X i j)
          have h0 : (0 : ℝ) ≤ 4 * reciprocal X i j / √(packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) :=
            div_nonneg (mul_nonneg (by norm_num) hrec_nn) (Real.sqrt_nonneg _)
          linarith
        have hsm0 := kernelK_small_t P hP_few hP_tr le_rfl (by norm_num : (0 : ℝ) ≤ 0.17) haff0
        linarith
    have hp_sym : ∀ i j, p i j = p j i := fun i j => by dsimp only [p]; rw [hN_sym.apply i j]
    have hp_nn : ∀ i j, 0 ≤ p i j := fun i j => sq_nonneg _
    have hp_diag : ∀ i, p i i = 0 := fun i => by simp [p, hN_diag i]
    have hlow := log_matching_bound X hu P hP_r hP_few hp_sym hp_nn hp_diag hk_sym
      (by norm_num : (0 : ℝ) < 164 / 100) hk_ge hK_ge
    have hup := return_bound_certified hN_sym hN_nn hN_diag hnorm hN_z0
    have hsum_lt :
        (∑ i : Fin b, ∑ j : Fin b,
          if i < j ∧ 0 < p i j then p i j * (Ufn (e i) (e j - p i j) + Ufn (e j) (e i - p i j))
          else 0) <
        (∑ i : Fin b, ∑ j : Fin b,
          if i < j ∧ 0 < p i j then
            p i j * (Real.log (1 + 2 * (164 / 100) * ((e i - p i j) + (e j - p i j) + p i j)) /
              (2 * ((e i - p i j) + (e j - p i j) + p i j)) +
              (kmat i j - 164 / 100) / ((1 + kmat i j * ((e i - p i j) + (e j - p i j))) ^ 2 +
                2 * kmat i j * p i j))
          else 0) := by
      have hterm_le : ∀ i j : Fin b,
          (if i < j ∧ 0 < p i j then p i j * (Ufn (e i) (e j - p i j) + Ufn (e j) (e i - p i j)) else 0) ≤
          (if i < j ∧ 0 < p i j then
            p i j * (Real.log (1 + 2 * (164 / 100) * ((e i - p i j) + (e j - p i j) + p i j)) /
              (2 * ((e i - p i j) + (e j - p i j) + p i j)) +
              (kmat i j - 164 / 100) / ((1 + kmat i j * ((e i - p i j) + (e j - p i j))) ^ 2 +
                2 * kmat i j * p i j))
          else 0) := by
        intro i j
        split_ifs with hcond
        · have hk_eq : kmat i j = (hedge_choice i j hcond.1 hcond.2).choose := by
            dsimp only [kmat]; simp [hcond]
          rw [hk_eq]
          exact mul_le_mul_of_nonneg_left (hedge_choice i j hcond.1 hcond.2).choose_spec.2.2.le hcond.2.le
        · exact le_rfl
      obtain ⟨i₀, j₀, hi0j0, hp0⟩ := hexists_pos_edge
      have hterm_lt :
          (if i₀ < j₀ ∧ 0 < p i₀ j₀ then p i₀ j₀ * (Ufn (e i₀) (e j₀ - p i₀ j₀) + Ufn (e j₀) (e i₀ - p i₀ j₀)) else 0) <
          (if i₀ < j₀ ∧ 0 < p i₀ j₀ then
            p i₀ j₀ * (Real.log (1 + 2 * (164 / 100) * ((e i₀ - p i₀ j₀) + (e j₀ - p i₀ j₀) + p i₀ j₀)) /
              (2 * ((e i₀ - p i₀ j₀) + (e j₀ - p i₀ j₀) + p i₀ j₀)) +
              (kmat i₀ j₀ - 164 / 100) / ((1 + kmat i₀ j₀ * ((e i₀ - p i₀ j₀) + (e j₀ - p i₀ j₀))) ^ 2 +
                2 * kmat i₀ j₀ * p i₀ j₀))
          else 0) := by
        have hcond : i₀ < j₀ ∧ 0 < p i₀ j₀ := ⟨hi0j0, hp0⟩
        simp only [hcond.1, hcond.2, and_self, ite_true]
        have hk_eq : kmat i₀ j₀ = (hedge_choice i₀ j₀ hcond.1 hcond.2).choose := by
          dsimp only [kmat]; simp [hcond]
        rw [hk_eq]
        exact mul_lt_mul_of_pos_left (hedge_choice i₀ j₀ hcond.1 hcond.2).choose_spec.2.2 hp0
      refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j) ?_
      exact ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => hterm_le i₀ j) ⟨j₀, Finset.mem_univ _, hterm_lt⟩⟩
    have hlog_lt : Real.log ((1 + N).permanent) < Real.log R := by
      dsimp only [e, p] at hsum_lt
      linarith [hup, hlow, hsum_lt]
    exact hlog_lt.not_ge (Real.log_le_log hR_pos hR_lt_Z.le)

end Low
end Lieb
