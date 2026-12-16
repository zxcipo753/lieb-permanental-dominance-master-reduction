module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import LiebMasterReductionLean.FiveCaseBasic
public import LiebMasterReductionLean.FiveCaseSchurAndLieb
public import LiebMasterReductionLean.FiveCaseBlockBounds
public import LiebMasterReductionLean.FiveCaseOrder3
public import LiebMasterReductionLean.FiveCaseOrder4
public import LiebMasterReductionLean.FiveCaseOrder5Crossing
public import LiebMasterReductionLean.FiveCaseCertF20
public import LiebMasterReductionLean.FiveCaseOrder5Sym

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! ### Complete Proof for `F_{20}` (and All Subgroups `H ≤ F_{20}`, Including `C_5` and `D_5`)

This file establishes:
1. All 11 supporting affine permanent lower bounds `P0..P10` and all 51 integer-scaled quadratic
   bounds `evalQuad11Z (boundMatZ m) (yOfB B) ≤ D_BOUND * (permanent B).re`.
2. Triangle-free Motzkin-Straus theorem and the Petersen inequality `4 * T22_5 B ≤ (T2_5 B)^2`.
3. Regions 1 (`T2 ≤ 11/12`), 2 (`11/12 ≤ T2 ≤ 790/213`, via `F_{20}`-symmetry reduction into
   `CertF20.f20_region2_certified`), and 3 (`T2 ≥ 790/213`, via `121 * P8 + 299 * P7`).
4. Master `F_{20}` modulus theorem `F20_mod_le_per5` and the universal corollary
   `subgroup_le_F20_corr` resolving ALL representations of `C_5`, `D_5`, and `F_{20}` simultaneously!
-/

/-! #### 1. All 11 Supporting Affine Planes `P0..P10` and All 51 Quadratic Permanent Bounds -/

theorem affine_planes_le_per5 {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    1 + (1 / 4 : ℝ) * T2_5 B + (1 / 5 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    1 + (11 / 40 : ℝ) * T2_5 B + (1 / 5 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    1 + (3 / 10 : ℝ) * T2_5 B + (2 / 15 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    (30 / 31 : ℝ) + (21 / 62 : ℝ) * T2_5 B + (6 / 31 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    (30 / 31 : ℝ) + (12 / 31 : ℝ) * T2_5 B + (2 / 31 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    (30 / 43 : ℝ) + (24 / 43 : ℝ) * T2_5 B + (6 / 43 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    (3 / 5 : ℝ) * T2_5 B + (2 / 5 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    (-30 / 13 : ℝ) + (24 / 13 : ℝ) * T2_5 B + (-6 / 13 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    (-30 : ℝ) + 6 * T2_5 B + 6 * T22_5 B ≤ (permanent B).re ∧
    (-30 : ℝ) + 12 * T2_5 B + (-10 : ℝ) * T22_5 B ≤ (permanent B).re ∧
    (-60 : ℝ) + 12 * T2_5 B + 4 * T22_5 B ≤ (permanent B).re := by
  have hper := permanent_fin5_corr hB.isHermitian hdiag
  have hdet := det_fin5_corr hB.isHermitian hdiag
  have hdet_nn : 0 ≤ (B.det).re := (Complex.le_def.mp hB.det_nonneg).1
  have hsev := S5_seven_immanants_le_per5 hB hdiag
  have hL41 : 4 + 2 * T2_5 B + T3_5 B - T23_5 B - T5_5 B ≤ 4 * (permanent B).re := by
    have h := hsev.2.2.1; rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_41] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
  have hL32 : 5 + T2_5 B + T22_5 B - T3_5 B + T23_5 B - T4_5 B ≤ 5 * (permanent B).re := by
    have h := hsev.2.2.2.2.2.1; rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_32] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
  have hL221 : 5 - T2_5 B + T22_5 B - T3_5 B - T23_5 B + T4_5 B ≤ 5 * (permanent B).re := by
    have h := hsev.2.2.2.2.2.2; rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_221] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
  have hd_2111_nn : 0 ≤ 4 - 2 * T2_5 B + T3_5 B + T23_5 B - T5_5 B := by
    have h := (immanant_nonneg_of_rep ⊤ repS5_2111 hB).2
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_2111] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
  have hd_311_nn : 0 ≤ 6 - 2 * T22_5 B + T5_5 B := by
    have h := (immanant_nonneg_of_rep ⊤ repS5_311 hB).2
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_311] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
  have hd_221_nn : 0 ≤ 5 - T2_5 B + T22_5 B - T3_5 B - T23_5 B + T4_5 B := by
    have h := (immanant_nonneg_of_rep ⊤ repS5_221 hB).2
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_221] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
  have hS4_det4 := S4sum_det4_nonneg hB hdiag
  have hS4_d211 := S4sum_d211_nonneg hB hdiag
  have hLieb32 := lieb_3_2_sum hB hdiag
  have hbl := sum32_nonneg_blocks hB hdiag
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hL32, hL221, hLieb32, hbl.2.2.2.2.2.1]
  · linarith [hLieb32, hbl.2.2.2.2.1, hbl.2.2.2.2.2.1]
  · linarith [hLieb32, hbl.2.2.2.2.1, hbl.2.2.2.2.2.2.1]
  · linarith [hL32, hdet_nn, hdet, hLieb32, hbl.2.2.2.2.2.1]
  · linarith [hL32, hdet_nn, hdet, hLieb32, hbl.2.2.2.2.2.2.1]
  · linarith [hL41, hd_2111_nn, hS4_det4, hLieb32]
  · linarith [hLieb32, hbl.1]
  · linarith [hL41, hd_221_nn, hd_2111_nn, hbl.2.1]
  · linarith [hd_311_nn, hS4_d211, hbl.1]
  · linarith [hd_221_nn, hdet_nn, hdet, hbl.2.1, hbl.2.2.2.2.2.2.1]
  · linarith [hd_311_nn, hS4_d211, hS4_det4, hbl.2.2.1]

/-- Helper evaluating `CertF20.zT2_2` and `CertF20.zT22_2` on `yOfB B`. -/
private lemma evalQuad_T2_T22 (B : Matrix (Fin 5) (Fin 5) ℂ) :
    CertF20.evalQuad11Z CertF20.zT2_2 (yOfB B) = 2 * T2_5 B ∧
    CertF20.evalQuad11Z CertF20.zT22_2 (yOfB B) = 2 * T22_5 B := by
  have hfr5 : List.finRange 5 = [(0 : Fin 5), 1, 2, 3, 4] := rfl
  have hA : CertF20.evalQuad11Z CertF20.zA2 (yOfB B) =
      2 * (yOfB B 0 + yOfB B 1 + yOfB B 2 + yOfB B 3 + yOfB B 4) := by
    simp only [CertF20.zA2, hfr5, CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, CertF20.evalQuad11Z_y2, add_zero]
    change 2 * yOfB B 0 + (2 * yOfB B 1 + (2 * yOfB B 2 + (2 * yOfB B 3 + 2 * yOfB B 4))) = _; ring
  have hB : CertF20.evalQuad11Z CertF20.zB2 (yOfB B) =
      2 * (yOfB B 5 + yOfB B 6 + yOfB B 7 + yOfB B 8 + yOfB B 9) := by
    simp only [CertF20.zB2, hfr5, CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, CertF20.evalQuad11Z_y2, add_zero]
    change 2 * yOfB B 5 + (2 * yOfB B 6 + (2 * yOfB B 7 + (2 * yOfB B 8 + 2 * yOfB B 9))) = _; ring
  have hT2 : T2_5 B = yOfB B 0 + yOfB B 1 + yOfB B 2 + yOfB B 3 + yOfB B 4 +
      yOfB B 5 + yOfB B 6 + yOfB B 7 + yOfB B 8 + yOfB B 9 := by
    unfold T2_5; exact sum_fin_ten (yOfB B)
  constructor
  · rw [CertF20.zT2_2, CertF20.evalQuad11Z_add, hA, hB, hT2]; ring
  · have hMd : CertF20.evalQuad11Z CertF20.zMdiag2 (yOfB B) = 2 * Mdiag_5 B := by
      simp only [CertF20.zMdiag2, hfr5, CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, CertF20.evalQuad11Z_yy2, add_zero]
      change 2 * yOfB B 0 * yOfB B 5 + (2 * yOfB B 1 * yOfB B 6 + (2 * yOfB B 2 * yOfB B 7 +
        (2 * yOfB B 3 * yOfB B 8 + 2 * yOfB B 4 * yOfB B 9))) = _; unfold Mdiag_5; ring
    have hMo : CertF20.evalQuad11Z CertF20.zMout2 (yOfB B) = 2 * Mout_5 B := by
      simp only [CertF20.zMout2, hfr5, CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, CertF20.evalQuad11Z_yy2, add_zero]
      change 2 * yOfB B 0 * yOfB B 2 + (2 * yOfB B 1 * yOfB B 3 + (2 * yOfB B 2 * yOfB B 4 +
        (2 * yOfB B 3 * yOfB B 0 + 2 * yOfB B 4 * yOfB B 1))) = _; unfold Mout_5; ring
    have hMi : CertF20.evalQuad11Z CertF20.zMin2 (yOfB B) = 2 * Min_5 B := by
      simp only [CertF20.zMin2, hfr5, CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, CertF20.evalQuad11Z_yy2, add_zero]
      change 2 * yOfB B 5 * yOfB B 6 + (2 * yOfB B 6 * yOfB B 7 + (2 * yOfB B 7 * yOfB B 8 +
        (2 * yOfB B 8 * yOfB B 9 + 2 * yOfB B 9 * yOfB B 5))) = _; unfold Min_5; ring
    simp only [CertF20.zT22_2, CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hMd, hMo, hMi, add_zero]
    unfold T22_5; ring

/-- Matching bound `1 + y_{ab} + y_{cd} + y_{ab} y_{cd} ≤ per_5(B)` for any two disjoint edges `(a, b)` and `(c, d)` of `Fin 5`. -/
private lemma match_bound_corr {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1)
    (a b c d e : Fin 5) (hb : Function.Bijective ![a, b, c, d, e]) :
    1 + yEntry B a b + yEntry B c d + yEntry B a b * yEntry B c d ≤ (permanent B).re := by
  let g : Equiv.Perm (Fin 5) := Equiv.ofBijective ![a, b, c, d, e] hb
  have h1 := lieb_split_one_any (hB.submatrix g) 4
  rw [permanent_submatrix_perm g B] at h1
  have hdiag4 : (B.submatrix g g) 4 4 = 1 := hdiag _
  simp only [hdiag4, one_mul] at h1
  let B4 := (B.submatrix g g).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove
  have hB4 : B4.PosSemidef := (hB.submatrix g).submatrix (4 : Fin 5).succAbove
  have h22 := lieb_block_2_2 hB4
  have hp1 := permanent_fin2_herm (hB4.submatrix ![0, 1]).isHermitian
  have hp2 := permanent_fin2_herm (hB4.submatrix ![2, 3]).isHermitian
  have hB4d : ∀ i : Fin 4, B4 i i = 1 := fun i => hdiag _
  have heq0 : yEntry (B4.submatrix ![0, 1] ![0, 1]) 0 1 = yEntry B a b := rfl
  have heq1 : yEntry (B4.submatrix ![2, 3] ![2, 3]) 0 1 = yEntry B c d := rfl
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hB4d, one_mul] at hp1 hp2
  rw [hp1, hp2, heq0, heq1] at h22
  have hre : ((1 + (yEntry B a b : ℂ)) * (1 + (yEntry B c d : ℂ))).re =
      1 + yEntry B a b + yEntry B c d + yEntry B a b * yEntry B c d := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero, mul_zero, sub_zero]
    ring
  linarith

/-- ALL 51 integer-scaled quadratic permanent bounds `CertF20.boundMatZ m` hold for EVERY `5 × 5`
Hermitian PSD correlation matrix `B`! -/
theorem all_51_bounds_hold {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    ∀ m : Fin 51, CertF20.evalQuad11Z (CertF20.boundMatZ m) (yOfB B) ≤ (CertF20.D_BOUND : ℝ) * (permanent B).re := by
  have hT := evalQuad_T2_T22 B
  have hpl := affine_planes_le_per5 hB hdiag
  have he01 : CertF20.edgeIdx 0 1 = 0 := rfl
  have he12 : CertF20.edgeIdx 1 2 = 1 := rfl
  have he23 : CertF20.edgeIdx 2 3 = 2 := rfl
  have he34 : CertF20.edgeIdx 3 4 = 3 := rfl
  have he04 : CertF20.edgeIdx 0 4 = 4 := rfl
  have he24 : CertF20.edgeIdx 2 4 = 5 := rfl
  have he03 : CertF20.edgeIdx 0 3 = 6 := rfl
  have he14 : CertF20.edgeIdx 1 4 = 7 := rfl
  have he02 : CertF20.edgeIdx 0 2 = 8 := rfl
  have he13 : CertF20.edgeIdx 1 3 = 9 := rfl
  intro m
  by_cases h1 : m.val < 11
  · -- Bounds 0..10: the 11 affine planes `P0..P10`!
    simp only [CertF20.boundMatZ, h1, ↓reduceDIte]
    generalize (⟨m.val, h1⟩ : Fin 11) = k
    fin_cases k <;>
    · simp only [CertF20.planeMatZ, CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, CertF20.evalQuad11Z_const, CertF20.evalQuad11Z_scale,
        hT.1, hT.2, CertF20.D_BOUND, add_zero]
      norm_num
      linarith [hpl.1, hpl.2.1, hpl.2.2.1, hpl.2.2.2.1, hpl.2.2.2.2.1, hpl.2.2.2.2.2.1,
                hpl.2.2.2.2.2.2.1, hpl.2.2.2.2.2.2.2.1, hpl.2.2.2.2.2.2.2.2.1,
                hpl.2.2.2.2.2.2.2.2.2.1, hpl.2.2.2.2.2.2.2.2.2.2]
  · by_cases h2 : m.val < 16
    · -- Bounds 11..15: the 5 principal `4 × 4` lower bounds `-6 + 4 S2_4 + 2 M2_4 ≤ per_4 ≤ per_5`!
      simp only [CertF20.boundMatZ, h1, h2, ↓reduceDIte]
      generalize (⟨m.val - 11, by omega⟩ : Fin 5) = k
      have hsub4 : ∀ (r a b c d : Fin 5),
          r.succAbove 0 = a → r.succAbove 1 = b → r.succAbove 2 = c → r.succAbove 3 = d →
          -6 + 4 * (yEntry B a b + yEntry B a c + yEntry B a d + yEntry B b c + yEntry B b d + yEntry B c d) +
            2 * (yEntry B a b * yEntry B c d + yEntry B a c * yEntry B b d + yEntry B a d * yEntry B b c) ≤
            (permanent B).re := by
        intro r a b c d ha hb hc hd
        have hk_lieb : (permanent (B.submatrix r.succAbove r.succAbove)).re ≤ (permanent B).re := by
          have := lieb_split_one_any hB r; simpa [hdiag r] using this
        have hk_lb := per4_lower_bound (hB.submatrix r.succAbove) (fun i => hdiag _)
        have hsub : ∀ i j : Fin 4,
            yEntry (B.submatrix r.succAbove r.succAbove) i j = yEntry B (r.succAbove i) (r.succAbove j) := fun _ _ => rfl
        simp only [S2_4, M2_4, hsub, ha, hb, hc, hd] at hk_lb
        linarith
      have p0 := hsub4 0 1 2 3 4 rfl rfl rfl rfl
      have p1 := hsub4 1 0 2 3 4 rfl rfl rfl rfl
      have p2 := hsub4 2 0 1 3 4 rfl rfl rfl rfl
      have p3 := hsub4 3 0 1 2 4 rfl rfl rfl rfl
      have p4 := hsub4 4 0 1 2 3 rfl rfl rfl rfl
      fin_cases k <;>
      · simp only [CertF20.sub4MatZ, CertF20.sub4Verts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          he01, he12, he23, he34, he04, he24, he03, he14, he02, he13,
          CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          CertF20.evalQuad11Z_const, CertF20.evalQuad11Z_scale, CertF20.evalQuad11Z_y2,
          CertF20.evalQuad11Z_yy2, CertF20.D_BOUND, add_zero]
        dsimp only [yOfB]
        norm_num
        linarith [p0, p1, p2, p3, p4]
    · by_cases h3 : m.val < 31
      · -- Bounds 16..30: the 15 matching bounds `(1 + y_i)(1 + y_j) ≤ per_5`!
        simp only [CertF20.boundMatZ, h1, h2, h3, ↓reduceDIte]
        generalize (⟨m.val - 16, by omega⟩ : Fin 15) = k
        have hm0  := match_bound_corr hB hdiag 0 1 2 4 3 (by decide)
        have hm1  := match_bound_corr hB hdiag 1 2 0 3 4 (by decide)
        have hm2  := match_bound_corr hB hdiag 2 3 1 4 0 (by decide)
        have hm3  := match_bound_corr hB hdiag 3 4 0 2 1 (by decide)
        have hm4  := match_bound_corr hB hdiag 0 4 1 3 2 (by decide)
        have hm5  := match_bound_corr hB hdiag 0 1 2 3 4 (by decide)
        have hm6  := match_bound_corr hB hdiag 1 2 3 4 0 (by decide)
        have hm7  := match_bound_corr hB hdiag 2 3 0 4 1 (by decide)
        have hm8  := match_bound_corr hB hdiag 3 4 0 1 2 (by decide)
        have hm9  := match_bound_corr hB hdiag 0 4 1 2 3 (by decide)
        have hm10 := match_bound_corr hB hdiag 2 4 0 3 1 (by decide)
        have hm11 := match_bound_corr hB hdiag 0 3 1 4 2 (by decide)
        have hm12 := match_bound_corr hB hdiag 1 4 0 2 3 (by decide)
        have hm13 := match_bound_corr hB hdiag 0 2 1 3 4 (by decide)
        have hm14 := match_bound_corr hB hdiag 1 3 2 4 0 (by decide)
        fin_cases k <;>
        · simp only [CertF20.matchMatZ, CertF20.matchPairList, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, CertF20.evalQuad11Z_sum, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, CertF20.evalQuad11Z_const,
            CertF20.evalQuad11Z_scale, CertF20.evalQuad11Z_y2, CertF20.evalQuad11Z_yy2,
            CertF20.D_BOUND, add_zero]
          dsimp only [yOfB]
          norm_num
          linarith
      · -- Bounds 31..50: the 20 `(3, 2)` sharp block bounds `(1 + (2/3) S3)(1 + y_j)` and `2 S3 (1 + y_j)`!
        simp only [CertF20.boundMatZ, h1, h2, h3, ↓reduceDIte]
        generalize (⟨m.val - 31, by omega⟩ : Fin 20) = k
        have hs32 : ∀ a b c d e : Fin 5, Function.Bijective ![d, e, a, b, c] →
            1 + (2 / 3 : ℝ) * (yEntry B a b + yEntry B b c + yEntry B a c) + yEntry B d e +
              (2 / 3 : ℝ) * (yEntry B a b * yEntry B d e + yEntry B b c * yEntry B d e + yEntry B a c * yEntry B d e) ≤
                (permanent B).re ∧
            2 * (yEntry B a b + yEntry B b c + yEntry B a c) +
              2 * (yEntry B a b * yEntry B d e + yEntry B b c * yEntry B d e + yEntry B a c * yEntry B d e) ≤
                (permanent B).re := by
          intro a b c d e hb
          have hblk := block_32_corr hB hdiag a b c d e hb
          have hsb := sharp_fin3_bounds (hB.submatrix ![a, b, c]) (fun i => hdiag _)
          have hper3 := permanent_fin3_corr (hB.submatrix ![a, b, c]).isHermitian (fun i => hdiag _)
          have hy_nn : 0 ≤ 1 + yEntry B d e := by linarith [yEntry_nonneg B d e]
          have hS3 : S3 (B.submatrix ![a, b, c] ![a, b, c]) = yEntry B a b + yEntry B b c + yEntry B a c := rfl
          have hle1 : 1 + (2 / 3 : ℝ) * S3 (B.submatrix ![a, b, c] ![a, b, c]) ≤
              1 + S3 (B.submatrix ![a, b, c] ![a, b, c]) + T3 (B.submatrix ![a, b, c] ![a, b, c]) := by
            linarith [hsb.2.2.2.2, hper3]
          have hle2 : 2 * S3 (B.submatrix ![a, b, c] ![a, b, c]) ≤
              1 + S3 (B.submatrix ![a, b, c] ![a, b, c]) + T3 (B.submatrix ![a, b, c] ![a, b, c]) := by
            linarith [hsb.2.1, hper3]
          have hb1 := le_trans (mul_le_mul_of_nonneg_right hle1 hy_nn) hblk
          have hb2 := le_trans (mul_le_mul_of_nonneg_right hle2 hy_nn) hblk
          rw [hS3] at hb1 hb2
          exact ⟨by linarith, by linarith⟩
        have s0 := hs32 0 1 2 3 4 (by decide); have s1 := hs32 0 1 3 2 4 (by decide)
        have s2 := hs32 0 1 4 2 3 (by decide); have s3 := hs32 0 2 3 1 4 (by decide)
        have s4 := hs32 0 2 4 1 3 (by decide); have s5 := hs32 0 3 4 1 2 (by decide)
        have s6 := hs32 1 2 3 0 4 (by decide); have s7 := hs32 1 2 4 0 3 (by decide)
        have s8 := hs32 1 3 4 0 2 (by decide); have s9 := hs32 2 3 4 0 1 (by decide)
        fin_cases k <;>
        · simp only [CertF20.s32MatZ, CertF20.splits32List, Nat.reduceDiv, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            he01, he12, he23, he34, he04, he24, he03, he14, he02, he13,
            CertF20.evalQuad11Z_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            CertF20.evalQuad11Z_const, CertF20.evalQuad11Z_scale, CertF20.evalQuad11Z_y2,
            CertF20.evalQuad11Z_yy2, CertF20.D_BOUND, add_zero]
          dsimp only [yOfB]
          norm_num
          linarith [s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2,
                    s5.1, s5.2, s6.1, s6.2, s7.1, s7.2, s8.1, s8.2, s9.1, s9.2]

/-! #### 2. Triangle-Free Motzkin-Straus Theorem & Petersen Inequality `4 * T22_5 ≤ T2_5^2` -/

/-- Elementary Motzkin-Straus inequality for ANY finite triangle-free graph `E` on `Fin n`:
`2 * ∑_{u, v} 1_{E u v} * y u * y v ≤ (∑ u, y u)^2` for all `y : Fin n → ℝ` with `y ≥ 0`!
Proved by strong induction on the support size `|{u | 0 < y u}|`. -/
theorem triangle_free_motzkin_straus {n : ℕ} (E : Fin n → Fin n → Bool)
    (hIrrefl : ∀ u, E u u = false)
    (hSymm : ∀ u v, E u v = E v u)
    (hTriFree : ∀ u v w, E u v = true → E v w = true → E u w = false) :
    ∀ (y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
      2 * (∑ u : Fin n, ∑ v : Fin n, if E u v then y u * y v else 0) ≤ (∑ u : Fin n, y u) ^ 2 := by
  suffices h : ∀ (k : ℕ) (y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
      (Finset.univ.filter (fun i : Fin n => 0 < y i)).card ≤ k →
      2 * (∑ u : Fin n, ∑ v : Fin n, if E u v then y u * y v else 0) ≤ (∑ u : Fin n, y u) ^ 2 by
    intro y hy
    exact h n y hy (by simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => 0 < y i)))
  intro k
  induction k with
  | zero =>
    intro y hy hcard
    have hzero : ∀ i, y i = 0 := fun i => by
      by_contra hne
      have hpos : 0 < y i := lt_of_le_of_ne (hy i) (Ne.symm hne)
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n => 0 < y j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    simp [hzero]
  | succ m ih =>
    intro y hy hcard
    let supp := Finset.univ.filter (fun i : Fin n => 0 < y i)
    -- Helper: sum vanishes outside `supp`
    have hy0_out : ∀ i, i ∉ supp → y i = 0 := fun i hi => by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hy i)
    -- Check if there exist two distinct non-adjacent vertices `a ≠ b` in `supp`!
    by_cases hnonadj : ∃ a ∈ supp, ∃ b ∈ supp, a ≠ b ∧ E a b = false
    · rcases hnonadj with ⟨a0, ha0, b0, hb0, hab0, hE0⟩
      -- WLOG `S(a) ≥ S(b)` where `S(x) = ∑ v, if E x v then y v else 0`
      let S (x : Fin n) : ℝ := ∑ v : Fin n, if E x v then y v else 0
      have hex : ∃ a ∈ supp, ∃ b ∈ supp, a ≠ b ∧ E a b = false ∧ S b ≤ S a := by
        rcases le_total (S b0) (S a0) with hle | hle
        · exact ⟨a0, ha0, b0, hb0, hab0, hE0, hle⟩
        · exact ⟨b0, hb0, a0, ha0, hab0.symm, by rw [hSymm, hE0], hle⟩
      rcases hex with ⟨a, ha, b, hb, hab, hEab, hSba⟩
      let y' : Fin n → ℝ := fun i => if i = a then y a + y b else if i = b then 0 else y i
      have hy'_nn : ∀ i, 0 ≤ y' i := fun i => by
        dsimp only [y']; split_ifs <;> linarith [hy a, hy b, hy i]
      have hsum_eq : ∑ u : Fin n, y' u = ∑ u : Fin n, y u := by
        have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hba]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hba]
        have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, y' x = ∑ x ∈ (Finset.univ.erase a).erase b, y x := by
          apply Finset.sum_congr rfl; intro x hx
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [y', hxa, hxb]
        rw [hrest]; simp [y', hab.symm]
      have hsupp_sub : Finset.univ.filter (fun i : Fin n => 0 < y' i) ⊆ supp.erase b := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hib : i ≠ b := by intro h; subst h; simp [y', hab.symm] at hi
        refine Finset.mem_erase.mpr ⟨hib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        by_cases hia : i = a
        · subst hia; exact (Finset.mem_filter.mp ha).2
        · simpa [y', hia, hib] using hi
      have hcard' : (Finset.univ.filter (fun i : Fin n => 0 < y' i)).card ≤ m := by
        have h1 := Finset.card_le_card hsupp_sub
        rw [Finset.card_erase_of_mem hb] at h1
        have hpos := Finset.card_pos.mpr ⟨b, hb⟩
        have hcard_s : supp.card ≤ m + 1 := hcard
        omega
      -- Compare quadratic form `Q(y') - Q(y) = 2 * y b * (S a - S b) ≥ 0`!
      have hQ_ge : (∑ u : Fin n, ∑ v : Fin n, if E u v then y u * y v else 0) ≤
          (∑ u : Fin n, ∑ v : Fin n, if E u v then y' u * y' v else 0) := by
        let δ : Fin n → ℝ := fun i => y' i - y i
        have hδ : ∀ i, δ i = (if i = a then y b else 0) + (if i = b then -y b else 0) := fun i => by
          dsimp only [δ, y']; by_cases hia : i = a
          · subst hia; simp [hab]
          · by_cases hib : i = b
            · subst hib; simp [hab.symm]
            · simp [hia, hib]
        have hdiff : (∑ u : Fin n, ∑ v : Fin n, if E u v then y' u * y' v else 0) -
            (∑ u : Fin n, ∑ v : Fin n, if E u v then y u * y v else 0) =
            (∑ u : Fin n, ∑ v : Fin n, if E u v then δ u * y v else 0) +
            (∑ u : Fin n, ∑ v : Fin n, if E u v then y u * δ v else 0) +
            (∑ u : Fin n, ∑ v : Fin n, if E u v then δ u * δ v else 0) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          split_ifs
          · dsimp only [δ]; ring
          · ring
        have hsum_δy : ∑ u : Fin n, ∑ v : Fin n, (if E u v then δ u * y v else 0) = y b * (S a - S b) := by
          have hrow : ∀ u : Fin n, (∑ v : Fin n, if E u v then δ u * y v else 0) = δ u * S u := fun u => by
            dsimp only [S]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
          simp_rw [hrow, hδ, add_mul, Finset.sum_add_distrib]
          have h1 : ∑ u : Fin n, (if u = a then y b else 0) * S u = y b * S a := by
            rw [Finset.sum_eq_single a (fun u _ hua => by simp [hua]) (fun h => absurd (Finset.mem_univ a) h)]
            simp
          have h2 : ∑ u : Fin n, (if u = b then -y b else 0) * S u = -y b * S b := by
            rw [Finset.sum_eq_single b (fun u _ hub => by simp [hub]) (fun h => absurd (Finset.mem_univ b) h)]
            simp
          rw [h1, h2]; ring
        have hsum_yδ : ∑ u : Fin n, ∑ v : Fin n, (if E u v then y u * δ v else 0) = y b * (S a - S b) := by
          rw [Finset.sum_comm]
          have hcongr : ∑ v : Fin n, ∑ u : Fin n, (if E u v then y u * δ v else 0) =
              ∑ v : Fin n, ∑ u : Fin n, (if E v u then δ v * y u else 0) := by
            apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro u _
            rw [hSymm u v]; split_ifs <;> ring
          rw [hcongr, hsum_δy]
        have hsum_δδ : ∑ u : Fin n, ∑ v : Fin n, (if E u v then δ u * δ v else 0) = 0 := by
          apply Finset.sum_eq_zero; intro u _
          apply Finset.sum_eq_zero; intro v _
          by_cases hu : u = a ∨ u = b
          · by_cases hv : v = a ∨ v = b
            · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · simp [hIrrefl]
              · simp [hEab]
              · rw [hSymm]; simp [hEab]
              · simp [hIrrefl]
            · push Not at hv; simp [hδ v, hv.1, hv.2]
          · push Not at hu; simp [hδ u, hu.1, hu.2]
        have hyb_nn : 0 ≤ y b := hy b
        linarith [mul_nonneg hyb_nn (sub_nonneg.mpr hSba)]
      have hIH := ih y' hy'_nn hcard'
      rw [hsum_eq] at hIH
      linarith
    · -- Case 2: Every two distinct vertices in `supp` are adjacent -> by triangle-freeness, `supp.card ≤ 2`!
      push Not at hnonadj
      have hcard_le2 : supp.card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < supp.card)
        have hc1 : 1 < (supp.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by omega : 0 < (supp.erase a).card)
        have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
        have hb : b ∈ supp := (Finset.mem_erase.mp hb_er).2
        have hc2 : 0 < ((supp.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb_er]; omega
        obtain ⟨c, hc_er⟩ := Finset.card_pos.mp hc2
        have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1
        have hc : c ∈ supp := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).2
        have habE : E a b = true := Bool.eq_true_of_not_eq_false (hnonadj a ha b hb hba.symm)
        have hbcE : E b c = true := Bool.eq_true_of_not_eq_false (hnonadj b hb c hc hcb.symm)
        have hacE : E a c = true := Bool.eq_true_of_not_eq_false (hnonadj a ha c hc hca.symm)
        have hcontra := hTriFree a b c habE hbcE
        rw [hacE] at hcontra; exact Bool.noConfusion hcontra
      -- For `supp.card ≤ 2`, directly check `2 * ∑_{u,v} E u v * y u * y v ≤ (∑ u, y u)^2`!
      have hsq_exp : (∑ u : Fin n, y u) ^ 2 =
          (∑ u : Fin n, (y u) ^ 2) + ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, y u * y v := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ u : Fin n, y u * ∑ v : Fin n, y v = (y u) ^ 2 + ∑ v ∈ Finset.univ.erase u, y u * y v := by
          intro u; rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), sq]
        simp_rw [h1, Finset.sum_add_distrib]
      rcases Nat.le_succ_iff.mp hcard_le2 with hle1 | hcard2
      · -- `supp.card ≤ 1`: at most one nonzero `y u`, so `y u * y v = 0` for all `u ≠ v`!
        have hzero_off : ∑ u : Fin n, ∑ v : Fin n, (if E u v then y u * y v else 0) = 0 := by
          apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
          by_cases huv : u = v
          · subst huv; simp [hIrrefl]
          · by_cases hu : u ∈ supp
            · have hv : v ∉ supp := by
                intro hv
                have h2 : 2 ≤ supp.card := by
                  have hsub : ({u, v} : Finset (Fin n)) ⊆ supp := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
                  have := Finset.card_le_card hsub; rwa [Finset.card_pair huv] at this
                omega
              simp [hy0_out v hv]
            · simp [hy0_out u hu]
        rw [hzero_off, mul_zero]; exact sq_nonneg _
      · -- `supp.card = 2`: `supp = {a, b}`, so `2 * (2 * y a * y b) = 4 * y a * y b ≤ (y a + y b)^2`!
        obtain ⟨a, b, hab, hsupp_eq⟩ := Finset.card_eq_two.mp hcard2
        have hsum_y : ∑ u : Fin n, y u = y a + y b := by
          have h1 : ∑ u : Fin n, y u = ∑ u ∈ supp, y u :=
            (Finset.sum_subset (Finset.subset_univ supp) (fun x _ hx => hy0_out x hx)).symm
          rw [h1, hsupp_eq, Finset.sum_pair hab]
        have hsum_E : ∑ u : Fin n, ∑ v : Fin n, (if E u v then y u * y v else 0) ≤ 2 * (y a * y b) := by
          have h1 : ∑ u : Fin n, ∑ v : Fin n, (if E u v then y u * y v else 0) =
              ∑ u ∈ supp, ∑ v ∈ supp, (if E u v then y u * y v else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ supp) (fun u _ hu => by
              apply Finset.sum_eq_zero; intro v _; simp [hy0_out u hu])]
            apply Finset.sum_congr rfl; intro u _
            exact (Finset.sum_subset (Finset.subset_univ supp) (fun v _ hv => by simp [hy0_out v hv])).symm
          rw [h1, hsupp_eq, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
          simp only [hIrrefl, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
          have hnn : 0 ≤ y a * y b := mul_nonneg (hy a) (hy b)
          cases E a b <;> cases E b a <;> simp <;> linarith
        rw [hsum_y]; nlinarith [sq_nonneg (y a - y b)]

/-- Disjointness adjacency of the 10 edges of `K_5` (the Petersen graph!). -/
private def petersenAdj (i j : Fin 10) : Bool :=
  let e : Fin 10 → Fin 5 × Fin 5 :=
    ![(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (2, 4), (0, 3), (1, 4), (0, 2), (1, 3)]
  let (a, b) := e i
  let (c, d) := e j
  decide (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)

private lemma petersen_props :
    (∀ u : Fin 10, petersenAdj u u = false) ∧
    (∀ u v : Fin 10, petersenAdj u v = petersenAdj v u) ∧
    (∀ u v w : Fin 10, petersenAdj u v = true → petersenAdj v w = true → petersenAdj u w = false) := by
  decide

/-- Petersen inequality: `4 * T22_5 B ≤ (T2_5 B)^2` for EVERY `5 × 5` matrix `B`! -/
theorem T22_5_le_T2_sq_div_four (B : Matrix (Fin 5) (Fin 5) ℂ) :
    4 * T22_5 B ≤ (T2_5 B) ^ 2 := by
  have hy_nn : ∀ i : Fin 10, 0 ≤ yOfB B i := fun i => by fin_cases i <;> exact yEntry_nonneg B _ _
  have hms := triangle_free_motzkin_straus petersenAdj petersen_props.1 petersen_props.2.1 petersen_props.2.2
    (yOfB B) hy_nn
  have hsum_eq : ∑ u : Fin 10, ∑ v : Fin 10, (if petersenAdj u v then yOfB B u * yOfB B v else 0) = 2 * T22_5 B := by
    simp_rw [sum_fin_ten]
    norm_num [petersenAdj]
    unfold T22_5 Mdiag_5 Mout_5 Min_5; ring
  rw [hsum_eq] at hms
  unfold T2_5
  linarith

/-! #### 3. Global Proof of `F20_mod (yOfB B) ≤ (permanent B).re` Across All 3 Regions -/

/-- Universal simple upper bound `F20_mod y ≤ 1 + (7/5) * T22` for all `y ∈ [0, 1]^10`. -/
lemma F20_mod_le_simple {y : Fin 10 → ℝ} (hy_nn : ∀ i, 0 ≤ y i) (hy_le1 : ∀ i, y i ≤ 1) :
    CertF20.F20_mod y ≤ 1 + (7 / 5 : ℝ) * (
      (y 0 * y 5 + y 1 * y 6 + y 2 * y 7 + y 3 * y 8 + y 4 * y 9) +
      (y 0 * y 2 + y 1 * y 3 + y 2 * y 4 + y 3 * y 0 + y 4 * y 1) +
      (y 5 * y 6 + y 6 * y 7 + y 7 * y 8 + y 8 * y 9 + y 9 * y 5)) := by
  have h4 : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 2 * Real.sqrt (a * b * c * d) ≤ a * b + c * d := by
    intro a b c d ha hb hc hd
    have hsq : (2 * Real.sqrt (a * b * c * d)) ^ 2 ≤ (a * b + c * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (a * b - c * d)]
    nlinarith [Real.sqrt_nonneg (a * b * c * d), mul_nonneg ha hb, mul_nonneg hc hd]
  have q0 := h4 (y 1) (y 3) (y 9) (y 5) (hy_nn 1) (hy_nn 3) (hy_nn 9) (hy_nn 5)
  have q1 := h4 (y 2) (y 4) (y 5) (y 6) (hy_nn 2) (hy_nn 4) (hy_nn 5) (hy_nn 6)
  have q2 := h4 (y 3) (y 0) (y 6) (y 7) (hy_nn 3) (hy_nn 0) (hy_nn 6) (hy_nn 7)
  have q3 := h4 (y 4) (y 1) (y 7) (y 8) (hy_nn 4) (hy_nn 1) (hy_nn 7) (hy_nn 8)
  have q4 := h4 (y 0) (y 2) (y 8) (y 9) (hy_nn 0) (hy_nn 2) (hy_nn 8) (hy_nn 9)
  have cA := CertF20.cycle5_matching_bound (hy_nn 0) (hy_nn 1) (hy_nn 2) (hy_nn 3) (hy_nn 4)
    (hy_le1 0) (hy_le1 1) (hy_le1 2) (hy_le1 3) (hy_le1 4)
  have cB := CertF20.cycle5_matching_bound (hy_nn 5) (hy_nn 7) (hy_nn 9) (hy_nn 6) (hy_nn 8)
    (hy_le1 5) (hy_le1 7) (hy_le1 9) (hy_le1 6) (hy_le1 8)
  have eB1 : y 5 * y 7 * y 9 * y 6 * y 8 = y 5 * y 6 * y 7 * y 8 * y 9 := by ring
  have eB2 : y 5 * y 9 + y 7 * y 6 + y 9 * y 8 + y 6 * y 5 + y 8 * y 7 =
      y 5 * y 6 + y 6 * y 7 + y 7 * y 8 + y 8 * y 9 + y 9 * y 5 := by ring
  rw [eB1, eB2] at cB
  have hMd_nn : 0 ≤ y 0 * y 5 + y 1 * y 6 + y 2 * y 7 + y 3 * y 8 + y 4 * y 9 := by
    have := hy_nn 0; have := hy_nn 1; have := hy_nn 2; have := hy_nn 3; have := hy_nn 4
    have := hy_nn 5; have := hy_nn 6; have := hy_nn 7; have := hy_nn 8; have := hy_nn 9
    positivity
  unfold CertF20.F20_mod
  linarith

/-- The Frobenius group `F_{20} = AGL(1, 5) = ⟨(0 1 2 3 4), (1 2 4 3)⟩ ≤ S_5` of order 20. -/
def F20Subgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  Subgroup.closure {mkP5 1 2 3 4 0, mkP5 0 2 4 1 3}

def L_F20_all : List (Equiv.Perm (Fin 5)) :=
  [ -- 1
    mkP5 0 1 2 3 4,
    -- 5 involutions (double transpositions in D_5)
    mkP5 0 4 3 2 1, mkP5 1 0 4 3 2, mkP5 2 1 0 4 3, mkP5 3 2 1 0 4, mkP5 4 3 2 1 0,
    -- 10 4-cycles (5 inverse pairs matching k = 0, 1, 2, 3, 4 in CertF20.F20_mod!)
    mkP5 0 2 4 1 3, mkP5 0 3 1 4 2,
    mkP5 4 1 3 0 2, mkP5 3 1 4 2 0,
    mkP5 1 4 2 0 3, mkP5 3 0 2 4 1,
    mkP5 2 4 1 3 0, mkP5 4 2 0 3 1,
    mkP5 1 3 0 2 4, mkP5 2 0 3 1 4,
    -- 4 5-cycles (2 inverse pairs: outer & inner)
    mkP5 1 2 3 4 0, mkP5 4 0 1 2 3,
    mkP5 2 3 4 0 1, mkP5 3 4 0 1 2 ]

lemma F20_mem_iff (σ : Equiv.Perm (Fin 5)) : σ ∈ F20Subgroup ↔ σ ∈ L_F20_all := by
  let c5 := mkP5 1 2 3 4 0
  let f4 := mkP5 0 2 4 1 3
  constructor
  · intro h
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ h
    · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> decide
    · decide
    · have hcl_b : L_F20_all.all (fun a => L_F20_all.all (fun b => L_F20_all.any (fun c => decide (a * b = c)))) = true := by decide
      intro x y _ _ hx hy
      obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcl_b x hx) y hy)
      exact of_decide_eq_true hEq ▸ hc
    · have hinv_b : L_F20_all.all (fun a => L_F20_all.any (fun c => decide (a⁻¹ = c))) = true := by decide
      intro x _ hx
      obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hinv_b x hx)
      exact of_decide_eq_true hEq ▸ hc
  · intro h
    let step (S : Finset (Equiv.Perm (Fin 5))) : Finset (Equiv.Perm (Fin 5)) :=
      S ∪ S.image (c5 * ·) ∪ S.image (f4 * ·)
    have hstep_sub : ∀ (m : ℕ) (S : Finset (Equiv.Perm (Fin 5))),
        (∀ x ∈ S, x ∈ F20Subgroup) → ∀ x ∈ step^[m] S, x ∈ F20Subgroup := by
      intro m
      induction m with
      | zero => intro S hS x hx; exact hS x hx
      | succ r ih =>
        intro S hS x hx
        rw [Function.iterate_succ_apply'] at hx
        simp only [step, Finset.mem_union, Finset.mem_image] at hx
        rcases hx with (h1 | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
        · exact ih S hS x h1
        · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [c5])) (ih S hS y hy)
        · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [f4])) (ih S hS y hy)
    have hcov_b : L_F20_all.all (fun x => decide (x ∈ step^[7] ({1} : Finset _))) = true := by decide
    exact hstep_sub 7 {1} (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact Subgroup.one_mem _) σ
      (of_decide_eq_true (List.all_eq_true.mp hcov_b σ h))

/-- Exact evaluation of the `F_{20}` modulus sum `∑ σ : F20Subgroup, ‖∏ i, B i (σ.1 i)‖ = F20_mod (yOfB B)`. -/
lemma F20_modsum_eq {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    ∑ σ : F20Subgroup, ‖∏ i : Fin 5, B i (σ.1 i)‖ = CertF20.F20_mod (yOfB B) := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.isHermitian.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
  have hsym : ∀ i j, yEntry B i j = yEntry B j i := fun i j => yEntry_symm hB.isHermitian i j
  have hnsq_sqrt : ∀ z : ℂ, ‖z‖ = Real.sqrt (Complex.normSq z) := fun z => by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  have hbij : ∑ σ : F20Subgroup, ‖∏ i : Fin 5, B i (σ.1 i)‖ =
      ∑ σ ∈ L_F20_all.toFinset, ‖∏ i : Fin 5, B i (σ i)‖ :=
    Finset.sum_nbij Subtype.val
      (fun σ _ => List.mem_toFinset.mpr ((F20_mem_iff σ.1).mp σ.2))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun τ hτ => ⟨⟨τ, (F20_mem_iff τ).mpr (List.mem_toFinset.mp hτ)⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij, List.sum_toFinset _ (by decide : L_F20_all.Nodup)]
  have hpair_n : ∀ i j, ‖B i j * B j i‖ = yEntry B i j := fun i j => by
    rw [hHerm i j, Complex.mul_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]; rfl
  have hdswap_n : ∀ (σ : Equiv.Perm (Fin 5)) (u1 v1 u2 v2 w : Fin 5),
      u1 ≠ v1 → u1 ≠ u2 → u1 ≠ v2 → u1 ≠ w → v1 ≠ u2 → v1 ≠ v2 → v1 ≠ w → u2 ≠ v2 → u2 ≠ w → v2 ≠ w →
      σ u1 = v1 → σ v1 = u1 → σ u2 = v2 → σ v2 = u2 → σ w = w →
      ‖∏ i : Fin 5, B i (σ i)‖ = yEntry B u1 v1 * yEntry B u2 v2 := by
    intro σ u1 v1 u2 v2 w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s1 s2 s3 s4 s5
    have huniv : (Finset.univ : Finset (Fin 5)) = {u1, v1, u2, v2, w} := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]),
          Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
          Finset.card_insert_of_notMem (by simp [h8, h9]),
          Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]; simp
    have hp : ∏ i : Fin 5, B i (σ i) = (B u1 v1 * B v1 u1) * (B u2 v2 * B v2 u2) := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          s1, s2, s3, s4, s5, hdiag]; ring
    rw [hp, norm_mul, hpair_n, hpair_n]
  have hcyc4_n : ∀ (σ : Equiv.Perm (Fin 5)) (a b c d f : Fin 5),
      a ≠ b → a ≠ c → a ≠ d → a ≠ f → b ≠ c → b ≠ d → b ≠ f → c ≠ d → c ≠ f → d ≠ f →
      σ a = b → σ b = c → σ c = d → σ d = a → σ f = f →
      ‖∏ i : Fin 5, B i (σ i)‖ = Real.sqrt (yEntry B a b * yEntry B b c * yEntry B c d * yEntry B d a) := by
    intro σ a b c d f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s1 s2 s3 s4 s5
    have huniv : (Finset.univ : Finset (Fin 5)) = {a, b, c, d, f} := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]),
          Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
          Finset.card_insert_of_notMem (by simp [h8, h9]),
          Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]; simp
    have hp : ∏ i : Fin 5, B i (σ i) = B a b * B b c * B c d * B d a := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          s1, s2, s3, s4, s5, hdiag]; ring
    rw [hp, hnsq_sqrt]; simp only [map_mul]; rfl
  have hcyc5_n : ∀ (σ : Equiv.Perm (Fin 5)) (a b c d e : Fin 5),
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      σ a = b → σ b = c → σ c = d → σ d = e → σ e = a →
      ‖∏ i : Fin 5, B i (σ i)‖ = Real.sqrt (yEntry B a b * yEntry B b c * yEntry B c d * yEntry B d e * yEntry B e a) := by
    intro σ a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s1 s2 s3 s4 s5
    have huniv : (Finset.univ : Finset (Fin 5)) = {a, b, c, d, e} := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]),
          Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
          Finset.card_insert_of_notMem (by simp [h8, h9]),
          Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]; simp
    have hp : ∏ i : Fin 5, B i (σ i) = B a b * B b c * B c d * B d e * B e a := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          s1, s2, s3, s4, s5]; ring
    rw [hp, hnsq_sqrt]; simp only [map_mul]; rfl
  simp only [L_F20_all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 : ‖∏ i : Fin 5, B i (mkP5 0 1 2 3 4 i)‖ = 1 := by
    have hv : mkP5 0 1 2 3 4 = 1 := by decide
    simp [hv, hdiag]
  rw [h1,
      hdswap_n (mkP5 0 4 3 2 1) 2 3 1 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap_n (mkP5 1 0 4 3 2) 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap_n (mkP5 2 1 0 4 3) 3 4 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap_n (mkP5 3 2 1 0 4) 1 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap_n (mkP5 4 3 2 1 0) 0 4 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      -- 5 pairs of 4-cycles matching k = 0, 1, 2, 3, 4:
      hcyc4_n (mkP5 0 2 4 1 3) 1 2 4 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 0 3 1 4 2) 1 3 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 4 1 3 0 2) 0 4 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 3 1 4 2 0) 0 3 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 1 4 2 0 3) 0 1 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 3 0 2 4 1) 0 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 2 4 1 3 0) 0 2 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 4 2 0 3 1) 0 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 1 3 0 2 4) 0 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc4_n (mkP5 2 0 3 1 4) 0 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      -- 2 pairs of 5-cycles:
      hcyc5_n (mkP5 1 2 3 4 0) 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc5_n (mkP5 4 0 1 2 3) 0 4 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc5_n (mkP5 2 3 4 0 1) 0 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hcyc5_n (mkP5 3 4 0 1 2) 0 3 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [hsym 3 1, hsym 4 3, hsym 2 1, hsym 3 0, hsym 2 0, hsym 4 0, hsym 4 1, hsym 4 2, hsym 3 2, hsym 1 0]
  unfold CertF20.F20_mod yOfB
  have sq0a : yEntry B 1 2 * yEntry B 2 4 * yEntry B 3 4 * yEntry B 1 3 = yEntry B 1 2 * yEntry B 3 4 * yEntry B 1 3 * yEntry B 2 4 := by ring
  have sq0b : yEntry B 1 3 * yEntry B 3 4 * yEntry B 2 4 * yEntry B 1 2 = yEntry B 1 2 * yEntry B 3 4 * yEntry B 1 3 * yEntry B 2 4 := by ring
  have sq1a : yEntry B 0 4 * yEntry B 2 4 * yEntry B 2 3 * yEntry B 0 3 = yEntry B 2 3 * yEntry B 0 4 * yEntry B 2 4 * yEntry B 0 3 := by ring
  have sq1b : yEntry B 0 3 * yEntry B 2 3 * yEntry B 2 4 * yEntry B 0 4 = yEntry B 2 3 * yEntry B 0 4 * yEntry B 2 4 * yEntry B 0 3 := by ring
  have sq2a : yEntry B 0 1 * yEntry B 1 4 * yEntry B 3 4 * yEntry B 0 3 = yEntry B 3 4 * yEntry B 0 1 * yEntry B 0 3 * yEntry B 1 4 := by ring
  have sq2b : yEntry B 0 3 * yEntry B 3 4 * yEntry B 1 4 * yEntry B 0 1 = yEntry B 3 4 * yEntry B 0 1 * yEntry B 0 3 * yEntry B 1 4 := by ring
  have sq3a : yEntry B 0 2 * yEntry B 1 2 * yEntry B 1 4 * yEntry B 0 4 = yEntry B 0 4 * yEntry B 1 2 * yEntry B 1 4 * yEntry B 0 2 := by ring
  have sq3b : yEntry B 0 4 * yEntry B 1 4 * yEntry B 1 2 * yEntry B 0 2 = yEntry B 0 4 * yEntry B 1 2 * yEntry B 1 4 * yEntry B 0 2 := by ring
  have sq4a : yEntry B 0 1 * yEntry B 1 3 * yEntry B 2 3 * yEntry B 0 2 = yEntry B 0 1 * yEntry B 2 3 * yEntry B 0 2 * yEntry B 1 3 := by ring
  have sq4b : yEntry B 0 2 * yEntry B 2 3 * yEntry B 1 3 * yEntry B 0 1 = yEntry B 0 1 * yEntry B 2 3 * yEntry B 0 2 * yEntry B 1 3 := by ring
  have sq5a : yEntry B 0 4 * yEntry B 3 4 * yEntry B 2 3 * yEntry B 1 2 * yEntry B 0 1 =
      yEntry B 0 1 * yEntry B 1 2 * yEntry B 2 3 * yEntry B 3 4 * yEntry B 0 4 := by ring
  have sq5b : yEntry B 0 2 * yEntry B 2 4 * yEntry B 1 4 * yEntry B 1 3 * yEntry B 0 3 =
      yEntry B 2 4 * yEntry B 0 3 * yEntry B 1 4 * yEntry B 0 2 * yEntry B 1 3 := by ring
  have sq5c : yEntry B 0 3 * yEntry B 1 3 * yEntry B 1 4 * yEntry B 2 4 * yEntry B 0 2 =
      yEntry B 2 4 * yEntry B 0 3 * yEntry B 1 4 * yEntry B 0 2 * yEntry B 1 3 := by ring
  rw [sq0a, sq0b, sq1a, sq1b, sq2a, sq2b, sq3a, sq3b, sq4a, sq4b, sq5a, sq5b, sq5c]
  ring

/-- Action of a permutation `g : Equiv.Perm (Fin 5)` on the 10 edge indices matching `yOfB`. -/
private def edgeEndpoints : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (3, 4) | 4 => (0, 4)
  | 5 => (2, 4) | 6 => (0, 3) | 7 => (1, 4) | 8 => (0, 2) | 9 => (1, 3)

private def edgeAct (g : Equiv.Perm (Fin 5)) (i : Fin 10) : Fin 10 :=
  CertF20.edgeIdx (g (edgeEndpoints i).1).val (g (edgeEndpoints i).2).val

private lemma yOfB_submatrix (g : Equiv.Perm (Fin 5)) {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.IsHermitian) (i : Fin 10) :
    yOfB (B.submatrix g g) i = yOfB B (edgeAct g i) := by
  have hsym : ∀ u v : Fin 5, u ≠ v → yEntry B u v = yOfB B (CertF20.edgeIdx u.val v.val) := by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first | exact absurd rfl huv | rfl | exact yEntry_symm hB _ _
  have hne_ep : ∀ k : Fin 10, (edgeEndpoints k).1 ≠ (edgeEndpoints k).2 := by decide
  have hne : g (edgeEndpoints i).1 ≠ g (edgeEndpoints i).2 := fun h => hne_ep i (g.injective h)
  have hcur : yOfB (B.submatrix g g) i = yEntry B (g (edgeEndpoints i).1) (g (edgeEndpoints i).2) := by
    fin_cases i <;> rfl
  rw [hcur]
  exact hsym (g (edgeEndpoints i).1) (g (edgeEndpoints i).2) hne

private lemma edgeAct_bijective (g : Equiv.Perm (Fin 5)) : Function.Bijective (edgeAct g) := by
  have hne_ep : ∀ k : Fin 10, (edgeEndpoints k).1 ≠ (edgeEndpoints k).2 := by decide
  have hinj : Function.Injective (edgeAct g) := by
    intro i j hij
    have hpair : ∀ u v : Fin 5, u ≠ v →
        (edgeEndpoints (CertF20.edgeIdx u.val v.val) = (u, v) ∨
         edgeEndpoints (CertF20.edgeIdx u.val v.val) = (v, u)) := by decide
    have hne1 : g (edgeEndpoints i).1 ≠ g (edgeEndpoints i).2 := fun h => hne_ep i (g.injective h)
    have hne2 : g (edgeEndpoints j).1 ≠ g (edgeEndpoints j).2 := fun h => hne_ep j (g.injective h)
    have h1 := hpair (g (edgeEndpoints i).1) (g (edgeEndpoints i).2) hne1
    have h2 := hpair (g (edgeEndpoints j).1) (g (edgeEndpoints j).2) hne2
    change edgeEndpoints (edgeAct g i) = _ ∨ edgeEndpoints (edgeAct g i) = _ at h1
    change edgeEndpoints (edgeAct g j) = _ ∨ edgeEndpoints (edgeAct g j) = _ at h2
    rw [hij] at h1
    have hset : (edgeEndpoints i).1 = (edgeEndpoints j).1 ∧ (edgeEndpoints i).2 = (edgeEndpoints j).2 ∨
        (edgeEndpoints i).1 = (edgeEndpoints j).2 ∧ (edgeEndpoints i).2 = (edgeEndpoints j).1 := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · left; have := h1.symm.trans h2; exact ⟨g.injective (congrArg Prod.fst this), g.injective (congrArg Prod.snd this)⟩
      · right; have := h1.symm.trans h2; exact ⟨g.injective (congrArg Prod.fst this), g.injective (congrArg Prod.snd this)⟩
      · right; have := h1.symm.trans h2; exact ⟨g.injective (congrArg Prod.snd this), g.injective (congrArg Prod.fst this)⟩
      · left; have := h1.symm.trans h2; exact ⟨g.injective (congrArg Prod.snd this), g.injective (congrArg Prod.fst this)⟩
    have huniq : ∀ a b : Fin 10,
        ((edgeEndpoints a).1 = (edgeEndpoints b).1 ∧ (edgeEndpoints a).2 = (edgeEndpoints b).2 ∨
         (edgeEndpoints a).1 = (edgeEndpoints b).2 ∧ (edgeEndpoints a).2 = (edgeEndpoints b).1) → a = b := by decide
    exact huniq i j hset
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- Main `F_{20}` modulus theorem: `∑ σ : F20Subgroup, ‖∏ i, B i (σ.1 i)‖ ≤ (permanent B).re`
for EVERY `5 × 5` complex Hermitian PSD correlation matrix `B`! -/
theorem F20_mod_le_per5 {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    ∑ σ : F20Subgroup, ‖∏ i : Fin 5, B i (σ.1 i)‖ ≤ (permanent B).re := by
  rw [F20_modsum_eq hB hdiag]
  have hy_nn : ∀ i : Fin 10, 0 ≤ yOfB B i := fun i => by fin_cases i <;> exact yEntry_nonneg B _ _
  have hy_le1 : ∀ i : Fin 10, yOfB B i ≤ 1 := fun i => by fin_cases i <;> exact yEntry_le_one hB hdiag _ _
  have hsimple : CertF20.F20_mod (yOfB B) ≤ 1 + (7 / 5 : ℝ) * T22_5 B := F20_mod_le_simple hy_nn hy_le1
  have hpl := affine_planes_le_per5 hB hdiag
  by_cases hR1 : T2_5 B ≤ 11 / 12
  · have hpet := T22_5_le_T2_sq_div_four B
    have hT2_nn : 0 ≤ T2_5 B := Finset.sum_nonneg fun i _ => hy_nn i
    nlinarith [hpl.2.1, hsimple, hpet]
  · by_cases hR3 : 790 / 213 ≤ T2_5 B
    · linarith [hpl.2.2.2.2.2.2.2.1, hpl.2.2.2.2.2.2.2.2.1, hsimple]
    · push Not at hR1 hR3
      obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (yOfB B) Finset.univ_nonempty
      let gOfEdge : Fin 10 → Equiv.Perm (Fin 5) :=
        ![mkP5 0 1 2 3 4, mkP5 1 2 3 4 0, mkP5 2 3 4 0 1, mkP5 3 4 0 1 2, mkP5 4 0 1 2 3,
          mkP5 2 4 1 3 0, mkP5 3 0 2 4 1, mkP5 4 1 3 0 2, mkP5 0 2 4 1 3, mkP5 1 3 0 2 4]
      have hg_mem : ∀ i : Fin 10, gOfEdge i ∈ F20Subgroup := fun i =>
        (F20_mem_iff _).mpr (by revert i; decide)
      have hg_zero : ∀ i : Fin 10, edgeAct (gOfEdge i) 0 = i := by decide
      have hconj_inv : ∀ (g : Equiv.Perm (Fin 5)), g ∈ F20Subgroup →
          (∑ σ : F20Subgroup, ‖∏ i : Fin 5, (B.submatrix g g) i (σ.1 i)‖) =
            ∑ σ : F20Subgroup, ‖∏ i : Fin 5, B i (σ.1 i)‖ := by
        intro g hg
        refine Finset.sum_nbij (fun σ => ⟨g * σ.1 * g⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _ hg σ.2) (Subgroup.inv_mem _ hg)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by
            dsimp only at h
            have hv : g * a.1 * g⁻¹ = g * b.1 * g⁻¹ := Subtype.mk.inj h
            have h1 : g⁻¹ * (g * a.1 * g⁻¹) * g = g⁻¹ * (g * b.1 * g⁻¹) * g := by rw [hv]
            exact Subtype.ext (by simpa [mul_assoc] using h1))
          (fun τ _ => ⟨⟨g⁻¹ * τ.1 * g, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) τ.2) hg⟩,
            Finset.mem_univ _, Subtype.ext (by simp [mul_assoc])⟩)
          (fun σ _ => by
            congr 1
            exact Fintype.prod_equiv g (fun i => B (g i) (g (σ.1 i))) (fun j => B j ((g * σ.1 * g⁻¹) j))
              (fun i => by simp [Equiv.Perm.mul_apply]))
      let g1 := gOfEdge i0
      let B1 := B.submatrix g1 g1
      have hB1 : B1.PosSemidef := hB.submatrix g1
      let τ0 := mkP5 1 0 4 3 2
      have hτ0_mem : τ0 ∈ F20Subgroup := (F20_mem_iff _).mpr (by decide)
      have hτ0_act : edgeAct τ0 0 = 0 ∧ edgeAct τ0 1 = 4 ∧ edgeAct τ0 2 = 3 ∧ edgeAct τ0 3 = 2 ∧
          edgeAct τ0 4 = 1 ∧ edgeAct τ0 7 = 8 ∧ edgeAct τ0 8 = 7 := by decide
      let g : Equiv.Perm (Fin 5) :=
        if yOfB B1 4 + yOfB B1 7 + yOfB B1 2 ≤ yOfB B1 8 + yOfB B1 1 + yOfB B1 3 then g1 else g1 * τ0
      have hgF20 : g ∈ F20Subgroup := by
        dsimp only [g]; split_ifs
        · exact hg_mem i0
        · exact Subgroup.mul_mem _ (hg_mem i0) hτ0_mem
      let Bg := B.submatrix g g
      have hBg : Bg.PosSemidef := hB.submatrix g
      have hBg_diag : ∀ i, Bg i i = 1 := fun i => hdiag (g i)
      have hF20_eq : CertF20.F20_mod (yOfB Bg) = CertF20.F20_mod (yOfB B) := by
        rw [← F20_modsum_eq hBg hBg_diag, ← F20_modsum_eq hB hdiag, hconj_inv g hgF20]
      have hper_eq : (permanent Bg).re = (permanent B).re := by rw [permanent_submatrix_perm g B]
      have hT2_eq : ∑ i : Fin 10, yOfB Bg i = T2_5 B := by
        dsimp only [Bg]
        simp_rw [yOfB_submatrix g hB.isHermitian]
        exact Fintype.sum_equiv (Equiv.ofBijective (edgeAct g) (edgeAct_bijective g)) _ _ (fun _ => rfl)
      have hBg_y0_eq : yOfB Bg 0 = yOfB B i0 := by
        dsimp only [Bg, g]; split_ifs
        · rw [yOfB_submatrix g1 hB.isHermitian, hg_zero i0]
        · have hsub : B.submatrix (g1 * τ0) (g1 * τ0) = B1.submatrix τ0 τ0 := by
            ext a b; simp [B1, Matrix.submatrix_apply]
          rw [hsub, yOfB_submatrix τ0 hB1.isHermitian, hτ0_act.1, yOfB_submatrix g1 hB.isHermitian, hg_zero i0]
      have hBg_max : ∀ i : Fin 10, yOfB Bg i ≤ yOfB Bg 0 := by
        intro i; rw [hBg_y0_eq, yOfB_submatrix g hB.isHermitian]; exact hi0_max _ (Finset.mem_univ _)
      have hBg_s2s4 : yOfB Bg 4 + yOfB Bg 7 + yOfB Bg 2 ≤ yOfB Bg 8 + yOfB Bg 1 + yOfB Bg 3 := by
        dsimp only [Bg, g]; split_ifs with hle
        · exact hle
        · have hsub : B.submatrix (g1 * τ0) (g1 * τ0) = B1.submatrix τ0 τ0 := by
            ext a b; simp [B1, Matrix.submatrix_apply]
          rw [hsub]
          simp only [yOfB_submatrix τ0 hB1.isHermitian, hτ0_act.2.1, hτ0_act.2.2.1, hτ0_act.2.2.2.1,
            hτ0_act.2.2.2.2.1, hτ0_act.2.2.2.2.2.1, hτ0_act.2.2.2.2.2.2]
          linarith
      have hcert := CertF20.f20_region2_certified
        (fun i => by fin_cases i <;> exact yEntry_nonneg Bg _ _)
        (fun i => by fin_cases i <;> exact yEntry_le_one hBg hBg_diag _ _)
        hBg_max hBg_s2s4
        (by rw [hT2_eq]; exact le_of_lt hR1)
        (by rw [hT2_eq]; exact le_of_lt hR3)
        (all_51_bounds_hold hBg hBg_diag)
      linarith

/-- UNIVERSAL `H ≤ F_{20}` THEOREM: for EVERY subgroup `H ≤ F_{20}` (covering ALL of `C_5`, `D_5`,
and `F_{20}` — all 14 irreducible character cases!), EVERY `d : ℕ`, EVERY matrix representation
`ρ : H →* Matrix (Fin d) (Fin d) ℂ`, and EVERY `5 × 5` correlation matrix `B`,
`(immanant H (repChar ρ) B).re ≤ d * (permanent B).re`! -/
theorem subgroup_le_F20_corr (H : Subgroup (Equiv.Perm (Fin 5))) (hH : H ≤ F20Subgroup)
    {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) ℂ)
    {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant H (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  have htri := immanant_re_le_deg_mul_modsum H ρ B
  have hsub_le : ∑ σ : H, ‖∏ i : Fin 5, B i (σ.1 i)‖ ≤ ∑ σ : F20Subgroup, ‖∏ i : Fin 5, B i (σ.1 i)‖ := by
    have h1 : ∑ σ : H, ‖∏ i : Fin 5, B i (σ.1 i)‖ =
        ∑ σ ∈ (Finset.univ : Finset F20Subgroup).filter (fun τ => τ.1 ∈ H), ‖∏ i : Fin 5, B i (σ.1 i)‖ :=
      Finset.sum_nbij (fun σ => ⟨σ.1, hH σ.2⟩)
        (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩)
        (fun _ _ _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h))
        (fun τ hτ => ⟨⟨τ.1, (Finset.mem_filter.mp hτ).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  have hf20 := F20_mod_le_per5 hB hdiag
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

end LiebSubgroup
