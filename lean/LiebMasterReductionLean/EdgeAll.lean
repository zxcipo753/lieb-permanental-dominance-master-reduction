module

public import LiebMasterReductionLean.EdgeCoverRoot
public import LiebMasterReductionLean.SquareComparison
public import LiebMasterReductionLean.SupportedExclusion

/-!
# Unconditional proof of Lemma 6.1 (`TwoEnds.EdgeEntropy`) and Proposition 6.2 (`square_exterior`)

Assembles `EdgeEntropyRow.edge_entropy_of_scalar`, the exterior cases (`2*h ≤ p`,
`p < 1/16`, symmetry `p ↔ q`), and the kernel-checked 4D cover `EdgeCoverRoot.initEdgeBox_sound`
to prove `TwoEnds.edge_entropy`, `square_exterior_unconditional`, and
`Components.exclude_supported_unconditional`.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace EdgeCert

private lemma edgeSavingVal_nonneg {p q h δ z : ℝ}
    (hp1 : p < 1) (_hq1 : q < 1) (hh0 : 0 < h) (hhp : h ≤ p) (hhq : h ≤ q)
    (hδ0 : 0 ≤ δ) (hz0 : 0 ≤ z) (hzh : z ≤ h) (h1pδ : 0 ≤ 1 - p - δ) (h1qδ : 0 ≤ 1 - q - δ) :
    0 ≤ TwoEnds.edgeSavingVal p q h δ z := by
  have hhz : 0 ≤ h - z := by linarith
  have h1p : 0 ≤ 1 - p := by linarith
  have hph : 0 ≤ p - h := by linarith
  have hqh : 0 ≤ q - h := by linarith
  unfold TwoEnds.edgeSavingVal
  have h0 := TwoEnds.divPlus_nonneg hz0 hhz hh0.le hqh
  split_ifs
  · have h1 := TwoEnds.divPlus_nonneg hhz h1pδ hh0.le h1p
    have h2 := TwoEnds.divPlus_nonneg hδ0 h1qδ h1p hph
    have h3 := TwoEnds.divPlus_nonneg hhz h1pδ hph h1p
    linarith
  · linarith

private lemma scalar_ordered {p q h w δ z : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hpq : p ≤ q)
    (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh0 : 0 < h) (h2hw : 2 * h ≤ w) (hhp : h ≤ p) (hhq : h ≤ q)
    (hδ0 : 0 ≤ δ) (hz0 : 0 ≤ z) (hzeq : z = w ^ 2 * δ) (hzδ : z ≤ δ) (hzh : z ≤ h) (hz3 : z ≤ 1 / 3)
    (h1pδ : 0 ≤ 1 - p - δ) (h1qδ : 0 ≤ 1 - q - δ) (hpqδ : 0 ≤ p + q - 1 + δ - 2 * h + z)
    (hmin : min (2 * h) (1 / 3) ≤ p + q - 2 * h)
    (h2h_pq : 2 * h ≤ 1 + p - q) (h2h_pz : 2 * h - p ≤ z) :
    ScalarGoal p q h δ z := by
  have hrhs_nn : 0 ≤ (TwoEnds.edgeSavingVal p q h δ z + TwoEnds.edgeSavingVal q p h δ z) / (6 * h) :=
    div_nonneg
      (add_nonneg
        (edgeSavingVal_nonneg hp1 hq1 hh0 hhp hhq hδ0 hz0 hzh h1pδ h1qδ)
        (edgeSavingVal_nonneg hq1 hp1 hh0 hhq hhp hδ0 hz0 hzh h1qδ h1pδ))
      (by linarith)
  rcases le_or_gt (2 * h) p with hsmall | hbig
  · -- Case 1: `2 * h ≤ p ≤ q`, so both shares `h / p ≤ 1/2` and `h / q ≤ 1/2`.
    refine ⟨1, Or.inl rfl, fun xi xj hxi hxj => ?_⟩
    have hsp0 : 0 < h / p := div_pos hh0 hp0
    have hsp1 : h / p ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
    have hsq0 : 0 < h / q := div_pos hh0 hq0
    have hsq1 : h / q ≤ 1 / 2 := (div_le_iff₀ hq0).mpr (by linarith)
    have hgp := gScore_le_Ffn_of_small_share hp0 hp1 hsp0 hsp1 hxi
    have hgq := gScore_le_Ffn_of_small_share hq0 hq1 hsq0 hsq1 hxj
    have hpen0 : (1 - (1 : ℝ)) * log ((h / p) * (h / q)) = 0 := by ring
    have hpen1 : 2 * ((1 : ℝ) * log 1 - 1 + 1) = 0 := by simp
    linarith
  · rcases lt_or_ge p (1 / 16) with hp_tiny | hp_ge
    · -- Case 2: `p < 1/16` and `p < 2 * h`; then `2 * h < 1/8 < 1/3`, so `4 * h ≤ p + q < 2 * h + q`, hence `h / q ≤ 1/2`.
      refine ⟨1, Or.inl rfl, fun xi xj hxi hxj => ?_⟩
      have hsp0 : 0 < h / p := div_pos hh0 hp0
      have hsp1 : h / p ≤ 1 := (div_le_one hp0).mpr hhp
      have hgp : gScore 1 p xi ≤ TwoEnds.Ffn p (h / p) :=
        (gScore_le_zero_of_le_inv16 hp0 hp_tiny.le hxi).trans (Ffn_nonneg hp0 hp1 hsp0 hsp1)
      have h2h_lt : 2 * h ≤ 1 / 3 := by linarith
      have h4h : 4 * h ≤ p + q := by rw [min_eq_left h2h_lt] at hmin; linarith
      have hsq0 : 0 < h / q := div_pos hh0 hq0
      have hsq1 : h / q ≤ 1 / 2 := (div_le_iff₀ hq0).mpr (by linarith)
      have hgq := gScore_le_Ffn_of_small_share hq0 hq1 hsq0 hsq1 hxj
      have hpen0 : (1 - (1 : ℝ)) * log ((h / p) * (h / q)) = 0 := by ring
      have hpen1 : 2 * ((1 : ℝ) * log 1 - 1 + 1) = 0 := by simp
      linarith
    · -- Case 3: interior domain `1/16 ≤ p ≤ q < 1`, `p < 2 * h` covered by `initEdgeBox_sound`.
      have hfeas : EdgeFeas p q h w δ z :=
        ⟨hp_ge, hp1, hpq, hq1, hw0, hw1, hh0, hbig, h2hw, hhp, hhq, hδ0, hz0, hzeq, hzδ, hzh,
         hz3, h1pδ, h1qδ, hpqδ, hmin, h2h_pq, h2h_pz⟩
      have hin : InBox initEdgeBox p q h z := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [initEdgeBox] <;> norm_num <;> linarith
      exact initEdgeBox_sound p q h w δ z hfeas hin

theorem scalar_all (p q h w δ z : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh0 : 0 < h) (h2hw : 2 * h ≤ w) (hhp : h ≤ p) (hhq : h ≤ q)
    (hδ0 : 0 ≤ δ) (hz0 : 0 ≤ z) (hzeq : z = w ^ 2 * δ) (hzδ : z ≤ δ) (hzh : z ≤ h) (hz3 : z ≤ 1 / 3)
    (h1pδ : 0 ≤ 1 - p - δ) (h1qδ : 0 ≤ 1 - q - δ) (hpqδ : 0 ≤ p + q - 1 + δ - 2 * h + z)
    (hmin : min (2 * h) (1 / 3) ≤ p + q - 2 * h)
    (h2h_pq : 2 * h ≤ 1 + p - q) (h2h_pz : 2 * h - p ≤ z) :
    ScalarGoal p q h δ z := by
  rcases le_total p q with hpq | hqp
  · exact scalar_ordered hp0 hp1 hq0 hq1 hpq hw0 hw1 hh0 h2hw hhp hhq hδ0 hz0 hzeq hzδ hzh hz3
      h1pδ h1qδ hpqδ hmin h2h_pq h2h_pz
  · have h2h_qz : 2 * h - q ≤ z := by linarith
    have h2h_qp : 2 * h ≤ 1 + q - p := by linarith
    have hmin' : min (2 * h) (1 / 3) ≤ q + p - 2 * h := by linarith
    have hpqδ' : 0 ≤ q + p - 1 + δ - 2 * h + z := by linarith
    obtain ⟨l, hl, hgoal⟩ :=
      scalar_ordered hq0 hq1 hp0 hp1 hqp hw0 hw1 hh0 h2hw hhq hhp hδ0 hz0 hzeq hzδ hzh hz3
        h1qδ h1pδ hpqδ' hmin' h2h_qp h2h_qz
    refine ⟨l, hl, fun xi xj hxi hxj => ?_⟩
    have hsw := hgoal xj xi hxj hxi
    have hmul : (h / p) * (h / q) = (h / q) * (h / p) := mul_comm _ _
    rw [hmul, add_comm (TwoEnds.edgeSavingVal p q h δ z)]
    linarith

end EdgeCert

/-- Unconditional proof of Lemma 6.1 (`TwoEnds.EdgeEntropy`). -/
theorem TwoEnds.edge_entropy : TwoEnds.EdgeEntropy := by
  refine TwoEnds.edge_entropy_of_scalar fun p q h w δ z hp0 hp1 hq0 hq1 hw0 hw1 hh0 h2hw hhp hhq
      hδ0 hz0 hzeq hzδ hzh hz3 h1pδ h1qδ hpqδ hmin h2h_pq h2h_pz => ?_
  obtain ⟨l, hl, hgoal⟩ := EdgeCert.scalar_all p q h w δ z hp0 hp1 hq0 hq1 hw0 hw1 hh0 h2hw hhp hhq
    hδ0 hz0 hzeq hzδ hzh hz3 h1pδ h1qδ hpqδ hmin h2h_pq h2h_pz
  exact ⟨l, hl, fun xi xj hxi hxj => by simpa [EdgeCert.gScore] using hgoal xi xj hxi hxj⟩

/-- Unconditional proof of Proposition 6.2 (Chollet square inequality and `a ≥ 2` determinant modulus dominance). -/
theorem square_exterior_proved :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (C : Matrix I I ℂ),
      C.PosSemidef → (C ⊙ Cᵀ).permanent ≤ C.permanent ^ 2) ∧
    (∀ a b : ℕ, 2 ≤ a → ∀ A : Pack a b, A.PosSemidef →
      ((modulus (prices A det)).permanent : ℂ) ≤ A.permanent) :=
  square_exterior TwoEnds.edge_entropy

/-- Unconditional `Components.exclude_supported` for all block sizes `a ∈ {2, 3, 4}`. -/
theorem Components.exclude_supported_proved
    {a b : ℕ} [NeZero a] {J : Type} [Fintype J] [DecidableEq J] [NeZero b]
    {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)
    {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)
    (hb : SignedBlocks) (hm : Reduction.Minimal H) (hb' : 2 ≤ b)
    (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (ht : SignCode.Movers c.top) (ha : a = 2 ∨ a = 3 ∨ a = 4) : False :=
  c.exclude_supported h hb hm hb' hs he ht ha TwoEnds.edge_entropy

end Lieb
