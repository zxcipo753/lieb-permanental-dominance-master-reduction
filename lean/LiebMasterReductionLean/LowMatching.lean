module

public import LiebMasterReductionLean.LowKernel
public import LiebMasterReductionLean.SubpackIndex

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d b : ℕ}

def dirW (P : Fin b → Trial d) (i j : Fin b) : ℝ :=
  ∑ k, ∑ l, overlap (P i) (P j) k l * dirKernel ((P i).t k) ((P j).t l)

def kernelK (P : Fin b → Trial d) (i j : Fin b) : ℝ :=
  ∑ k, ∑ l, overlap (P i) (P j) k l * L1 ((P i).t k) ((P j).t l)

theorem dirW_nonneg (P : Fin b → Trial d) (i j : Fin b) : 0 ≤ dirW P i j :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (overlap_nn _ _ _ _) (dirKernel_nonneg ((P i).nn k) ((P j).nn l))

theorem kernelK_eq_add (P : Fin b → Trial d) (i j : Fin b) :
    dirW P i j + dirW P j i = kernelK P i j := by
  unfold dirW kernelK
  rw [Finset.sum_comm (s := Finset.univ) (f := fun k l =>
    overlap (P j) (P i) k l * dirKernel ((P j).t k) ((P i).t l))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [overlap_symm (P j) (P i) l k, L1, mul_add]

theorem kernelK_symm (P : Fin b → Trial d) (i j : Fin b) :
    kernelK P i j = kernelK P j i := by
  rw [← kernelK_eq_add, ← kernelK_eq_add, add_comm]

def phase1W (P : Fin b → Trial d) (N : ℕ) : Dimers.Weights (Fin b) := fun i j =>
  ∑ m ∈ Finset.range N,
    2 * ((capMat (P i) (((m : ℝ) + 1) / (4 * N)) - capMat (P i) ((m : ℝ) / (4 * N))) *
      adjusted (capMat (P j) ((m : ℝ) / (4 * N)))).trace.re

def phase2W (P : Fin b → Trial d) (N : ℕ) : Dimers.Weights (Fin b) := fun i j =>
  (1 - 1 / (N : ℝ)) * (((P i).T - capMat (P i) (1 / 4)) *
    adjusted (capMat (P j) (1 / 4))).trace.re

theorem phase1_bound (P : Fin b → Trial d) (hf : ∀ i, few (P i).t) {N : ℕ} (hN : 0 < N) :
    ∀ S : Finset (Fin b),
      Dimers.Z (phase1W P N) S ≤ partition (fun i => site (capMat (P i) (1 / 4))) S ^ 2 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let stepW : ℕ → Dimers.Weights (Fin b) := fun m i j =>
    2 * ((capMat (P i) (((m : ℝ) + 1) / (4 * N)) - capMat (P i) ((m : ℝ) / (4 * N))) *
      adjusted (capMat (P j) ((m : ℝ) / (4 * N)))).trace.re
  let accW : ℕ → Dimers.Weights (Fin b) := fun n i j =>
    ∑ m ∈ Finset.range n, stepW m i j
  suffices h : ∀ n, n ≤ N → ∀ S : Finset (Fin b),
      Dimers.Z (accW n) S ≤ partition (fun i => site (capMat (P i) ((n : ℝ) / (4 * N)))) S ^ 2 by
    intro S
    have h1 := h N le_rfl S
    have h4 : (N : ℝ) / (4 * N) = 1 / 4 := by field_simp [hNp.ne']
    rw [h4] at h1
    exact h1
  intro n
  induction n with
  | zero =>
    intro _ S
    have hw : accW 0 = 0 := by funext i j; simp [accW]
    have hs : (fun i => site (capMat (P i) ((0 : ℕ) / (4 * (N : ℝ))))) = fun _ => (1 : Weight d) := by
      funext i z
      simp [capMat_zero, site, affine, quad]
    rw [hw, Dimers.Z_zero, hs, partition, Finset.prod_const_one,
      show expected (1 : Weight d) = 1 from (Mean.const (1 : ℝ)).value]
    norm_num
  | succ n ih =>
    intro hn S
    let p : ℝ := (n : ℝ) / (4 * N)
    let q : ℝ := ((n : ℝ) + 1) / (4 * N)
    have hp0 : 0 ≤ p := by positivity
    have hpq : p ≤ q := by dsimp only [p, q]; gcongr; linarith
    have hq1 : q ≤ 1 / 4 := by
      dsimp only [q]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hle : ((n : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hn
      linarith
    have hp1 : p ≤ 1 / 4 := hpq.trans hq1
    have hq0 : 0 ≤ q := hp0.trans hpq
    have hacc : accW (n + 1) = accW n + stepW n := by
      funext i j; simp [accW, Finset.sum_range_succ]
    have hcast : ((n + 1 : ℕ) : ℝ) / (4 * N) = q := by push_cast; rfl
    rw [hacc, hcast]
    refine sweep (B₀ := fun i => capMat (P i) p) (B₁ := fun i => capMat (P i) q)
      (c₀ := fun _ => 1) (c₁ := fun _ => 1) (α := 1)
      (M := fun i => capMat (P i) q - capMat (P i) p)
      (fun i => affine_grows (capped_capMat (P i) (hf i) hp0 hp1))
      (fun i => affine_grows (capped_capMat (P i) (hf i) hq0 hq1))
      (ih (Nat.le_of_succ_le hn)) zero_le_one
      (fun i => capMat_sub_psd (P i) hpq) ?_ ?_ ?_ ?_ ?_ ?_ S
    · intro i H hH
      rw [one_mul]
      exact (site_step_expected (capped_capMat (P i) (hf i) hp0 hp1).psd
        (capMat_sub_psd (P i) hpq) hH).le
    · intro j _
      have hc := capped_capMat (P j) (hf j) hp0 hp1
      refine ⟨zero_le_one, site_cone hc, Or.inr ⟨hc, Below.refl (site_cone hc),
        (0 : ℝ) • (1 : Weight d), Cone.scale le_rfl Cone.one, by funext z; simp⟩⟩
    · intro j _
      have hc := capped_capMat (P j) (hf j) hq0 hq1
      refine ⟨zero_le_one, site_cone hc, Or.inr ⟨hc, Below.refl (site_cone hc),
        (0 : ℝ) • (1 : Weight d), Cone.scale le_rfl Cone.one, by funext z; simp⟩⟩
    · intro i j _
      dsimp only [stepW]
      exact mul_nonneg (by norm_num)
        (trace_adjusted_nn (capMat_sub_psd (P i) hpq) (capped_capMat (P j) (hf j) hp0 hp1))
    · intro i j _
      change 2 * ((capMat (P i) q - capMat (P i) p) * adjusted (capMat (P j) p)).trace.re ≤
        2 * 1 * 1 * ((capMat (P i) q - capMat (P i) p) * adjusted (capMat (P j) p)).trace.re
      linarith
    · intro i j _
      change 2 * ((capMat (P i) q - capMat (P i) p) * adjusted (capMat (P j) p)).trace.re ≤
        2 * 1 * 1 * ((capMat (P i) q - capMat (P i) p) * adjusted (capMat (P j) q)).trace.re
      have htr : ((capMat (P i) q - capMat (P i) p) * adjusted (capMat (P j) p)).trace.re ≤
          ((capMat (P i) q - capMat (P i) p) * adjusted (capMat (P j) q)).trace.re := by
        simp only [capMat]
        rw [mat_sub, adjusted_mat, adjusted_mat, trace_mat_mul, trace_mat_mul]
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        have hdiff : 0 ≤ capVec (P i) q k - capVec (P i) p k :=
          sub_nonneg.mpr (min_le_min_left _ hpq)
        have hT : T (capVec (P j) p l) ≤ T (capVec (P j) q l) :=
          T_mono (min_le_min_left _ hpq) ((min_le_right _ _).trans hq1)
        exact mul_le_mul_of_nonneg_left hT (mul_nonneg (overlap_nn _ _ _ _) hdiff)
      linarith

theorem phase2_bound (X : Lists d 4 b) (hpos : ∀ i : Fin b, 0 < packetP (Xᴴ * X) i)
    (P : Fin b → Trial d)
    (hP : ∀ i, (P i).T = (((packetP (Xᴴ * X) i)⁻¹ : ℝ) : ℂ) • Marginal.density (packet X i))
    (hf : ∀ i, few (P i).t) {N : ℕ} (hN : 0 < N)
    {w1 : Dimers.Weights (Fin b)}
    (hw1 : ∀ S : Finset (Fin b),
      Dimers.Z w1 S ≤ partition (fun i => site (capMat (P i) (1 / 4))) S ^ 2) :
    ∀ S : Finset (Fin b),
      Dimers.Z (w1 + phase2W P N) S ≤ partition (fun i => Fock.normalized (packet X i)) S ^ 2 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hposX (i : Fin b) : 0 < ((packet X i)ᴴ * packet X i).permanent.re := by
    rw [← packet_gram]; exact hpos i
  have hcap (i : Fin b) : Capped (capMat (P i) (1 / 4)) :=
    capped_capMat (P i) (hf i) (by norm_num) le_rfl
  have hdiff_psd (i : Fin b) :
      (((((packet X i)ᴴ * packet X i).permanent.re⁻¹ : ℝ) : ℂ) •
        Marginal.density (packet X i) - capMat (P i) (1 / 4)).PosSemidef := by
    rw [← packet_gram, ← show packetP (Xᴴ * X) i = (block (Xᴴ * X) i i).permanent.re from rfl,
      ← hP i]
    exact full_sub_capMat_psd (P i) (1 / 4)
  have hbel_norm (i : Fin b) : Below (site (capMat (P i) (1 / 4))) (Fock.normalized (packet X i)) :=
    normalized_below (packet X i) (hposX i) (hcap i) (hdiff_psd i)
  let F2 : ℝ → Fin b → Weight d := fun s i =>
    (1 - s) • site (capMat (P i) (1 / 4)) + s • Fock.normalized (packet X i)
  have hF2_bel (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin b) :
      Below (site (capMat (P i) (1 / 4))) (F2 s i) := by
    have h1 := (Below.refl (site_cone (hcap i))).scale (sub_nonneg.mpr hs1)
    have h2 := (hbel_norm i).scale hs0
    have h3 := h1.add h2
    have heq : (1 - s) • site (capMat (P i) (1 / 4)) + s • site (capMat (P i) (1 / 4)) =
        site (capMat (P i) (1 / 4)) := by
      funext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [heq] at h3
  have hF2_grows (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Grows (F2 s) := fun i =>
    (affine_grows (hcap i)).trans (hF2_bel s hs0 hs1 i)
  have hF2_mix (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Mixed (F2 s) (fun i => capMat (P i) (1 / 4)) (fun _ => 1 - s) Finset.univ := by
    intro j _
    refine ⟨sub_nonneg.mpr hs1, (hF2_bel s hs0 hs1 j).high,
      Or.inr ⟨hcap j, hF2_bel s hs0 hs1 j, s • Fock.normalized (packet X j),
        Cone.scale hs0 (hbel_norm j).high, rfl⟩⟩
  let stepW : ℕ → Dimers.Weights (Fin b) := fun m i j =>
    2 * (((m : ℝ) + 1) / N - (m : ℝ) / N) * (1 - ((m : ℝ) + 1) / N) *
      (((P i).T - capMat (P i) (1 / 4)) * adjusted (capMat (P j) (1 / 4))).trace.re
  let accW : ℕ → Dimers.Weights (Fin b) := fun n i j =>
    w1 i j + ∑ m ∈ Finset.range n, stepW m i j
  suffices h : ∀ n, n ≤ N → ∀ S : Finset (Fin b),
      Dimers.Z (accW n) S ≤ partition (F2 ((n : ℝ) / N)) S ^ 2 by
    intro S
    have h1 := h N le_rfl S
    have hN1 : (N : ℝ) / N = 1 := div_self hNp.ne'
    have hF1 : F2 1 = fun i => Fock.normalized (packet X i) := by
      funext i z; simp [F2]
    have hw : accW N = w1 + phase2W P N := by
      funext i j
      simp only [accW, stepW, phase2W, Pi.add_apply, ← Finset.sum_mul, phase2_sum hN]
    rwa [hN1, hF1, hw] at h1
  intro n
  induction n with
  | zero =>
    intro _ S
    have hw : accW 0 = w1 := by funext i j; simp [accW]
    have hF0 : F2 ((0 : ℕ) / (N : ℝ)) = fun i => site (capMat (P i) (1 / 4)) := by
      funext i z; simp [F2]
    rw [hw, hF0]
    exact hw1 S
  | succ n ih =>
    intro hn S
    let p : ℝ := (n : ℝ) / N
    let q : ℝ := ((n : ℝ) + 1) / N
    have hp0 : 0 ≤ p := by positivity
    have hpq : p ≤ q := by dsimp only [p, q]; gcongr; linarith
    have hq1 : q ≤ 1 := by
      dsimp only [q]
      rw [div_le_one hNp]
      exact_mod_cast hn
    have hp1 : p ≤ 1 := hpq.trans hq1
    have hq0 : 0 ≤ q := hp0.trans hpq
    have hacc : accW (n + 1) = accW n + stepW n := by
      funext i j; simp only [accW, Pi.add_apply, Finset.sum_range_succ]; ring
    have hcast : ((n + 1 : ℕ) : ℝ) / N = q := by push_cast; rfl
    rw [hacc, hcast]
    refine sweep (B₀ := fun i => capMat (P i) (1 / 4)) (B₁ := fun i => capMat (P i) (1 / 4))
      (c₀ := fun _ => 1 - p) (c₁ := fun _ => 1 - q) (α := q - p)
      (M := fun i => (P i).T - capMat (P i) (1 / 4))
      (hF2_grows p hp0 hp1) (hF2_grows q hq0 hq1) (ih (Nat.le_of_succ_le hn))
      (sub_nonneg.mpr hpq) (fun i => full_sub_capMat_psd (P i) (1 / 4)) ?_
      (hF2_mix p hp0 hp1) (hF2_mix q hq0 hq1) ?_ ?_ ?_ S
    · intro i H hH
      have hst := normalized_step_expected (packet X i) (hposX i) (hcap i).psd (hdiff_psd i) hH
      rw [← packet_gram, ← show packetP (Xᴴ * X) i = (block (Xᴴ * X) i i).permanent.re from rfl,
        ← hP i] at hst
      have h1 : expected (F2 p i * H) =
          (1 - p) * expected (site (capMat (P i) (1 / 4)) * H) +
            p * expected (Fock.normalized (packet X i) * H) := by
        dsimp only [F2]
        rw [add_mul, smul_mul_assoc, smul_mul_assoc,
          expected_add (Cone.scale (sub_nonneg.mpr hp1) ((site_cone (hcap i)).mul hH))
            (Cone.scale hp0 ((hbel_norm i).high.mul hH)),
          expected_scale ((site_cone (hcap i)).mul hH),
          expected_scale ((hbel_norm i).high.mul hH)]
      have h2 : expected (F2 q i * H) =
          (1 - q) * expected (site (capMat (P i) (1 / 4)) * H) +
            q * expected (Fock.normalized (packet X i) * H) := by
        dsimp only [F2]
        rw [add_mul, smul_mul_assoc, smul_mul_assoc,
          expected_add (Cone.scale (sub_nonneg.mpr hq1) ((site_cone (hcap i)).mul hH))
            (Cone.scale hq0 ((hbel_norm i).high.mul hH)),
          expected_scale ((site_cone (hcap i)).mul hH),
          expected_scale ((hbel_norm i).high.mul hH)]
      rw [h1, h2]
      nlinarith
    · intro i j _
      change 0 ≤ 2 * (q - p) * (1 - q) *
        (((P i).T - capMat (P i) (1 / 4)) * adjusted (capMat (P j) (1 / 4))).trace.re
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hpq))
        (sub_nonneg.mpr hq1))
        (trace_adjusted_nn (full_sub_capMat_psd (P i) (1 / 4)) (hcap j))
    · intro i j _
      change 2 * (q - p) * (1 - q) *
          (((P i).T - capMat (P i) (1 / 4)) * adjusted (capMat (P j) (1 / 4))).trace.re ≤
        2 * (q - p) * (1 - p) *
          (((P i).T - capMat (P i) (1 / 4)) * adjusted (capMat (P j) (1 / 4))).trace.re
      have htr := trace_adjusted_nn (full_sub_capMat_psd (P i) (1 / 4)) (hcap j)
      have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) htr
    · intro i j _
      change 2 * (q - p) * (1 - q) *
          (((P i).T - capMat (P i) (1 / 4)) * adjusted (capMat (P j) (1 / 4))).trace.re ≤
        2 * (q - p) * (1 - q) *
          (((P i).T - capMat (P i) (1 / 4)) * adjusted (capMat (P j) (1 / 4))).trace.re
      exact le_rfl

theorem partition_normalized (X : Lists d 4 b)
    (S : Finset (Fin b)) :
    partition (fun i => Fock.normalized (packet X i)) S =
      packetValue (Xᴴ * X) S / ∏ i ∈ S, packetP (Xᴴ * X) i := by
  let Y : Matrix (Fin d) (Fin (S.card * 4)) ℂ :=
    (Subpack.slice X S).submatrix id finProdFinEquiv.symm
  have hY : roots Y = roots (Subpack.slice X S) := by
    funext z
    unfold roots
    exact finProdFinEquiv.symm.prod_comp (fun p => ‖proj (fun k => Subpack.slice X S k p) z‖ ^ 2)
  have hprod : (∏ i ∈ S, Fock.normalized (packet X i)) =
      (∏ i ∈ S, (packetP (Xᴴ * X) i)⁻¹) • roots Y := by
    rw [hY]
    funext z
    rw [Finset.prod_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Fock.normalized, Pi.smul_apply, smul_eq_mul, ← packet_gram,
      Finset.prod_mul_distrib]
    congr 1
    change (∏ i ∈ S, ∏ r : Fin 4, ‖proj (fun k => X k (i, r)) z‖ ^ 2) =
      ∏ p : Fin S.card × Fin 4, ‖proj (fun k => X k (Subpack.put S p.1, p.2)) z‖ ^ 2
    rw [Fintype.prod_prod_type, Finset.prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl),
      ← Equiv.prod_comp (Subpack.idx S) (fun i : ↥S => ∏ r : Fin 4, ‖proj (fun k => X k (i.val, r)) z‖ ^ 2)]
    rfl
  rw [partition, hprod, expected_scale (Cone.atom Y), hY,
    show expected (roots (Subpack.slice X S)) = ((Subpack.slice X S)ᴴ * Subpack.slice X S).permanent.re
      from (roots_mean (Subpack.slice X S)).value,
    Subpack.gram, Subpack.value_sub, Finset.prod_inv_distrib, div_eq_inv_mul]

/-- The matching lower bound (aA.4) on every packet subset S, using the
symmetrized activity kernel K_{ij}/2 for Dimers.Z. -/
theorem matching_bound (X : Lists d 4 b) (hpos : ∀ i : Fin b, 0 < packetP (Xᴴ * X) i)
    (P : Fin b → Trial d)
    (hP : ∀ i, (P i).T = (((packetP (Xᴴ * X) i)⁻¹ : ℝ) : ℂ) • Marginal.density (packet X i))
    (hf : ∀ i, few (P i).t) (S : Finset (Fin b)) :
    Dimers.Z (fun i j => kernelK P i j / 2) S ≤
      (packetValue (Xᴴ * X) S / ∏ i ∈ S, packetP (Xᴴ * X) i) ^ 2 := by
  rw [← partition_normalized X S]
  have hsym : Dimers.Z (fun i j => kernelK P i j / 2) S = Dimers.Z (dirW P) S := by
    refine Dimers.Z_symm (fun i j _ => ?_) S
    rw [kernelK_symm P j i, add_halves, kernelK_eq_add]
  rw [hsym]
  let cErr : Dimers.Weights (Fin b) := fun i j =>
    (d : ℝ) / 8 +
      (((P i).T - capMat (P i) (1 / 4)) * adjusted (capMat (P j) (1 / 4))).trace.re
  let wLo : ℕ → Dimers.Weights (Fin b) := fun n i j =>
    max 0 (dirW P i j - cErr i j / ((n + 1 : ℕ) : ℝ))
  have htend : Tendsto (fun n => Dimers.Z (wLo n) S) atTop (nhds (Dimers.Z (dirW P) S)) := by
    refine ((Dimers.Z_cont S).continuousAt.tendsto).comp ?_
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have h0 : Tendsto (fun n : ℕ => cErr i j / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 : Tendsto (fun n : ℕ => max 0 (dirW P i j - cErr i j / ((n + 1 : ℕ) : ℝ)))
        atTop (nhds (max 0 (dirW P i j - 0))) :=
      tendsto_const_nhds.max (tendsto_const_nhds.sub h0)
    simpa only [sub_zero, max_eq_right (dirW_nonneg P i j)] using h1
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have h1 := phase1_bound P hf hN
  have h2 := phase2_bound X hpos P hP hf hN h1 S
  refine le_trans ?_ h2
  refine Dimers.Z_mono (fun _ _ _ => le_max_left _ _) (fun i j _ => ?_) S
  set w1_ij : ℝ := ∑ m ∈ Finset.range N,
    2 * ((capMat (P i) (((m : ℝ) + 1) / (4 * N)) - capMat (P i) ((m : ℝ) / (4 * N))) *
      adjusted (capMat (P j) ((m : ℝ) / (4 * N)))).trace.re
  set tr2 : ℝ := (((P i).T - capMat (P i) (1 / 4)) *
    adjusted (capMat (P j) (1 / 4))).trace.re
  have hw1_nn : 0 ≤ w1_ij := Finset.sum_nonneg fun m hm => by
    have hmN : m + 1 ≤ N := Finset.mem_range.mp hm
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hp0 : 0 ≤ (m : ℝ) / (4 * N) := by positivity
    have hpq : (m : ℝ) / (4 * N) ≤ ((m : ℝ) + 1) / (4 * N) := by gcongr; linarith
    have hp1 : (m : ℝ) / (4 * N) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hmN)
      linarith
    exact mul_nonneg (by norm_num)
      (trace_adjusted_nn (capMat_sub_psd (P i) hpq) (capped_capMat (P j) (hf j) hp0 hp1))
  have htr2_nn : 0 ≤ tr2 :=
    trace_adjusted_nn (full_sub_capMat_psd (P i) (1 / 4))
      (capped_capMat (P j) (hf j) (by norm_num) le_rfl)
  have h1mN : 0 ≤ 1 - 1 / (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hdiv : 1 / (N : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hN1
    linarith
  apply max_le (add_nonneg hw1_nn (mul_nonneg h1mN htr2_nn))
  have hw1_ge :
      (∑ k, ∑ l, overlap (P i) (P j) k l * (2 * F1 ((P i).t k) ((P j).t l) (1 / 4))) -
        (d : ℝ) / (8 * (N : ℝ)) ≤ w1_ij := by
    have hexp : w1_ij = ∑ k, ∑ l, overlap (P i) (P j) k l *
        ∑ m ∈ Finset.range N,
          2 * (min ((P i).t k) (((m : ℝ) + 1) / (4 * N)) -
            min ((P i).t k) ((m : ℝ) / (4 * N))) *
          T (min ((P j).t l) ((m : ℝ) / (4 * N))) := by
      dsimp only [w1_ij]
      have hterm (m : ℕ) :
          2 * ((capMat (P i) (((m : ℝ) + 1) / (4 * N)) - capMat (P i) ((m : ℝ) / (4 * N))) *
            adjusted (capMat (P j) ((m : ℝ) / (4 * N)))).trace.re =
          ∑ k, ∑ l, overlap (P i) (P j) k l *
            (2 * (min ((P i).t k) (((m : ℝ) + 1) / (4 * N)) -
              min ((P i).t k) ((m : ℝ) / (4 * N))) *
            T (min ((P j).t l) ((m : ℝ) / (4 * N)))) := by
        simp only [capMat]
        rw [mat_sub, adjusted_mat, trace_mat_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [capVec, T]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
    rw [hexp]
    have hsum :
        ∑ k, ∑ l, overlap (P i) (P j) k l *
          (2 * F1 ((P i).t k) ((P j).t l) (1 / 4) - 1 / (8 * (N : ℝ))) ≤
        ∑ k, ∑ l, overlap (P i) (P j) k l *
          ∑ m ∈ Finset.range N,
            2 * (min ((P i).t k) (((m : ℝ) + 1) / (4 * N)) -
              min ((P i).t k) ((m : ℝ) / (4 * N))) *
            T (min ((P j).t l) ((m : ℝ) / (4 * N))) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (F1_riemann ((P i).nn k) ((P j).nn l) hN)
          (overlap_nn _ _ _ _)
    have hsplit :
        ∑ k, ∑ l, overlap (P i) (P j) k l *
          (2 * F1 ((P i).t k) ((P j).t l) (1 / 4) - 1 / (8 * (N : ℝ))) =
        (∑ k, ∑ l, overlap (P i) (P j) k l * (2 * F1 ((P i).t k) ((P j).t l) (1 / 4))) -
          (d : ℝ) / (8 * (N : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      have h1 : ∀ k, ∑ l, overlap (P i) (P j) k l * (1 / (8 * (N : ℝ))) = 1 / (8 * (N : ℝ)) := by
        intro k
        rw [← Finset.sum_mul, overlap_row_sum, one_mul]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rwa [← hsplit]
  have htr2_eq :
      tr2 = ∑ k, ∑ l, overlap (P i) (P j) k l *
        (max ((P i).t k - 1 / 4) 0 * T (min ((P j).t l) (1 / 4))) := by
    dsimp only [tr2]
    simp only [Trial.T, capMat]
    rw [mat_sub, adjusted_mat, trace_mat_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hmax : (P i).t k - capVec (P i) (1 / 4) k = max ((P i).t k - 1 / 4) 0 := by
      dsimp only [capVec]
      rcases le_or_gt ((P i).t k) (1 / 4) with h | h
      · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
      · rw [min_eq_right h.le, max_eq_left (by linarith)]
    rw [hmax]
    dsimp only [capVec, T]
    ring
  have hdir_eq :
      dirW P i j =
        (∑ k, ∑ l, overlap (P i) (P j) k l * (2 * F1 ((P i).t k) ((P j).t l) (1 / 4))) + tr2 := by
    rw [dirW, htr2_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dirKernel, mul_add]
  have hcErr : cErr i j / (N : ℝ) = (d : ℝ) / (8 * (N : ℝ)) + tr2 / (N : ℝ) := by
    dsimp only [cErr, tr2]; ring
  rw [hcErr, hdir_eq]
  have h2eq : (1 - 1 / (N : ℝ)) * tr2 = tr2 - tr2 / (N : ℝ) := by ring
  change _ ≤ w1_ij + (1 - 1 / (N : ℝ)) * tr2
  linarith

end Low
end Lieb
