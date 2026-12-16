module

public import LiebMasterReductionLean.LowPartition
public import LiebMasterReductionLean.AffineReplacement

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d : ℕ} {H X : Weight d} {M N : Square d} {v z : Fin d → ℂ}

theorem Jet.Valid.add {a b : Jet} {r s : ℝ} (ha : a.Valid r) (hb : b.Valid s) :
    (a.plus b).Valid (r + s) := by
  have hx := ha.2.2
  have hy := hb.2.2
  have ha' : 0 ≤ a.cost - r := sub_nonneg.mpr ha.2.1
  have hb' : 0 ≤ b.cost - s := sub_nonneg.mpr hb.2.1
  have h₁ := mul_nonneg ha.1 hb'
  have h₂ := mul_nonneg hb.1 ha'
  have h₃ : 2 * ‖a.slope‖ * ‖b.slope‖ ≤ a.val * (b.cost - s) + b.val * (a.cost - r) := by
    apply le_of_sq_le_sq _ (add_nonneg h₁ h₂)
    have h₄ := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha.1 ha')
    nlinarith only [h₄, sq_nonneg (a.val * (b.cost - s) - b.val * (a.cost - r))]
  have h₅ := Complex.re_le_norm (a.slope * star b.slope)
  rw [norm_mul, norm_star] at h₅
  refine ⟨add_nonneg ha.1 hb.1, add_le_add ha.2.1 hb.2.1, ?_⟩
  rw [Jet.plus, Jet.cross_norm]
  linarith only [hx, hy, h₃, h₅]

theorem Jet.Valid.scale {a : Jet} {r t : ℝ} (ha : a.Valid r) (ht : 0 ≤ t) :
    (a.times t).Valid (t * r) := by
  refine ⟨mul_nonneg ht ha.1, mul_le_mul_of_nonneg_left ha.2.1 ht, ?_⟩
  rw [Jet.times, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg ht]
  linear_combination mul_le_mul_of_nonneg_left ha.2.2 (sq_nonneg t)

theorem allows_add {A B : Weight d} (h : Allows v H A) (k : Allows v X B) :
    Allows v (H + X) (A + B) := by
  obtain ⟨f, hf, rfl, h₁⟩ := h
  obtain ⟨g, hg, rfl, h₂⟩ := k
  exact ⟨_, hf.add hg, rfl, fun z => (h₁ z).add (h₂ z)⟩

theorem allows_scale {A : Weight d} (h : Allows v H A) {t : ℝ} (ht : 0 ≤ t) :
    Allows v (t • H) (t • A) := by
  obtain ⟨f, hf, rfl, h₁⟩ := h
  exact ⟨_, hf.scale ht, rfl, fun z => (h₁ z).scale ht⟩

theorem adjusted_quad_nn (h : Capped M) (v : Fin d → ℂ) : 0 ≤ quad (adjusted M) v := by
  rw [quad_adjusted h.psd]
  rcases (quad_nn h.psd v).eq_or_lt with hz | hp
  · have hq : quad (M * M) v = 0 := by
      obtain ⟨P, hP⟩ := Trial.of_psd h.psd
      rw [← hP, Trial.T, quad_mat] at hz
      rw [← hP, Trial.T, product_mat, quad_mat]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : P.t i * ‖(P.U.valᴴ *ᵥ v) i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (P.nn j) (sq_nonneg _)).mp hz.symm i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with ht | hu
      · simp [ht]
      · simp [hu]
    rw [← hz, square_mul h.psd, hq]; norm_num
  have hu := h.upper v hp
  rw [loss, div_le_iff₀ hp] at hu
  linarith

theorem trace_adjusted_nn (hp : M.PosSemidef) (hB : Capped N) :
    0 ≤ (M * adjusted N).trace.re := by
  obtain ⟨P, rfl⟩ := Trial.of_psd hp
  rw [Trial.T, trace_dirs]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (P.nn i) (adjusted_quad_nn hB _)

section MixedSites
variable {I : Type} [DecidableEq I] {S : Finset I} {F : I → Weight d}
variable {B : I → Square d} {c : I → ℝ}

def Mixed (F : I → Weight d) (B : I → Square d) (c : I → ℝ) (S : Finset I) : Prop :=
  ∀ i ∈ S, 0 ≤ c i ∧ Cone d (F i) ∧
    (B i = 0 ∨ Capped (B i) ∧ Below (site (B i)) (F i) ∧
      ∃ G, Cone d G ∧ F i = c i • site (B i) + G)

theorem mixed_direction (hm : Mixed F B c S) (v : Fin d → ℂ) :
    ∑ i ∈ S, c i * quad (adjusted (B i)) v * partition F (S.erase i) ^ 2 / partition F S ≤
      price (axis v) (∏ i ∈ S, F i) := by
  have he (i) (hi : i ∈ S) : ∃ R : Weight d, ∃ m : ℝ, Allows v (F i) R ∧
      Mean (R * omitOne F S i) m ∧
      c i * quad (adjusted (B i)) v * partition F (S.erase i) ^ 2 / partition F S ≤ m := by
    obtain ⟨hc, hf, hb⟩ := hm i hi
    rcases hb with h | ⟨h, hbel, G, hG, hEq⟩
    · rw [h, adjusted_zero]
      refine ⟨0, 0, allows_zero hf _, ?_, ?_⟩
      · rw [zero_mul]; exact Mean.const _
      simp [quad]
    have hx : Cone d (omitOne F S i) :=
      Cone.prod _ _ fun j hj => (hm j (Finset.mem_of_mem_erase hj)).2.1
    rcases (expected_nn hx).eq_or_lt with hz | hpos
    · have hz' : partition F (S.erase i) = 0 := hz.symm
      rw [hz']
      refine ⟨0, 0, allows_zero hf _, ?_, ?_⟩
      · rw [zero_mul]; exact Mean.const _
      simp
    have hsite_le : expected (site (B i) * omitOne F S i) ≤ partition F S := by
      have h1 := hbel.test _ hx
      rwa [split F hi] at h1
    have hsite_pos : 0 < expected (site (B i) * omitOne F S i) := by
      have h1 := (affine_grows h).test _ hx
      rw [one_mul] at h1
      exact hpos.trans_le h1
    obtain ⟨m, hm', hv⟩ := claim_bound h hx hsite_pos v
    have hal : Allows v (F i) (c i • claim (B i) v (expected (omitOne F S i) /
        expected (site (B i) * omitOne F S i))) := by
      have h1 : Allows v (site (B i)) (claim (B i) v (expected (omitOne F S i) /
          expected (site (B i) * omitOne F S i))) :=
        ⟨_, beam_from h.psd (sub_nonneg.mpr h.trace) v, rfl, fun z => claim_valid h v z _⟩
      have h2 := allows_add (allows_scale h1 hc) (allows_zero hG v)
      simpa only [← hEq, add_zero] using h2
    refine ⟨_, c i * m, hal, ?_, ?_⟩
    · rw [smul_mul_assoc]
      exact hm'.mul (c i)
    have hq := adjusted_quad_nn h v
    have hdiv : quad (adjusted (B i)) v * partition F (S.erase i) ^ 2 / partition F S ≤
        quad (adjusted (B i)) v * expected (omitOne F S i) ^ 2 /
          expected (site (B i) * omitOne F S i) := by
      change _ ≤ quad (adjusted (B i)) v * partition F (S.erase i) ^ 2 /
        expected (site (B i) * omitOne F S i)
      exact div_le_div_of_nonneg_left (mul_nonneg hq (sq_nonneg _)) hsite_pos hsite_le
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hdiv.trans hv) hc
  choose! R m ha hm' hl using he
  obtain ⟨f, hf, hb, hr⟩ := allows_all ha
  rw [← hb]
  exact (Finset.sum_le_sum hl).trans ((sum_means hm').le hf.mean fun z => (hr z).2.1)

theorem mixed_projection (hm : Mixed F B c S) (hp : M.PosSemidef) :
    ∑ i ∈ S, c i * (M * adjusted (B i)).trace.re * partition F (S.erase i) ^ 2 / partition F S ≤
      price M (∏ i ∈ S, F i) := by
  obtain ⟨P, rfl⟩ := Trial.of_psd hp
  rw [price_sum P (Cone.prod _ _ fun i hi => (hm i hi).2.1)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (mixed_direction hm (vector P i)) (P.nn i))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Trial.T, trace_dirs, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => le_of_eq (by ring)

end MixedSites

theorem site_step_expected (hp : M.PosSemidef) (hd : (N - M).PosSemidef) (h : Cone d H) :
    expected (site M * H) + price (N - M) H = expected (site N * H) := by
  have hN : N.PosSemidef := by
    have he : N = M + (N - M) := (add_sub_cancel M N).symm
    rw [he]
    exact hp.add hd
  rw [site_expected hp h, site_expected hN h, add_assoc, ← price_add hp hd h, add_sub_cancel]

theorem price_of_roots_zero (hp : M.PosSemidef) (Y : Matrix (Fin d) (Fin 0) ℂ) :
    price M (roots Y) = 0 := by
  have hz : roots Y = 1 := by ext; simp [roots]
  rw [hz, ← add_left_cancel_iff (a := expected (1 : Weight d)), ← site_expected hp Cone.one,
    mul_one, add_zero]
  have h1 : expected (site M) = 1 := by
    obtain ⟨P, rfl⟩ := Trial.of_psd hp
    have hm : Mean (fun z => _root_.Lieb.Affine.Q P.t (P.U.valᴴ *ᵥ z)) 1 :=
      rotation (_root_.Lieb.Affine.Q_mean P.t) (_root_.Lieb.Affine.Q_cont P.t) P.U.valᴴ
        (by rw [conjTranspose_conjTranspose]; exact P.U.property.2)
    have he : site P.T = fun z => _root_.Lieb.Affine.Q P.t (P.U.valᴴ *ᵥ z) := by
      funext z
      rw [site, affine, real_trace, Trial.T, quad_mat, _root_.Lieb.Affine.Q,
        _root_.Lieb.Affine.delta]
      have hs : ∑ i, P.t i * (‖(P.U.valᴴ *ᵥ z) i‖ ^ 2 - 1) =
          (∑ i, P.t i * ‖(P.U.valᴴ *ᵥ z) i‖ ^ 2) - ∑ i, P.t i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    rw [he]
    exact hm.value
  rw [h1, show expected (1 : Weight d) = 1 from (Mean.const (1 : ℝ)).value]

theorem normalized_step_expected {m : ℕ} (X : ArrayM d m)
    (hp : 0 < (Xᴴ * X).permanent.re) (hM : M.PosSemidef)
    (hd : ((((Xᴴ * X).permanent.re⁻¹ : ℝ) : ℂ) • Marginal.density X - M).PosSemidef)
    (h : Cone d H) :
    expected (site M * H) +
      price ((((Xᴴ * X).permanent.re⁻¹ : ℝ) : ℂ) • Marginal.density X - M) H ≤
      expected (Fock.normalized X * H) := by
  let D : Square d := (((Xᴴ * X).permanent.re⁻¹ : ℝ) : ℂ) • Marginal.density X
  have hD : D.PosSemidef := (density_psd X).smul (cast_mono (inv_nonneg.mpr hp.le))
  have hX : Cone d (Fock.normalized X) := Cone.scale (inv_nonneg.mpr hp.le) (Cone.atom X)
  rw [site_expected hM h, add_assoc, ← price_add hM hd h, add_sub_cancel]
  induction h with
  | atom Y =>
    rename_i n
    cases n with
    | zero =>
      have hz : roots Y = 1 := by ext; simp [roots]
      rw [price_of_roots_zero hD, add_zero, hz, mul_one,
        show expected (Fock.normalized X) = 1 from (Fock.normalized_mean X hp).value,
        show expected (1 : Weight d) = 1 from (Mean.const (1 : ℝ)).value]
    | succ n =>
      rw [Fock.normalized, smul_mul_assoc, expected_scale ((Cone.atom X).mul (Cone.atom Y)),
        ← div_eq_inv_mul, le_div_iff₀ hp]
      rw [show price D (roots Y) = (Xᴴ * X).permanent.re⁻¹ * (Marginal.density X * Marginal.density Y).trace.re by
        rw [show D = _ from rfl, price_scale (density_psd X) (Cone.atom Y),
          atom_price (density_psd X)]]
      rw [show expected (roots Y) = (Yᴴ * Y).permanent.re from (roots_mean Y).value,
        add_mul, inv_mul_eq_div, div_mul_cancel₀ _ hp.ne', mul_comm _ (Xᴴ * X).permanent.re]
      exact Fock.mean_join X Y
  | @add f g h₁ h₂ ih₁ ih₂ =>
    have hp_add : price D (f + g) = price D f + price D g := by
      have he : ker D * (f + g) = ker D * f + ker D * g := by funext z; simp [mul_add]
      rw [price, he]
      exact ((kernel_mean hD h₁).add (kernel_mean hD h₂)).value
    rw [mul_add, expected_add h₁ h₂, expected_add (hX.mul h₁) (hX.mul h₂), hp_add]
    linarith
  | @scale c f hc h₁ ih =>
    have hp_smul : price D (c • f) = c * price D f := by
      have he : ker D * (c • f) = c • (ker D * f) := by funext z; simp; ring
      rw [price, he]
      exact ((kernel_mean hD h₁).mul c).value
    rw [mul_smul_comm, expected_scale h₁, expected_scale (hX.mul h₁), hp_smul, ← mul_add]
    exact mul_le_mul_of_nonneg_left ih hc

theorem normalized_below {m : ℕ} (X : ArrayM d m)
    (hp : 0 < (Xᴴ * X).permanent.re) (hM : Capped M)
    (hd : ((((Xᴴ * X).permanent.re⁻¹ : ℝ) : ℂ) • Marginal.density X - M).PosSemidef) :
    Below (site M) (Fock.normalized X) := by
  refine ⟨site_cone hM, Cone.scale (inv_nonneg.mpr hp.le) (Cone.atom X), fun H hH => ?_⟩
  exact (le_add_of_nonneg_right (price_nonneg hd hH)).trans
    (normalized_step_expected X hp hM.psd hd hH)

end Low
end Lieb
