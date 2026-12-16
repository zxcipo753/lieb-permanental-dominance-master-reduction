module

public import LiebMasterReductionLean.EdgeArrowBound

/-!
# Random-order revelation predictor and conditional edge savings (Lemma 6.1)

Formalizes the positive relative-entropy gain `divPlus`, its variational witness
and four monotonicities, the random-order Gibbs revelation inequality, and the
four pairwise-disjoint history tilts proving `6 * ∑ D_i ≥ ∑_{i ≠ j} S_{ij}`.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace TwoEnds

section DivPlus

/-- Positive relative-entropy gain `D_+(x, y | a, b)` from tilting two reference masses `(a, b)`. -/
def divPlus (x y a b : ℝ) : ℝ :=
  if x ≤ 0 ∨ a ≤ 0 ∨ x * b ≤ y * a then 0
  else x * log (x * (a + b) / (a * (x + y))) + y * log (y * (a + b) / (b * (x + y)))

lemma divPlus_nonneg {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    0 ≤ divPlus x y a b := by
  unfold divPlus
  split_ifs with h
  · exact le_rfl
  · push Not at h
    obtain ⟨hx_pos, ha_pos, hstrict⟩ := h
    have hb_pos : 0 < b := by nlinarith
    have hxy : 0 < x + y := by linarith
    have hab : 0 < a + b := by linarith
    rcases hy.eq_or_lt with rfl | hy_pos
    · simp only [zero_mul, add_zero]
      have hratio : 1 ≤ x * (a + b) / (a * x) := by
        rw [one_le_div (mul_pos ha_pos hx_pos)]; nlinarith
      exact mul_nonneg hx_pos.le (Real.log_nonneg hratio)
    · have h1 : x * log (a * (x + y) / (x * (a + b))) ≤ x * (a * (x + y) / (x * (a + b)) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hx_pos.le
      have h2 : y * log (b * (x + y) / (y * (a + b))) ≤ y * (b * (x + y) / (y * (a + b)) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hy_pos.le
      have hsum : x * (a * (x + y) / (x * (a + b)) - 1) + y * (b * (x + y) / (y * (a + b)) - 1) = 0 := by
        field_simp [hx_pos.ne', hy_pos.ne', hab.ne']; ring
      have hinv1 : log (a * (x + y) / (x * (a + b))) = -log (x * (a + b) / (a * (x + y))) := by
        rw [← Real.log_inv, inv_div]
      have hinv2 : log (b * (x + y) / (y * (a + b))) = -log (y * (a + b) / (b * (x + y))) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv1] at h1
      rw [hinv2] at h2
      linarith

/-- Optimal tilt multipliers `(px, py)` attaining `divPlus x y a b`. -/
def tiltPx (x y a b : ℝ) : ℝ :=
  if x ≤ 0 ∨ a ≤ 0 ∨ x * b ≤ y * a then 1 else x * (a + b) / (a * (x + y))

def tiltPy (x y a b : ℝ) : ℝ :=
  if x ≤ 0 ∨ a ≤ 0 ∨ x * b ≤ y * a then 1 else y * (a + b) / (b * (x + y))

lemma tilt_spec {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    1 ≤ tiltPx x y a b ∧ 0 ≤ tiltPy x y a b ∧ tiltPy x y a b ≤ 1 ∧
    (0 < y → 0 < tiltPy x y a b) ∧
    tiltPx x y a b * a + tiltPy x y a b * b = a + b ∧
    x * log (tiltPx x y a b) + y * log (tiltPy x y a b) = divPlus x y a b := by
  unfold tiltPx tiltPy divPlus
  split_ifs with h
  · refine ⟨le_rfl, zero_le_one, le_rfl, fun _ => zero_lt_one, by ring, by simp⟩
  · push Not at h
    obtain ⟨hx_pos, ha_pos, hstrict⟩ := h
    have hb_pos : 0 < b := by nlinarith
    have hxy : 0 < x + y := by linarith
    have hab : 0 < a + b := by linarith
    refine ⟨?_, by positivity, ?_, fun hy_pos => by positivity, ?_, rfl⟩
    · rw [one_le_div (mul_pos ha_pos hxy)]; nlinarith
    · rw [div_le_one (mul_pos hb_pos hxy)]; nlinarith
    · field_simp [ha_pos.ne', hb_pos.ne', hxy.ne']

lemma divPlus_ge_any {x y a b px py : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 ≤ b)
    (hpx : 1 ≤ px) (hpy : 0 ≤ py) (hpy_le : py ≤ 1)
    (hpy_pos : 0 < y → 0 < py)
    (hsum : px * a + py * b ≤ a + b) :
    x * log px + y * log py ≤ divPlus x y a b := by
  have hpx_pos : 0 < px := by linarith
  unfold divPlus
  split_ifs with h
  · rcases h with hx0 | ha0 | hle
    · have hx_eq : x = 0 := le_antisymm hx0 hx
      rw [hx_eq, zero_mul, zero_add]
      rcases hy.eq_or_lt with rfl | hy'
      · simp
      · exact mul_nonpos_of_nonneg_of_nonpos hy'.le (Real.log_nonpos (hpy_pos hy').le hpy_le)
    · linarith
    · rcases hx.eq_or_lt with rfl | hx_pos
      · rcases hy.eq_or_lt with rfl | hy'
        · simp
        · simp only [zero_mul, zero_add]
          exact mul_nonpos_of_nonneg_of_nonpos hy'.le (Real.log_nonpos (hpy_pos hy').le hpy_le)
      · rcases hy.eq_or_lt with rfl | hy_pos
        · simp only [zero_mul, add_zero] at hle ⊢
          have hb0 : b = 0 := by nlinarith
          rw [hb0, mul_zero, add_zero] at hsum
          have hpx1 : px = 1 := le_antisymm (by nlinarith) hpx
          rw [hpx1, Real.log_one, mul_zero]
        · have h1 : x * log px ≤ x * (px - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpx_pos) hx_pos.le
          have h2 : y * log py ≤ y * (py - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hpy_pos hy_pos)) hy_pos.le
          have h3 : a * (x * (px - 1) + y * (py - 1)) ≤ 0 := by nlinarith
          have h4 : x * (px - 1) + y * (py - 1) ≤ 0 := by nlinarith
          linarith
  · push Not at h
    obtain ⟨hx_pos, _, hstrict⟩ := h
    have hb_pos : 0 < b := by nlinarith
    have hxy : 0 < x + y := by linarith
    have hab : 0 < a + b := by linarith
    let px' := x * (a + b) / (a * (x + y))
    let py' := y * (a + b) / (b * (x + y))
    have hpx'_pos : 0 < px' := by positivity
    rcases hy.eq_or_lt with rfl | hy_pos
    · simp only [zero_mul, add_zero]
      have hpx_le : px ≤ x * (a + b) / (a * x) := by
        rw [le_div_iff₀ (mul_pos ha hx_pos)]
        nlinarith [mul_nonneg hpy hb_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpx_pos hpx_le) hx_pos.le
    · have hpy'_pos : 0 < py' := by positivity
      have h1 : x * log (px / px') ≤ x * (px / px' - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpx_pos hpx'_pos)) hx_pos.le
      have h2 : y * log (py / py') ≤ y * (py / py' - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hpy_pos hy_pos) hpy'_pos)) hy_pos.le
      have hlin : x * (px / px' - 1) + y * (py / py' - 1) ≤ 0 := by
        have heq : x * (px / px' - 1) + y * (py / py' - 1) =
            ((px * a + py * b) - (a + b)) * (x + y) / (a + b) := by
          dsimp only [px', py']
          field_simp [hx_pos.ne', hy_pos.ne', ha.ne', hb_pos.ne', hab.ne', hxy.ne']
          ring
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hxy.le) hab.le
      rw [Real.log_div hpx_pos.ne' hpx'_pos.ne'] at h1
      rw [Real.log_div (hpy_pos hy_pos).ne' hpy'_pos.ne'] at h2
      linarith

lemma divPlus_mono_x {x x' y a b : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x')
    (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    divPlus x y a b ≤ divPlus x' y a b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [divPlus]
  obtain ⟨hpx1, hpy0, hpy1, hpy_pos, hsum, heq⟩ := tilt_spec hx hy ha_pos.le hb
  rw [← heq]
  have h1 : x * log (tiltPx x y a b) + y * log (tiltPy x y a b) ≤
      x' * log (tiltPx x y a b) + y * log (tiltPy x y a b) := by
    nlinarith [Real.log_nonneg hpx1]
  exact h1.trans (divPlus_ge_any (hx.trans hxx) hy ha_pos hb hpx1 hpy0 hpy1 hpy_pos hsum.le)

lemma divPlus_anti_y {x y y' a b : ℝ} (hx : 0 ≤ x) (hy' : 0 ≤ y') (hyy : y' ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    divPlus x y a b ≤ divPlus x y' a b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [divPlus]
  obtain ⟨hpx1, hpy0, hpy1, hpy_pos, hsum, heq⟩ := tilt_spec hx (hy'.trans hyy) ha_pos.le hb
  rw [← heq]
  have h1 : x * log (tiltPx x y a b) + y * log (tiltPy x y a b) ≤
      x * log (tiltPx x y a b) + y' * log (tiltPy x y a b) := by
    rcases (hy'.trans hyy).eq_or_lt with hy0 | hy_pos
    · have hy'0 : y' = 0 := by linarith
      rw [← hy0, hy'0]
    · have hlp : log (tiltPy x y a b) ≤ 0 := Real.log_nonpos (hpy_pos hy_pos).le hpy1
      nlinarith
  exact h1.trans (divPlus_ge_any hx hy' ha_pos hb hpx1 hpy0 hpy1 (fun h => hpy_pos (lt_of_lt_of_le h hyy)) hsum.le)

lemma divPlus_anti_a {x y a a' b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha' : 0 < a') (haa : a' ≤ a) (hb : 0 ≤ b) :
    divPlus x y a b ≤ divPlus x y a' b := by
  obtain ⟨hpx1, hpy0, hpy1, hpy_pos, hsum, heq⟩ := tilt_spec hx hy (ha'.le.trans haa) hb
  rw [← heq]
  exact divPlus_ge_any hx hy ha' hb hpx1 hpy0 hpy1 hpy_pos (by nlinarith)

lemma divPlus_mono_b {x y a b b' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbb : b ≤ b') :
    divPlus x y a b ≤ divPlus x y a b' := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [divPlus]
  obtain ⟨hpx1, hpy0, hpy1, hpy_pos, hsum, heq⟩ := tilt_spec hx hy ha_pos.le hb
  rw [← heq]
  exact divPlus_ge_any hx hy ha_pos (hb.trans hbb) hpx1 hpy0 hpy1 hpy_pos (by nlinarith)

/-- Concave chord lower bound for `v ↦ log (1 + c * v)` on `[0, vmax]`. -/
lemma log_one_add_chord {c vmax v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (hvmax : 0 < vmax) (hle : v ≤ vmax) :
    (v / vmax) * log (1 + c * vmax) ≤ log (1 + c * v) := by
  let t := v / vmax
  have ht0 : 0 ≤ t := div_nonneg hv hvmax.le
  have ht1 : t ≤ 1 := (div_le_one hvmax).mpr hle
  let m := 1 + c * v
  have hm_pos : 0 < m := by dsimp only [m]; nlinarith
  let y := 1 + c * vmax
  have hy_pos : 0 < y := by dsimp only [y]; nlinarith
  have hm_eq : (1 - t) * (1 : ℝ) + t * y = m := by
    dsimp only [t, m, y]; field_simp [hvmax.ne']; ring
  have h1 : (1 - t) * log (1 / m) ≤ (1 - t) * (1 / m - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos zero_lt_one hm_pos)) (by linarith)
  have h2 : t * log (y / m) ≤ t * (y / m - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy_pos hm_pos)) ht0
  have hsum : (1 - t) * (1 / m - 1) + t * (y / m - 1) = 0 := by
    have hnum : (1 - t) * (1 / m - 1) + t * (y / m - 1) = ((1 - t) * 1 + t * y) / m - 1 := by ring
    rw [hnum, hm_eq, div_self hm_pos.ne', sub_self]
  rw [Real.log_div one_ne_zero hm_pos.ne', Real.log_one, zero_sub] at h1
  rw [Real.log_div hy_pos.ne' hm_pos.ne'] at h2
  linarith

end DivPlus

section RandomOrderGibbs

variable {n : ℕ}

/-- Revealed assignment before row `i` under ordering `ord : Perm (Fin n)`. -/
def hist (ord : Perm (Fin n)) (i : Fin n) (σ : Perm (Fin n)) : Fin n → Option (Fin n) :=
  fun k => if ord k < ord i then some (σ k) else none

/-- Columns still available given revealed history `H`. -/
def avail (H : Fin n → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun c => ∀ k, H k ≠ some c

lemma mem_avail_hist_iff (ord : Perm (Fin n)) (i : Fin n) (σ : Perm (Fin n)) (c : Fin n) :
    c ∈ avail (hist ord i σ) ↔ ord i ≤ ord (σ⁻¹ c) := by
  unfold avail hist
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    have := h (σ⁻¹ c)
    rw [ite_eq_left hlt] at this
    exact this (by simp)
  · intro hle k hk
    by_cases hlt : ord k < ord i
    · rw [ite_eq_left hlt] at hk
      have hσk : σ k = c := Option.some.inj hk
      have hk_eq : k = σ⁻¹ c := by apply σ.injective; simpa using hσk
      rw [hk_eq] at hlt
      exact not_lt_of_ge hle hlt
    · rw [ite_eq_right hlt] at hk
      cases hk

lemma apply_mem_avail_hist (ord : Perm (Fin n)) (i : Fin n) (σ : Perm (Fin n)) :
    σ i ∈ avail (hist ord i σ) := by
  rw [mem_avail_hist_iff]; simp

/-- Stepwise conditional predictor over available columns. -/
structure StepPred (n : ℕ) where
  q : Fin n → (Fin n → Option (Fin n)) → Fin n → ℝ
  nonneg : ∀ i H c, 0 ≤ q i H c
  sum_one : ∀ i H, (avail H).Nonempty → ∑ c ∈ avail H, q i H c = 1

/-- Every valid stepwise predictor defines a probability distribution over `Perm (Fin n)`
    summing to `1` for every fixed ordering `ord`. -/
theorem sum_path_prob_eq_one (ord : Perm (Fin n)) (P : StepPred n) :
    ∑ σ : Perm (Fin n), ∏ i : Fin n, P.q i (hist ord i σ) (σ i) = 1 := by
  suffices h : ∀ m : ℕ, m ≤ n → ∀ σ₀ : Perm (Fin n),
      ∑ σ : Perm (Fin n) with (∀ r, (ord r).val < n - m → σ r = σ₀ r),
        ∏ r : Fin n with n - m ≤ (ord r).val, P.q r (hist ord r σ) (σ r) = 1 by
    have h0 := h n le_rfl 1
    simp only [Nat.sub_self, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      Nat.zero_le, Finset.filter_true] at h0
    exact h0
  intro m
  induction m with
  | zero =>
    intro _ σ₀
    have hfilt : (Finset.univ.filter fun σ : Perm (Fin n) => ∀ r, (ord r).val < n - 0 → σ r = σ₀ r) = {σ₀} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.sub_zero]
      exact ⟨fun h => Equiv.ext fun r => h r (ord r).isLt, fun h r _ => h ▸ rfl⟩
    have hemp : (Finset.univ.filter fun r : Fin n => n - 0 ≤ (ord r).val) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Nat.sub_zero]
      exact not_le.mpr (ord r).isLt
    rw [hfilt, Finset.sum_singleton, hemp, Finset.prod_empty]
  | succ m ih =>
    intro hmn σ₀
    set k := n - (m + 1)
    have hklt : k < n := by omega
    let i : Fin n := ord⁻¹ ⟨k, hklt⟩
    have hordi : ord i = ⟨k, hklt⟩ := by simp [i]
    have hordi_val : (ord i).val = k := congrArg Fin.val hordi
    have hhist_eq : ∀ σ : Perm (Fin n), (∀ r, (ord r).val < k → σ r = σ₀ r) →
        hist ord i σ = hist ord i σ₀ := fun σ hσ => by
      funext r
      simp only [hist, hordi]
      by_cases hlt : ord r < ⟨k, hklt⟩
      · have hval : (ord r).val < k := hlt
        rw [ite_eq_left hlt, ite_eq_left hlt, hσ r hval]
      · rw [ite_eq_right hlt, ite_eq_right hlt]
    have hrem : (Finset.univ.filter fun r : Fin n => k ≤ (ord r).val) =
        insert i (Finset.univ.filter fun r : Fin n => n - m ≤ (ord r).val) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hge
        by_cases hkeq : (ord r).val = k
        · left; apply ord.injective; rw [hordi]; exact Fin.ext hkeq
        · right; omega
      · rintro (rfl | hge)
        · rw [hordi]
        · omega
    have hi_not_mem : i ∉ Finset.univ.filter fun r : Fin n => n - m ≤ (ord r).val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hordi]; omega
    let Ext := Finset.univ.filter fun σ : Perm (Fin n) => ∀ r, (ord r).val < k → σ r = σ₀ r
    have hmap_avail : ∀ σ ∈ Ext, σ i ∈ avail (hist ord i σ₀) := fun σ hσ => by
      rw [← hhist_eq σ (Finset.mem_filter.mp hσ).2]
      exact apply_mem_avail_hist ord i σ
    rw [← Finset.sum_fiberwise_of_maps_to hmap_avail]
    have hfiber : ∀ c ∈ avail (hist ord i σ₀),
        (∑ σ ∈ Ext with σ i = c, ∏ r : Fin n with k ≤ (ord r).val, P.q r (hist ord r σ) (σ r)) =
        P.q i (hist ord i σ₀) c := by
      intro c hc
      let σc : Perm (Fin n) := Equiv.swap (σ₀ i) c * σ₀
      have hσc_i : σc i = c := by simp [σc, Equiv.Perm.mul_apply]
      have hσc_lt : ∀ r, (ord r).val < k → σc r = σ₀ r := fun r hr => by
        have hne1 : σ₀ r ≠ σ₀ i := fun h => by
          have : r = i := σ₀.injective h; rw [this, hordi_val] at hr; omega
        have hne2 : σ₀ r ≠ c := fun h => by
          have hc' := (mem_avail_hist_iff ord i σ₀ c).mp hc
          have hr_eq : r = σ₀⁻¹ c := by apply σ₀.injective; simpa using h
          rw [hr_eq] at hr
          have : k ≤ (ord (σ₀⁻¹ c)).val := by rw [← hordi_val]; exact hc'
          omega
        simp [σc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hfilt_eq : (Ext.filter fun σ => σ i = c) =
          Finset.univ.filter fun σ : Perm (Fin n) => ∀ r, (ord r).val < n - m → σ r = σc r := by
        ext σ
        simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩ r hr
          by_cases hrk : (ord r).val < k
          · rw [h1 r hrk, hσc_lt r hrk]
          · have hri : r = i := by
              apply ord.injective; apply Fin.ext; rw [hordi_val]; omega
            rw [hri, h2, hσc_i]
        · intro h
          refine ⟨fun r hr => by rw [h r (by omega), hσc_lt r hr], ?_⟩
          rw [h i (by rw [hordi_val]; omega), hσc_i]
      have hprod_eq : ∀ σ ∈ Ext.filter fun σ => σ i = c,
          (∏ r : Fin n with k ≤ (ord r).val, P.q r (hist ord r σ) (σ r)) =
          P.q i (hist ord i σ₀) c *
            ∏ r : Fin n with n - m ≤ (ord r).val, P.q r (hist ord r σ) (σ r) := fun σ hσ => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
        rw [hrem, Finset.prod_insert hi_not_mem, hhist_eq σ (Finset.mem_filter.mp h1).2, h2]
      rw [Finset.sum_congr rfl hprod_eq, ← Finset.mul_sum, hfilt_eq, ih (by omega) σc, mul_one]
    rw [Finset.sum_congr rfl hfiber]
    exact P.sum_one i (hist ord i σ₀) ⟨σ₀ i, apply_mem_avail_hist ord i σ₀⟩

/-- Gibbs inequality for any stepwise predictor averaged over all `n!` row orderings. -/
theorem gibbs_stepPred_bound {b : ℕ} {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hnn : ∀ a c, 0 ≤ M a c) {u : Fin (b + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (P : StepPred (b + 2))
    (hpos : ∀ ord σ i, 0 < Reveal.gibbs (1 + M) σ → 0 < P.q i (hist ord i σ) (σ i)) :
    let μ := Reveal.gibbs (1 + M)
    let W := Matrix.of fun i j => (1 + M) i j * (u j / u i)
    log (1 + M).permanent ≤
      (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
          μ σ * ∑ i : Fin (b + 2), (log (W i (σ i)) - log (P.q i (hist ord i σ) (σ i))) := by
  intro μ W
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hlogZ := Reveal.log_permanent (one_add_entries_nn hnn) hZ
  have hcard_pos : (0 : ℝ) < (Fintype.card (Perm (Fin (b + 2))) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Perm (Fin (b + 2)))
  have hper_ord : ∀ ord : Perm (Fin (b + 2)),
      log (1 + M).permanent ≤
        ∑ σ : Perm (Fin (b + 2)), μ σ *
          ∑ i : Fin (b + 2), (log (W i (σ i)) - log (P.q i (hist ord i σ) (σ i))) := by
    intro ord
    rw [← hlogZ, Reveal.objective, Reveal.entropy]
    have hW_log : ∀ σ : Perm (Fin (b + 2)), 0 < μ σ →
        ∑ i : Fin (b + 2), log (W i (σ i)) = ∑ i : Fin (b + 2), log ((1 + M) i (σ i)) := by
      intro σ hσ
      have hterm : ∀ i : Fin (b + 2), log (W i (σ i)) = log ((1 + M) i (σ i)) + (log (u (σ i)) - log (u i)) := fun i => by
        have hVi : 0 < (1 + M) i (σ i) := hlaw.supported σ hσ i
        dsimp only [W, Matrix.of_apply]
        rw [Real.log_mul hVi.ne' (div_pos (hu _) (hu _)).ne', Real.log_div (hu _).ne' (hu _).ne']
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hbij : ∑ i : Fin (b + 2), log (u (σ i)) = ∑ i : Fin (b + 2), log (u i) :=
        Fintype.sum_equiv σ _ _ fun _ => rfl
      linarith
    have hkl : ∑ σ : Perm (Fin (b + 2)), μ σ * (log (∏ i, P.q i (hist ord i σ) (σ i)) - log (μ σ)) ≤ 0 := by
      have hstep : ∀ σ : Perm (Fin (b + 2)),
          μ σ * (log (∏ i, P.q i (hist ord i σ) (σ i)) - log (μ σ)) ≤
          (∏ i, P.q i (hist ord i σ) (σ i)) - μ σ := fun σ => by
        rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
        · have hμ0 : μ σ = 0 := h0.symm
          rw [hμ0, zero_mul, sub_zero]
          exact Finset.prod_nonneg fun i _ => P.nonneg i _ _
        · exact Reveal.relative_term hσ.le (Finset.prod_nonneg fun i _ => P.nonneg i _ _)
            (fun _ => Finset.prod_pos fun i _ => hpos ord σ i hσ)
      calc ∑ σ, μ σ * (log (∏ i, P.q i (hist ord i σ) (σ i)) - log (μ σ))
          ≤ ∑ σ, ((∏ i, P.q i (hist ord i σ) (σ i)) - μ σ) := Finset.sum_le_sum fun σ _ => hstep σ
        _ = (∑ σ, ∏ i, P.q i (hist ord i σ) (σ i)) - ∑ σ, μ σ := Finset.sum_sub_distrib _ _
        _ = 1 - 1 := by rw [sum_path_prob_eq_one ord P, hlaw.total]
        _ = 0 := sub_self 1
    have hsum_eq :
        ∑ σ : Perm (Fin (b + 2)), μ σ * ∑ i : Fin (b + 2), (log (W i (σ i)) - log (P.q i (hist ord i σ) (σ i))) =
        (∑ σ, μ σ * ∑ i, log ((1 + M) i (σ i))) - (∑ σ, μ σ * log (μ σ)) -
        (∑ σ, μ σ * (log (∏ i, P.q i (hist ord i σ) (σ i)) - log (μ σ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
      · have hμ0 : μ σ = 0 := h0.symm
        simp [hμ0]
      · rw [Finset.sum_sub_distrib, hW_log σ hσ,
          Real.log_prod fun i _ => (hpos ord σ i hσ).ne']
        ring
    linarith
  have havg := Finset.sum_le_sum (s := Finset.univ) fun (ord : Perm (Fin (b + 2))) _ => hper_ord ord
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at havg
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hcard_pos, mul_comm]
  exact havg

end RandomOrderGibbs

section OrdCounting

variable {n : ℕ}

/-- For any 3 distinct indices `a, b, c : Fin n`, the fraction of orderings `ord : Perm (Fin n)`
    satisfying `ord a < ord b ∧ ord b < ord c` is exactly `1 / 6`. -/
lemma card_ord_lt3 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((Finset.univ.filter fun ord : Perm (Fin n) => ord a < ord b ∧ ord b < ord c).card : ℝ) /
      (Fintype.card (Perm (Fin n)) : ℝ) = 1 / 6 := by
  let S (x y z : Fin n) := Finset.univ.filter fun ord : Perm (Fin n) => ord x < ord y ∧ ord y < ord z
  have hcard_eq : ∀ p : Perm (Fin n), ∀ x y z,
      (S (p x) (p y) (p z)).card = (S x y z).card := fun p x y z => by
    refine Finset.card_bij (fun ord _ => ord * p) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_
    · intro ord hord
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hord).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    · intro ord hord
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hord).2
      refine ⟨ord * p⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · simpa [Equiv.Perm.mul_apply] using h1
      · simpa [Equiv.Perm.mul_apply] using h2
  have hc1 : (S a c b).card = (S a b c).card := by
    have h := hcard_eq (Equiv.swap b c) a b c
    simpa [Equiv.swap_apply_of_ne_of_ne hab hac] using h
  have hc2 : (S b a c).card = (S a b c).card := by
    have h := hcard_eq (Equiv.swap a b) a b c
    simpa [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] using h
  have hc3 : (S b c a).card = (S a b c).card := by
    have h := hcard_eq (Equiv.swap a b * Equiv.swap b c) a b c
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at h
    exact h
  have hc4 : (S c a b).card = (S a b c).card := by
    have h := hcard_eq (Equiv.swap b c * Equiv.swap a b) a b c
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at h
    exact h
  have hc5 : (S c b a).card = (S a b c).card := by
    have h := hcard_eq (Equiv.swap a c) a b c
    simpa [Equiv.swap_apply_of_ne_of_ne hab.symm hbc] using h
  have hpart : (S a b c).card + (S a c b).card + (S b a c).card +
      (S b c a).card + (S c a b).card + (S c b a).card = Fintype.card (Perm (Fin n)) := by
    have hsum : ∀ s : Finset (Perm (Fin n)), (s.card : ℕ) = ∑ ord : Perm (Fin n), if ord ∈ s then 1 else 0 :=
      fun s => by simp
    rw [hsum, hsum, hsum, hsum, hsum, hsum, Fintype.card_eq_sum_ones]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ord _ => ?_
    have h1 : ord a ≠ ord b := ord.injective.ne hab
    have h2 : ord a ≠ ord c := ord.injective.ne hac
    have h3 : ord b ≠ ord c := ord.injective.ne hbc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne h1 with hab' | hba' <;>
      rcases lt_or_gt_of_ne h2 with hac' | hca' <;>
      rcases lt_or_gt_of_ne h3 with hbc' | hcb'
    · simp [hab', hac', hbc', not_lt_of_gt hab', not_lt_of_gt hac', not_lt_of_gt hbc']
    · simp [hab', hac', hcb', not_lt_of_gt hab', not_lt_of_gt hac', not_lt_of_gt hcb']
    · exact absurd (hab'.trans hbc') (not_lt_of_gt hca')
    · simp [hab', hca', hcb', not_lt_of_gt hab', not_lt_of_gt hca', not_lt_of_gt hcb']
    · simp [hba', hac', hbc', not_lt_of_gt hba', not_lt_of_gt hac', not_lt_of_gt hbc']
    · exact absurd (hcb'.trans hba') (not_lt_of_gt hac')
    · simp [hba', hca', hbc', not_lt_of_gt hba', not_lt_of_gt hca', not_lt_of_gt hbc']
    · simp [hba', hca', hcb', not_lt_of_gt hba', not_lt_of_gt hca', not_lt_of_gt hcb']
  have h6 : 6 * (S a b c).card = Fintype.card (Perm (Fin n)) := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Perm (Fin n))
  rw [div_eq_div_iff hcard_pos.ne' (by norm_num : (6 : ℝ) ≠ 0)]
  have h6' : (S a b c).card * 6 = 1 * Fintype.card (Perm (Fin n)) := by omega
  exact_mod_cast h6'

end OrdCounting

section FourTilts

variable {b : ℕ}

/-- Baseline row weights `w₀(i, c)`: `1` at `c = i`, `h_{ic} / (1 - p_i)` for `c ≠ i`. -/
def baseWeight (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i c : Fin (b + 2)) : ℝ :=
  if c = i then 1 else arrowProb M i c / (1 - moveProb M i)

/-- Baseline stepwise predictor `q₀(i, H, c)` normalizing `baseWeight` over `avail H`. -/
def basePredQ (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i : Fin (b + 2))
    (H : Fin (b + 2) → Option (Fin (b + 2))) (c : Fin (b + 2)) : ℝ :=
  let Z := ∑ d ∈ avail H, baseWeight M i d
  if c ∈ avail H then
    if Z > 0 then baseWeight M i c / Z else (1 : ℝ) / (avail H).card
  else 0

lemma one_sub_moveProb_pos {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hdiag : ∀ k, M k k = 0) (hnn : ∀ a c, 0 ≤ M a c) (i : Fin (b + 2)) :
    0 < 1 - moveProb M i := by
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hid : 0 < Reveal.gibbs (1 + M) 1 :=
    div_pos (Finset.prod_pos fun k _ => by simp [Matrix.add_apply, hdiag k]) hZ
  unfold moveProb
  have hhome : 0 < Reveal.home (Reveal.gibbs (1 + M)) i :=
    lt_of_lt_of_le hid (Finset.single_le_sum (fun σ _ => hlaw.nonneg σ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  linarith

lemma baseWeight_nonneg {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hdiag : ∀ k, M k k = 0) (hnn : ∀ a c, 0 ≤ M a c) (i c : Fin (b + 2)) :
    0 ≤ baseWeight M i c := by
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  unfold baseWeight
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (Finset.sum_nonneg fun σ _ => hlaw.nonneg σ)
      (one_sub_moveProb_pos hdiag hnn i).le

lemma baseWeight_pos_of_gibbs {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hdiag : ∀ k, M k k = 0) (hnn : ∀ a c, 0 ≤ M a c)
    {σ : Perm (Fin (b + 2))} (hσ : 0 < Reveal.gibbs (1 + M) σ) (i : Fin (b + 2)) :
    0 < baseWeight M i (σ i) := by
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  unfold baseWeight
  split_ifs with h
  · exact zero_lt_one
  · refine div_pos ?_ (one_sub_moveProb_pos hdiag hnn i)
    exact lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => hlaw.nonneg τ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))

lemma baseZ_pos_of_gibbs {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hdiag : ∀ k, M k k = 0) (hnn : ∀ a c, 0 ≤ M a c)
    (ord σ : Perm (Fin (b + 2))) (hσ : 0 < Reveal.gibbs (1 + M) σ) (i : Fin (b + 2)) :
    0 < ∑ d ∈ avail (hist ord i σ), baseWeight M i d :=
  lt_of_lt_of_le (baseWeight_pos_of_gibbs hdiag hnn hσ i)
    (Finset.single_le_sum (fun d _ => baseWeight_nonneg hdiag hnn i d) (apply_mem_avail_hist ord i σ))

/-- Baseline row contribution `E_{ord, σ}[log W(i, σ i) - log q₀(ord, i, hist, σ i)]`. -/
def baselineRow (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (u : Fin (b + 2) → ℝ)
    (i : Fin (b + 2)) : ℝ :=
  let μ := Reveal.gibbs (1 + M)
  let W := Matrix.of fun r c => (1 + M) r c * (u c / u r)
  (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
    ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
      μ σ * (log (W i (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))

/-- Edge conditional saving `S_{ij}` of Lemma 6.1. -/
def edgeSaving (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i j : Fin (b + 2)) : ℝ :=
  let p := moveProb M i
  let q := moveProb M j
  let h := arrowProb M i j
  let δ := doubleFixProb M i j
  let z := doubleArrowProb M i j
  let X := h - z
  let B₀ := 1 - p - δ
  let A₀ := 1 - q - δ
  divPlus z X h (q - h) +
    if 2 * h > p then
      divPlus X B₀ h (1 - p) + divPlus δ A₀ (1 - p) (p - h) + divPlus X B₀ (p - h) (1 - p)
    else 0

lemma arrowProb_sum_ne {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hnn : ∀ a c, 0 ≤ M a c) (i : Fin (b + 2)) :
    ∑ k ∈ Finset.univ.erase i, arrowProb M i k = moveProb M i := by
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  unfold arrowProb moveProb
  rw [← Reveal.away_sum hlaw i, ← Finset.sum_fiberwise_of_maps_to
    (g := fun σ : Perm (Fin (b + 2)) => σ i)
    (t := Finset.univ.erase i) (fun σ hσ => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hσ).2, Finset.mem_univ _⟩)]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext σ
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.symm ▸ hki, h⟩, fun h => h.2⟩

lemma arrowProb_le_moveProb {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hnn : ∀ a c, 0 ≤ M a c) {i j : Fin (b + 2)} (hij : i ≠ j) :
    arrowProb M i j ≤ moveProb M i := by
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  rw [← arrowProb_sum_ne hnn i]
  exact Finset.single_le_sum (f := fun k => arrowProb M i k)
    (fun k _ => Finset.sum_nonneg fun σ _ => hlaw.nonneg σ)
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

lemma domNb_unique {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hnn : ∀ a c, 0 ≤ M a c) {i j₁ j₂ : Fin (b + 2)}
    (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i)
    (h1 : 2 * arrowProb M i j₁ > moveProb M i)
    (h2 : 2 * arrowProb M i j₂ > moveProb M i) : j₁ = j₂ := by
  by_contra hne
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hsub : ({j₁, j₂} : Finset (Fin (b + 2))) ⊆ Finset.univ.erase i := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
  have hle : arrowProb M i j₁ + arrowProb M i j₂ ≤ moveProb M i := by
    rw [← arrowProb_sum_ne hnn i, ← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      Finset.sum_nonneg fun σ _ => hlaw.nonneg σ
  linarith

/-- Unique dominant neighbor (if any) of row `i` with `2 * h_{ij} > p_i` and `0 < M i j`. -/
def domNb (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i : Fin (b + 2)) : Option (Fin (b + 2)) :=
  if h : ∃ j : Fin (b + 2), j ≠ i ∧ 0 < M i j ∧ 2 * arrowProb M i j > moveProb M i then
    some h.choose
  else none

lemma domNb_eq_some_iff {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hnn : ∀ a c, 0 ≤ M a c) {i j : Fin (b + 2)} :
    domNb M i = some j ↔ j ≠ i ∧ 0 < M i j ∧ 2 * arrowProb M i j > moveProb M i := by
  unfold domNb
  split_ifs with h
  · constructor
    · intro heq; have := Option.some.inj heq; subst this; exact h.choose_spec
    · intro hj; congr 1
      exact domNb_unique hnn h.choose_spec.1 hj.1 h.choose_spec.2.2 hj.2.2
  · exact ⟨fun heq => (by cases heq), fun hj => absurd ⟨j, hj⟩ h⟩

/-- Unique revealed sender of column `i` in history `H` (when unique). -/
def senderOf (H : Fin (b + 2) → Option (Fin (b + 2))) (i : Fin (b + 2)) : Option (Fin (b + 2)) :=
  if h : ∃! k : Fin (b + 2), H k = some i then some h.choose else none

lemma senderOf_hist {ord σ : Perm (Fin (b + 2))} {i : Fin (b + 2)}
    (hnot : i ∉ avail (hist ord i σ)) :
    senderOf (hist ord i σ) i = some (σ⁻¹ i) ∧ ord (σ⁻¹ i) < ord i ∧ σ⁻¹ i ≠ i := by
  have hlt : ord (σ⁻¹ i) < ord i := by
    by_contra hge; push Not at hge
    exact hnot ((mem_avail_hist_iff ord i σ i).mpr hge)
  have hne : σ⁻¹ i ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hσinv : σ (σ⁻¹ i) = i := by simp
  have hhist_i : hist ord i σ (σ⁻¹ i) = some i := by
    unfold hist; rw [ite_eq_left hlt, hσinv]
  have hex : ∃! k : Fin (b + 2), hist ord i σ k = some i := by
    refine ⟨σ⁻¹ i, hhist_i, fun k hk => ?_⟩
    simp only [hist] at hk
    by_cases hklt : ord k < ord i
    · rw [ite_eq_left hklt] at hk
      apply σ.injective; simpa using Option.some.inj hk
    · rw [ite_eq_right hklt] at hk; cases hk
  refine ⟨?_, hlt, hne⟩
  unfold senderOf
  rw [dite_eq_left hex]
  congr 1
  exact (hex.choose_spec.2 (σ⁻¹ i) hhist_i).symm

/-- Tilted stepwise predictor `tiltedQ M` implementing the four pairwise-disjoint tilts of Lemma 6.1. -/
def tiltedQ (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i : Fin (b + 2))
    (H : Fin (b + 2) → Option (Fin (b + 2))) (c : Fin (b + 2)) : ℝ :=
  if c ∉ avail H then 0
  else if (∑ d ∈ avail H, baseWeight M i d) ≤ 0 then (1 : ℝ) / (avail H).card
  else if i ∉ avail H then
    match senderOf H i with
    | some k =>
      if k ∈ avail H ∧ k ≠ i ∧ 0 < M k i then
        (if c = k then
          baseWeight M i k +
            (1 - tiltPy (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
              (arrowProb M k i) (moveProb M i - arrowProb M k i)) *
            (∑ d ∈ (avail H).erase k, baseWeight M i d)
        else
          tiltPy (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
            (arrowProb M k i) (moveProb M i - arrowProb M k i) * baseWeight M i c) /
          (∑ d ∈ avail H, baseWeight M i d)
      else baseWeight M i c / (∑ d ∈ avail H, baseWeight M i d)
    | none => baseWeight M i c / (∑ d ∈ avail H, baseWeight M i d)
  else
    match domNb M i with
    | some j =>
      if j ∈ avail H ∧ (H j).isSome then
        (if c = j then
          tiltPx (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
            (arrowProb M i j) (1 - moveProb M i) * baseWeight M i j
        else if c = i then
          tiltPy (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
            (arrowProb M i j) (1 - moveProb M i) * baseWeight M i i
        else baseWeight M i c) / (∑ d ∈ avail H, baseWeight M i d)
      else if H j = some j then
        (if c = i then
          1 + (1 - tiltPy (doubleFixProb M i j) (1 - moveProb M j - doubleFixProb M i j)
            (1 - moveProb M i) (moveProb M i - arrowProb M i j)) *
            (∑ d ∈ (avail H).erase i, baseWeight M i d)
        else
          tiltPy (doubleFixProb M i j) (1 - moveProb M j - doubleFixProb M i j)
            (1 - moveProb M i) (moveProb M i - arrowProb M i j) * baseWeight M i c) /
          (∑ d ∈ avail H, baseWeight M i d)
      else if j ∉ avail H ∧ H j = none then
        if tiltPy (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
              (moveProb M i - arrowProb M i j) (1 - moveProb M i) +
            tiltPx (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
              (moveProb M i - arrowProb M i j) (1 - moveProb M i) *
            (∑ d ∈ (avail H).erase i, baseWeight M i d) > 0 then
          (if c = i then
            tiltPy (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
              (moveProb M i - arrowProb M i j) (1 - moveProb M i)
          else
            tiltPx (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
              (moveProb M i - arrowProb M i j) (1 - moveProb M i) * baseWeight M i c) /
            (tiltPy (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
                (moveProb M i - arrowProb M i j) (1 - moveProb M i) +
              tiltPx (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
                (moveProb M i - arrowProb M i j) (1 - moveProb M i) *
              (∑ d ∈ (avail H).erase i, baseWeight M i d))
        else baseWeight M i c / (∑ d ∈ avail H, baseWeight M i d)
      else baseWeight M i c / (∑ d ∈ avail H, baseWeight M i d)
    | none => baseWeight M i c / (∑ d ∈ avail H, baseWeight M i d)

private def tilted_stepPred {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0)
    (hnn : ∀ a c, 0 ≤ M a c) (hcap : ∀ a c, M a c ≤ 1) (hcrit : Critical M) :
    StepPred (b + 2) where
  q := tiltedQ M
  nonneg := fun i H c => by
    unfold tiltedQ
    by_cases hc : c ∉ avail H
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      by_cases hZ0 : (∑ d ∈ avail H, baseWeight M i d) ≤ 0
      · rw [ite_eq_left hZ0]; positivity
      · rw [ite_eq_right hZ0]
        have hZ0_pos : 0 < ∑ d ∈ avail H, baseWeight M i d := lt_of_not_ge hZ0
        by_cases hi_av : i ∉ avail H
        · rw [ite_eq_left hi_av]
          cases hs : senderOf H i with
          | none => exact div_nonneg (baseWeight_nonneg hdiag hnn i c) hZ0_pos.le
          | some k =>
            dsimp only
            by_cases h4 : k ∈ avail H ∧ k ≠ i ∧ 0 < M k i
            · rw [ite_eq_left h4]
              have hc4 := edge_probs_constraints hsym hdiag hnn hcap hcrit h4.2.2
              have hph4 : 0 ≤ moveProb M i - arrowProb M k i := by
                rw [← arrowProb_symm hsym i k]
                exact sub_nonneg.mpr (arrowProb_le_moveProb hnn h4.2.1.symm)
              have hts := tilt_spec hc4.2.2.2.1.1 hc4.2.2.2.2.1.1 hc4.2.2.1.1.le hph4
              have hv : 0 ≤ ∑ d ∈ (avail H).erase k, baseWeight M i d :=
                Finset.sum_nonneg fun d _ => baseWeight_nonneg hdiag hnn i d
              refine div_nonneg ?_ hZ0_pos.le
              split_ifs
              · nlinarith [baseWeight_nonneg hdiag hnn i k, hts.2.2.1, hv]
              · exact mul_nonneg hts.2.1 (baseWeight_nonneg hdiag hnn i c)
            · rw [ite_eq_right h4]; exact div_nonneg (baseWeight_nonneg hdiag hnn i c) hZ0_pos.le
        · rw [ite_eq_right hi_av]
          cases hd : domNb M i with
          | none => exact div_nonneg (baseWeight_nonneg hdiag hnn i c) hZ0_pos.le
          | some j =>
            have hj := (domNb_eq_some_iff hnn).mp hd
            have hc' := edge_probs_constraints hsym hdiag hnn hcap hcrit hj.2.1
            have hph : 0 ≤ moveProb M i - arrowProb M i j :=
              sub_nonneg.mpr (arrowProb_le_moveProb hnn hj.1.symm)
            have hf : 0 ≤ 1 - moveProb M i := (one_sub_moveProb_pos hdiag hnn i).le
            have hv : 0 ≤ ∑ d ∈ (avail H).erase i, baseWeight M i d :=
              Finset.sum_nonneg fun d _ => baseWeight_nonneg hdiag hnn i d
            dsimp only
            by_cases h1 : j ∈ avail H ∧ (H j).isSome
            · rw [ite_eq_left h1]
              have hts := tilt_spec hc'.2.2.2.2.1.1 hc'.2.2.2.2.1.2.1 hc'.2.2.1.1.le hf
              refine div_nonneg ?_ hZ0_pos.le
              split_ifs
              · exact mul_nonneg (by linarith [hts.1]) (baseWeight_nonneg hdiag hnn i j)
              · exact mul_nonneg hts.2.1 (baseWeight_nonneg hdiag hnn i i)
              · exact baseWeight_nonneg hdiag hnn i c
            · rw [ite_eq_right h1]
              by_cases h2 : H j = some j
              · rw [ite_eq_left h2]
                have hts := tilt_spec (hc'.2.2.2.1.1.trans hc'.2.2.2.1.2.1) hc'.2.2.2.2.1.2.2.1 hf hph
                refine div_nonneg ?_ hZ0_pos.le
                split_ifs
                · nlinarith [hts.2.2.1, hv]
                · exact mul_nonneg hts.2.1 (baseWeight_nonneg hdiag hnn i c)
              · rw [ite_eq_right h2]
                by_cases h3 : j ∉ avail H ∧ H j = none
                · rw [ite_eq_left h3]
                  have hts := tilt_spec hc'.2.2.2.2.1.1 hc'.2.2.2.2.1.2.1 hph hf
                  by_cases hZt :
                      tiltPy (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
                        (moveProb M i - arrowProb M i j) (1 - moveProb M i) +
                      tiltPx (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
                        (moveProb M i - arrowProb M i j) (1 - moveProb M i) *
                      (∑ d ∈ (avail H).erase i, baseWeight M i d) > 0
                  · rw [ite_eq_left hZt]
                    refine div_nonneg ?_ hZt.le
                    split_ifs
                    · exact hts.2.1
                    · exact mul_nonneg (by linarith [hts.1]) (baseWeight_nonneg hdiag hnn i c)
                  · rw [ite_eq_right hZt]
                    exact div_nonneg (baseWeight_nonneg hdiag hnn i c) hZ0_pos.le
                · rw [ite_eq_right h3]
                  exact div_nonneg (baseWeight_nonneg hdiag hnn i c) hZ0_pos.le
  sum_one := fun i H hne => by
    set Z0 := ∑ d ∈ avail H, baseWeight M i d
    by_cases hZ0 : Z0 ≤ 0
    · have h1 : ∑ c ∈ avail H, tiltedQ M i H c = ∑ _c ∈ avail H, (1 : ℝ) / (avail H).card :=
        Finset.sum_congr rfl fun c hc => by simp [tiltedQ, hc, Z0, hZ0]
      have hcard : (0 : ℝ) < ((avail H).card : ℝ) := by exact_mod_cast hne.card_pos
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard.ne']
    · push Not at hZ0
      have hZ0_le : ¬ Z0 ≤ 0 := not_le.mpr hZ0
      have hbase : ∑ c ∈ avail H, baseWeight M i c / Z0 = 1 := by
        rw [← Finset.sum_div, div_self hZ0.ne']
      by_cases hi_av : i ∉ avail H
      · cases hs : senderOf H i with
        | none =>
          rw [← hbase]; exact Finset.sum_congr rfl fun c hc => by simp [tiltedQ, hc, Z0, hZ0_le, hi_av, hs]
        | some k =>
          by_cases h4 : k ∈ avail H ∧ k ≠ i ∧ 0 < M k i
          · set py := tiltPy (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
              (arrowProb M k i) (moveProb M i - arrowProb M k i)
            set v := ∑ d ∈ (avail H).erase k, baseWeight M i d
            have h1 : ∑ c ∈ avail H, tiltedQ M i H c =
                (∑ c ∈ avail H, if c = k then baseWeight M i k + (1 - py) * v else py * baseWeight M i c) / Z0 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun c hc => ?_
              rw [tiltedQ, ite_eq_right (not_not.mpr hc), ite_eq_right hZ0_le, ite_eq_left hi_av, hs]
              dsimp only
              rw [ite_eq_left h4]
            rw [h1, ← Finset.add_sum_erase _ _ h4.1, ite_eq_left rfl]
            have her : ∑ c ∈ (avail H).erase k,
                (if c = k then baseWeight M i k + (1 - py) * v else py * baseWeight M i c) = py * v := by
              conv_rhs => rw [show v = ∑ d ∈ (avail H).erase k, baseWeight M i d from rfl, Finset.mul_sum]
              exact Finset.sum_congr rfl fun c hc => by rw [ite_eq_right (Finset.mem_erase.mp hc).1]
            rw [her]
            have hZsplit : baseWeight M i k + v = Z0 := Finset.add_sum_erase _ _ h4.1
            have hnum : baseWeight M i k + (1 - py) * v + py * v = Z0 := by linarith
            rw [hnum, div_self hZ0.ne']
          · rw [← hbase]; exact Finset.sum_congr rfl fun c hc => by simp [tiltedQ, hc, Z0, hZ0_le, hi_av, hs, h4]
      · push Not at hi_av
        have hi_not : ¬ i ∉ avail H := not_not.mpr hi_av
        cases hd : domNb M i with
        | none =>
          rw [← hbase]; exact Finset.sum_congr rfl fun c hc => by simp [tiltedQ, hc, Z0, hZ0_le, hi_not, hd]
        | some j =>
          have hj := (domNb_eq_some_iff hnn).mp hd
          have hc' := edge_probs_constraints hsym hdiag hnn hcap hcrit hj.2.1
          have hph : 0 ≤ moveProb M i - arrowProb M i j :=
            sub_nonneg.mpr (arrowProb_le_moveProb hnn hj.1.symm)
          have hf_pos : 0 < 1 - moveProb M i := one_sub_moveProb_pos hdiag hnn i
          by_cases h1 : j ∈ avail H ∧ (H j).isSome
          · set px := tiltPx (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
              (arrowProb M i j) (1 - moveProb M i)
            set py := tiltPy (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
              (arrowProb M i j) (1 - moveProb M i)
            have hts := tilt_spec hc'.2.2.2.2.1.1 hc'.2.2.2.2.1.2.1 hc'.2.2.1.1.le hf_pos.le
            have hsum_eq : ∑ c ∈ avail H, tiltedQ M i H c =
                (∑ c ∈ avail H, if c = j then px * baseWeight M i j
                  else if c = i then py * baseWeight M i i else baseWeight M i c) / Z0 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun c hc => ?_
              rw [tiltedQ, ite_eq_right (not_not.mpr hc), ite_eq_right hZ0_le, ite_eq_right hi_not, hd]
              dsimp only
              rw [ite_eq_left h1]
            rw [hsum_eq, ← Finset.add_sum_erase _ _ h1.1, ite_eq_left rfl,
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj.1.symm, hi_av⟩),
              ite_eq_right hj.1.symm, ite_eq_left rfl]
            have hrest : ∑ c ∈ ((avail H).erase j).erase i,
                (if c = j then px * baseWeight M i j else if c = i then py * baseWeight M i i else baseWeight M i c) =
                ∑ c ∈ ((avail H).erase j).erase i, baseWeight M i c :=
              Finset.sum_congr rfl fun c hc => by
                rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1,
                  ite_eq_right (Finset.mem_erase.mp hc).1]
            rw [hrest]
            have hpair : px * baseWeight M i j + py * baseWeight M i i =
                baseWeight M i j + baseWeight M i i := by
              have hbwj : baseWeight M i j = arrowProb M i j / (1 - moveProb M i) := by
                rw [baseWeight, ite_eq_right hj.1]
              have hbwi : baseWeight M i i = 1 := by rw [baseWeight, ite_eq_left rfl]
              rw [hbwj, hbwi, mul_one]
              field_simp [hf_pos.ne']
              dsimp only [px, py]
              linarith [hts.2.2.2.2.1]
            have hZsplit : baseWeight M i j + (baseWeight M i i +
                ∑ c ∈ ((avail H).erase j).erase i, baseWeight M i c) = Z0 := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj.1.symm, hi_av⟩),
                Finset.add_sum_erase _ _ h1.1]
            have hnum : px * baseWeight M i j + (py * baseWeight M i i +
                ∑ c ∈ ((avail H).erase j).erase i, baseWeight M i c) = Z0 := by linarith
            rw [hnum, div_self hZ0.ne']
          · by_cases h2 : H j = some j
            · set py := tiltPy (doubleFixProb M i j) (1 - moveProb M j - doubleFixProb M i j)
                (1 - moveProb M i) (moveProb M i - arrowProb M i j)
              set v := ∑ d ∈ (avail H).erase i, baseWeight M i d
              have hsum_eq : ∑ c ∈ avail H, tiltedQ M i H c =
                  (∑ c ∈ avail H, if c = i then 1 + (1 - py) * v else py * baseWeight M i c) / Z0 := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun c hc => ?_
                rw [tiltedQ, ite_eq_right (not_not.mpr hc), ite_eq_right hZ0_le, ite_eq_right hi_not, hd]
                dsimp only
                rw [ite_eq_right h1, ite_eq_left h2]
              rw [hsum_eq, ← Finset.add_sum_erase _ _ hi_av, ite_eq_left rfl]
              have her : ∑ c ∈ (avail H).erase i,
                  (if c = i then 1 + (1 - py) * v else py * baseWeight M i c) = py * v := by
                conv_rhs => rw [show v = ∑ d ∈ (avail H).erase i, baseWeight M i d from rfl, Finset.mul_sum]
                exact Finset.sum_congr rfl fun c hc => by rw [ite_eq_right (Finset.mem_erase.mp hc).1]
              rw [her]
              have hZsplit : 1 + v = Z0 := by
                have := Finset.add_sum_erase (avail H) (baseWeight M i) hi_av
                have hbwi : baseWeight M i i = 1 := by simp [baseWeight]
                rw [hbwi] at this; exact this
              have hnum : 1 + (1 - py) * v + py * v = Z0 := by linarith
              rw [hnum, div_self hZ0.ne']
            · by_cases h3 : j ∉ avail H ∧ H j = none
              · set px := tiltPx (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
                  (moveProb M i - arrowProb M i j) (1 - moveProb M i)
                set py := tiltPy (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
                  (moveProb M i - arrowProb M i j) (1 - moveProb M i)
                set v := ∑ d ∈ (avail H).erase i, baseWeight M i d
                set Zt := py + px * v
                by_cases hZt : Zt > 0
                · have hsum_eq : ∑ c ∈ avail H, tiltedQ M i H c =
                      (∑ c ∈ avail H, if c = i then py else px * baseWeight M i c) / Zt := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun c hc => ?_
                    rw [tiltedQ, ite_eq_right (not_not.mpr hc), ite_eq_right hZ0_le, ite_eq_right hi_not, hd]
                    dsimp only
                    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left hZt]
                  rw [hsum_eq, ← Finset.add_sum_erase _ _ hi_av, ite_eq_left rfl]
                  have her : ∑ c ∈ (avail H).erase i, (if c = i then py else px * baseWeight M i c) = px * v := by
                    conv_rhs => rw [show v = ∑ d ∈ (avail H).erase i, baseWeight M i d from rfl, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun c hc => by rw [ite_eq_right (Finset.mem_erase.mp hc).1]
                  rw [her, div_self hZt.ne']
                · rw [← hbase]; refine Finset.sum_congr rfl fun c hc => ?_
                  rw [tiltedQ, ite_eq_right (not_not.mpr hc), ite_eq_right hZ0_le, ite_eq_right hi_not, hd]
                  dsimp only
                  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right hZt]
              · rw [← hbase]; exact Finset.sum_congr rfl fun c hc => by
                  simp [tiltedQ, hc, Z0, hZ0_le, hi_not, hd, h1, h2, h3]

private lemma tiltedQ_pos_of_gibbs {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0)
    (hnn : ∀ a c, 0 ≤ M a c) (hcap : ∀ a c, M a c ≤ 1) (hcrit : Critical M)
    (ord σ : Perm (Fin (b + 2))) (i : Fin (b + 2)) (hσ : 0 < Reveal.gibbs (1 + M) σ) :
    0 < tiltedQ M i (hist ord i σ) (σ i) := by
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hav : σ i ∈ avail (hist ord i σ) := apply_mem_avail_hist ord i σ
  have hbw : 0 < baseWeight M i (σ i) := baseWeight_pos_of_gibbs hdiag hnn hσ i
  have hZ0 : 0 < ∑ d ∈ avail (hist ord i σ), baseWeight M i d := baseZ_pos_of_gibbs hdiag hnn ord σ hσ i
  have hZ0_le : ¬ (∑ d ∈ avail (hist ord i σ), baseWeight M i d) ≤ 0 := not_le.mpr hZ0
  unfold tiltedQ
  simp only [not_not.mpr hav, ite_false, hZ0_le]
  by_cases hi_av : i ∉ avail (hist ord i σ)
  · rw [ite_eq_left hi_av]
    obtain ⟨hs, hlt, hne⟩ := senderOf_hist hi_av
    rw [hs]
    dsimp only
    by_cases h4 : σ⁻¹ i ∈ avail (hist ord i σ) ∧ σ⁻¹ i ≠ i ∧ 0 < M (σ⁻¹ i) i
    · rw [ite_eq_left h4]
      have hc4 := edge_probs_constraints hsym hdiag hnn hcap hcrit h4.2.2
      have hph4 : 0 ≤ moveProb M i - arrowProb M (σ⁻¹ i) i := by
        rw [← arrowProb_symm hsym i (σ⁻¹ i)]
        exact sub_nonneg.mpr (arrowProb_le_moveProb hnn hne.symm)
      have hts := tilt_spec hc4.2.2.2.1.1 hc4.2.2.2.2.1.1 hc4.2.2.1.1.le hph4
      have hv : 0 ≤ ∑ d ∈ (avail (hist ord i σ)).erase (σ⁻¹ i), baseWeight M i d :=
        Finset.sum_nonneg fun d _ => baseWeight_nonneg hdiag hnn i d
      refine div_pos ?_ hZ0
      split_ifs with hck
      · have hbwk : 0 < baseWeight M i (σ⁻¹ i) := hck ▸ hbw
        nlinarith [hts.2.2.1, hv]
      · have hX_pos : 0 < arrowProb M (σ⁻¹ i) i - doubleArrowProb M (σ⁻¹ i) i := by
          have hXeq : arrowProb M (σ⁻¹ i) i - doubleArrowProb M (σ⁻¹ i) i =
              ∑ τ : Perm (Fin (b + 2)) with τ (σ⁻¹ i) = i ∧ τ i ≠ σ⁻¹ i, Reveal.gibbs (1 + M) τ := by
            have h1 : arrowProb M (σ⁻¹ i) i =
                (∑ τ : Perm (Fin (b + 2)) with τ (σ⁻¹ i) = i ∧ τ i = σ⁻¹ i, Reveal.gibbs (1 + M) τ) +
                (∑ τ : Perm (Fin (b + 2)) with τ (σ⁻¹ i) = i ∧ τ i ≠ σ⁻¹ i, Reveal.gibbs (1 + M) τ) := by
              unfold arrowProb; rw [← Finset.sum_union]
              · congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
              · rw [Finset.disjoint_filter]; intro τ _ h1 h2; exact h2.2 h1.2
            unfold doubleArrowProb; linarith
          rw [hXeq]
          exact lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => hlaw.nonneg τ)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, hck⟩))
        exact mul_pos (hts.2.2.2.1 hX_pos) hbw
    · rw [ite_eq_right h4]; exact div_pos hbw hZ0
  · simp only [hi_av, ite_false]
    push Not at hi_av
    cases hd : domNb M i with
    | none => exact div_pos hbw hZ0
    | some j =>
      have hj := (domNb_eq_some_iff hnn).mp hd
      have hc' := edge_probs_constraints hsym hdiag hnn hcap hcrit hj.2.1
      have hph : 0 ≤ moveProb M i - arrowProb M i j := sub_nonneg.mpr (arrowProb_le_moveProb hnn hj.1.symm)
      have hf_pos : 0 < 1 - moveProb M i := one_sub_moveProb_pos hdiag hnn i
      have hv : 0 ≤ ∑ d ∈ (avail (hist ord i σ)).erase i, baseWeight M i d :=
        Finset.sum_nonneg fun d _ => baseWeight_nonneg hdiag hnn i d
      have hB0_pos_of : σ i = i → σ j ≠ j → 0 < 1 - moveProb M i - doubleFixProb M i j := fun hsi hsj => by
        have hBeq : 1 - moveProb M i - doubleFixProb M i j =
            ∑ τ : Perm (Fin (b + 2)) with τ i = i ∧ τ j ≠ j, Reveal.gibbs (1 + M) τ := by
          have h1 : Reveal.home (Reveal.gibbs (1 + M)) i =
              (∑ τ : Perm (Fin (b + 2)) with τ i = i ∧ τ j = j, Reveal.gibbs (1 + M) τ) +
              (∑ τ : Perm (Fin (b + 2)) with τ i = i ∧ τ j ≠ j, Reveal.gibbs (1 + M) τ) := by
            unfold Reveal.home; rw [← Finset.sum_union]
            · congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
            · rw [Finset.disjoint_filter]; intro τ _ h1 h2; exact h2.2 h1.2
          unfold moveProb doubleFixProb; linarith
        rw [hBeq]
        exact lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => hlaw.nonneg τ)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, hsj⟩))
      dsimp only
      by_cases h1 : j ∈ avail (hist ord i σ) ∧ (hist ord i σ j).isSome
      · rw [ite_eq_left h1]
        have hts := tilt_spec hc'.2.2.2.2.1.1 hc'.2.2.2.2.1.2.1 hc'.2.2.1.1.le hf_pos.le
        refine div_pos ?_ hZ0
        split_ifs with hcj hci
        · exact mul_pos (by linarith [hts.1]) (hcj ▸ hbw)
        · have hsj : σ j ≠ j := by
            intro hjj
            have hordj : ord j < ord i := by
              by_contra hge
              have : hist ord i σ j = none := by simp [hist, hge]
              have h12 := h1.2; rw [this] at h12; cases h12
            have havj := (mem_avail_hist_iff ord i σ j).mp h1.1
            have : σ⁻¹ j = j := by apply σ.injective; simpa using hjj.symm
            rw [this] at havj; exact not_lt_of_ge havj hordj
          have hbwi : 0 < baseWeight M i i := by rwa [hci] at hbw
          exact mul_pos (hts.2.2.2.1 (hB0_pos_of hci hsj)) hbwi
        · exact hbw
      · rw [ite_eq_right h1]
        by_cases h2 : hist ord i σ j = some j
        · rw [ite_eq_left h2]
          have hts := tilt_spec (hc'.2.2.2.1.1.trans hc'.2.2.2.1.2.1) hc'.2.2.2.2.1.2.2.1 hf_pos.le hph
          refine div_pos ?_ hZ0
          split_ifs with hci
          · nlinarith [hts.2.2.1, hv]
          · have hsj : σ j = j := by
              simp only [hist] at h2
              split_ifs at h2 with hlt
              exact Option.some.inj h2
            have hA0_pos : 0 < 1 - moveProb M j - doubleFixProb M i j := by
              have hAeq : 1 - moveProb M j - doubleFixProb M i j =
                  ∑ τ : Perm (Fin (b + 2)) with τ i ≠ i ∧ τ j = j, Reveal.gibbs (1 + M) τ := by
                have h1' : Reveal.home (Reveal.gibbs (1 + M)) j =
                    (∑ τ : Perm (Fin (b + 2)) with τ i = i ∧ τ j = j, Reveal.gibbs (1 + M) τ) +
                    (∑ τ : Perm (Fin (b + 2)) with τ i ≠ i ∧ τ j = j, Reveal.gibbs (1 + M) τ) := by
                  unfold Reveal.home; rw [← Finset.sum_union]
                  · congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                    by_cases hτ : τ i = i <;> simp [hτ]
                  · rw [Finset.disjoint_filter]; intro τ _ h1 h2; exact h2.1 h1.1
                unfold moveProb doubleFixProb; linarith
              rw [hAeq]
              exact lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => hlaw.nonneg τ)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci, hsj⟩))
            exact mul_pos (hts.2.2.2.1 hA0_pos) hbw
        · rw [ite_eq_right h2]
          by_cases h3 : j ∉ avail (hist ord i σ) ∧ hist ord i σ j = none
          · rw [ite_eq_left h3]
            have hts := tilt_spec hc'.2.2.2.2.1.1 hc'.2.2.2.2.1.2.1 hph hf_pos.le
            by_cases hZt :
                tiltPy (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
                  (moveProb M i - arrowProb M i j) (1 - moveProb M i) +
                tiltPx (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
                  (moveProb M i - arrowProb M i j) (1 - moveProb M i) *
                (∑ d ∈ (avail (hist ord i σ)).erase i, baseWeight M i d) > 0
            · rw [ite_eq_left hZt]
              refine div_pos ?_ hZt
              split_ifs with hci
              · have hsj : σ j ≠ j := by
                  intro hjj
                  have hge : ord i ≤ ord j := by
                    by_contra hlt; push Not at hlt
                    have : hist ord i σ j = some (σ j) := by simp [hist, hlt]
                    have h32 := h3.2; rw [this] at h32; cases h32
                  have hnotj := h3.1
                  rw [mem_avail_hist_iff] at hnotj
                  have : σ⁻¹ j = j := by apply σ.injective; simpa using hjj.symm
                  rw [this] at hnotj; exact hnotj hge
                exact hts.2.2.2.1 (hB0_pos_of hci hsj)
              · exact mul_pos (by linarith [hts.1]) hbw
            · rw [ite_eq_right hZt]; exact div_pos hbw hZ0
          · rw [ite_eq_right h3]; exact div_pos hbw hZ0

/-- Expected tilt improvement for Event 4 at row `i` summed over all senders `k ≠ i` with `0 < M k i`. -/
private lemma tilt_gain_event4 {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0)
    (hnn : ∀ a c, 0 ≤ M a c) (hcap : ∀ a c, M a c ≤ 1) (hcrit : Critical M)
    (i : Fin (b + 2)) :
    let μ := Reveal.gibbs (1 + M)
    (1 / 6) * ∑ k : Fin (b + 2),
      (if k ≠ i ∧ 0 < M k i then
        divPlus (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
          (arrowProb M k i) (moveProb M i - arrowProb M k i)
      else 0) ≤
    (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
      ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
        if i ∉ avail (hist ord i σ) then
          μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
        else 0 := by
  intro μ
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hcard_pos : (0 : ℝ) < (Fintype.card (Perm (Fin (b + 2))) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Perm (Fin (b + 2)))
  -- Swap `ord` and `σ`, and partition `σ` by `k = σ⁻¹ i` (note `i ∉ avail` implies `k ≠ i` and `μ σ > 0` implies `0 < M k i`)!
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin (b + 2), k ≠ i → 0 < M k i →
      (1 / 6) * divPlus (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
        (arrowProb M k i) (moveProb M i - arrowProb M k i) ≤
      (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ σ : Perm (Fin (b + 2)) with σ k = i, ∑ ord : Perm (Fin (b + 2)),
          if i ∉ avail (hist ord i σ) then
            μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
          else 0 := by
    intro k hki hMki
    have hc4 := edge_probs_constraints hsym hdiag hnn hcap hcrit hMki
    have hki_eq : arrowProb M i k = arrowProb M k i := arrowProb_symm hsym i k
    have hph : 0 ≤ moveProb M i - arrowProb M k i :=
      sub_nonneg.mpr (hki_eq ▸ arrowProb_le_moveProb hnn hki.symm)
    have hts := tilt_spec hc4.2.2.2.1.1 hc4.2.2.2.2.1.1 hc4.2.2.1.1.le hph
    set px := tiltPx (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
      (arrowProb M k i) (moveProb M i - arrowProb M k i)
    set py := tiltPy (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
      (arrowProb M k i) (moveProb M i - arrowProb M k i)
    have hf_pos : 0 < 1 - moveProb M i := one_sub_moveProb_pos hdiag hnn i
    have hper_σ : ∀ σ : Perm (Fin (b + 2)), σ k = i → 0 < μ σ →
        (if σ i = k then (1 / 6 : ℝ) * log px else (1 / 6 : ℝ) * log py) ≤
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ ord : Perm (Fin (b + 2)),
            if i ∉ avail (hist ord i σ) then
              log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))
            else 0 := by
      intro σ hσk hσ
      have hinv_i : σ⁻¹ i = k := by apply σ.injective; simpa using hσk.symm
      have hratio : ∀ ord : Perm (Fin (b + 2)), i ∉ avail (hist ord i σ) →
          log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)) =
          if k ∈ avail (hist ord i σ) then
            if σ i = k then
              log (1 + (1 - py) * (∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d) / arrowProb M k i)
            else log py
          else 0 := by
        intro ord hnot
        have hav := apply_mem_avail_hist ord i σ
        have hZ0 := baseZ_pos_of_gibbs hdiag hnn ord σ hσ i
        have hbw := baseWeight_pos_of_gibbs hdiag hnn hσ i
        obtain ⟨hs, _, _⟩ := senderOf_hist hnot
        rw [hinv_i] at hs
        have hbq : basePredQ M i (hist ord i σ) (σ i) = baseWeight M i (σ i) / ∑ d ∈ avail (hist ord i σ), baseWeight M i d := by
          simp [basePredQ, hav, hZ0]
        rw [hbq]
        rw [tiltedQ, ite_eq_right (not_not.mpr hav), ite_eq_right (not_le.mpr hZ0), ite_eq_left hnot, hs]
        dsimp only
        by_cases hkav : k ∈ avail (hist ord i σ)
        · have h4 : k ∈ avail (hist ord i σ) ∧ k ≠ i ∧ 0 < M k i := ⟨hkav, hki, hMki⟩
          rw [ite_eq_left h4, ite_eq_left hkav]
          have hwt_pos : 0 < (if σ i = k then baseWeight M i k + (1 - py) * ∑ d ∈ (avail (hist ord i σ)).erase k, baseWeight M i d
              else py * baseWeight M i (σ i)) := by
            have htq := tiltedQ_pos_of_gibbs hsym hdiag hnn hcap hcrit ord σ i hσ
            rw [tiltedQ, ite_eq_right (not_not.mpr hav), ite_eq_right (not_le.mpr hZ0), ite_eq_left hnot, hs] at htq
            dsimp only at htq
            rw [ite_eq_left h4] at htq
            exact pos_of_mul_pos_left htq (inv_nonneg.mpr hZ0.le)
          rw [Real.log_div hwt_pos.ne' hZ0.ne', Real.log_div hbw.ne' hZ0.ne', sub_sub_sub_cancel_right]
          by_cases hσik : σ i = k
          · rw [ite_eq_left hσik] at hwt_pos
            have hbwk_pos : 0 < baseWeight M i k := by rwa [hσik] at hbw
            rw [ite_eq_left hσik, ite_eq_left hσik, hσik]
            have hbwk : baseWeight M i k = arrowProb M k i / (1 - moveProb M i) := by
              simp [baseWeight, hki, hki_eq]
            have hv_eq : ∑ d ∈ (avail (hist ord i σ)).erase k, baseWeight M i d =
                (∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d) / (1 - moveProb M i) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hdi : d ≠ i := fun h => hnot (h ▸ (Finset.mem_erase.mp hd).2)
              simp [baseWeight, hdi]
            rw [← Real.log_div hwt_pos.ne' hbwk_pos.ne']
            congr 1
            rw [hbwk, hv_eq]
            field_simp [hf_pos.ne', hc4.2.2.1.1.ne']
          · rw [ite_eq_right hσik, ite_eq_right hσik]
            have hpy_pos : 0 < py := pos_of_mul_pos_left (by rwa [ite_eq_right hσik] at hwt_pos) hbw.le
            rw [Real.log_mul hpy_pos.ne' hbw.ne']; ring
        · have h4 : ¬ (k ∈ avail (hist ord i σ) ∧ k ≠ i ∧ 0 < M k i) := fun h => hkav h.1
          rw [ite_eq_right h4, ite_eq_right hkav, sub_self]
      by_cases hσik : σ i = k
      · rw [ite_eq_left hσik]
        -- Case `σ i = k` (and `σ k = i`): `k ∈ avail` ALWAYS since `σ⁻¹ k = i`!
        have hstep : ∀ ord : Perm (Fin (b + 2)),
            (if ord k < ord i then
              (if 0 < moveProb M i - arrowProb M k i then
                ((∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d) / (moveProb M i - arrowProb M k i)) * log px
              else 0)
            else 0) ≤
            (if i ∉ avail (hist ord i σ) then
              log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))
            else 0) := by
          intro ord
          have hnot_iff : i ∉ avail (hist ord i σ) ↔ ord k < ord i := by
            rw [mem_avail_hist_iff, hinv_i, not_le]
          by_cases hord : ord k < ord i
          · have hnot : i ∉ avail (hist ord i σ) := hnot_iff.mpr hord
            have hkav : k ∈ avail (hist ord i σ) := by
              rw [mem_avail_hist_iff]
              have : σ⁻¹ k = i := by apply σ.injective; simpa using hσik.symm
              rw [this]
            rw [ite_eq_left hord, ite_eq_left hnot, hratio ord hnot, ite_eq_left hkav, ite_eq_left hσik]
            split_ifs with hph_pos
            · have hv_nn : 0 ≤ ∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d :=
                Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun τ _ => hlaw.nonneg τ
              have hv_le : ∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d ≤ moveProb M i - arrowProb M k i := by
                have hsub : (avail (hist ord i σ)).erase k ⊆ (Finset.univ.erase i).erase k := fun d hd => by
                  obtain ⟨hdk, hdav⟩ := Finset.mem_erase.mp hd
                  exact Finset.mem_erase.mpr ⟨hdk, Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hdav), Finset.mem_univ _⟩⟩
                have htot : ∑ d ∈ (Finset.univ.erase i).erase k, arrowProb M i d = moveProb M i - arrowProb M k i := by
                  have h1 := Finset.add_sum_erase (Finset.univ.erase i) (arrowProb M i)
                    (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
                  rw [arrowProb_sum_ne hnn i, hki_eq] at h1; linarith
                rw [← htot]
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
                  Finset.sum_nonneg fun τ _ => hlaw.nonneg τ
              have hc_nn : 0 ≤ (1 - py) / arrowProb M k i := div_nonneg (by linarith [hts.2.2.1]) hc4.2.2.1.1.le
              have hch := log_one_add_chord hc_nn hv_nn hph_pos hv_le
              have hval : 1 + (1 - py) / arrowProb M k i * (moveProb M i - arrowProb M k i) = px := by
                have hsum := hts.2.2.2.2.1
                field_simp [hc4.2.2.1.1.ne']; linarith
              rw [hval] at hch
              have hmul : (1 - py) * (∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d) / arrowProb M k i =
                  (1 - py) / arrowProb M k i * ∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d := by ring
              rwa [hmul]
            · have hv_nn : 0 ≤ ∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d :=
                Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun τ _ => hlaw.nonneg τ
              exact Real.log_nonneg (by
                have : 0 ≤ (1 - py) * (∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d) / arrowProb M k i :=
                  div_nonneg (mul_nonneg (by linarith [hts.2.2.1]) hv_nn) hc4.2.2.1.1.le
                linarith)
          · rw [ite_eq_right hord, ite_eq_right (fun h => hord (hnot_iff.mp h))]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ord _ => hstep ord) (by positivity))
        by_cases hph_pos : 0 < moveProb M i - arrowProb M k i
        · simp only [hph_pos, ite_true]
          have hsum_ord : ∑ ord : Perm (Fin (b + 2)),
              (if ord k < ord i then
                (∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d) / (moveProb M i - arrowProb M k i) * log px
              else 0) =
              (∑ d ∈ (Finset.univ.erase i).erase k,
                arrowProb M i d * ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                  ord k < ord i ∧ ord i < ord (σ⁻¹ d)).card : ℝ)) / (moveProb M i - arrowProb M k i) * log px := by
            have hpull : ∀ ord : Perm (Fin (b + 2)),
                (if ord k < ord i then
                  (∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d) / (moveProb M i - arrowProb M k i) * log px
                else 0) =
                (if ord k < ord i then ∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d else 0) /
                  (moveProb M i - arrowProb M k i) * log px := fun ord => by split_ifs <;> ring
            simp_rw [hpull]
            rw [← Finset.sum_mul, ← Finset.sum_div]
            congr 2
            have hexp : ∀ ord : Perm (Fin (b + 2)),
                (if ord k < ord i then ∑ d ∈ (avail (hist ord i σ)).erase k, arrowProb M i d else 0) =
                ∑ d ∈ (Finset.univ.erase i).erase k,
                  if ord k < ord i ∧ ord i < ord (σ⁻¹ d) then arrowProb M i d else 0 := fun ord => by
              by_cases hord : ord k < ord i
              · rw [ite_eq_left hord]
                have hfilt : (avail (hist ord i σ)).erase k =
                    ((Finset.univ.erase i).erase k).filter (fun d => ord i < ord (σ⁻¹ d)) := by
                  ext d
                  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, mem_avail_hist_iff]
                  constructor
                  · rintro ⟨hdk, hle⟩
                    have hdi : d ≠ i := fun h => by rw [h, hinv_i] at hle; exact not_lt_of_ge hle hord
                    have hne_i : σ⁻¹ d ≠ i := fun h => hdk (by have := congrArg σ h; simpa [hσik] using this)
                    exact ⟨⟨hdk, hdi⟩, lt_of_le_of_ne hle (ord.injective.ne hne_i.symm)⟩
                  · rintro ⟨⟨hdk, _⟩, hlt⟩; exact ⟨hdk, hlt.le⟩
                rw [hfilt, Finset.sum_filter]
                exact Finset.sum_congr rfl fun d _ => by simp [hord]
              · rw [ite_eq_right hord]
                exact (Finset.sum_eq_zero fun d _ => by simp [hord]).symm
            simp_rw [hexp]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hsum_ord]
          have hcard_each : ∀ d ∈ (Finset.univ.erase i).erase k,
              ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                ord k < ord i ∧ ord i < ord (σ⁻¹ d)).card : ℝ) =
              (1 / 6) * (Fintype.card (Perm (Fin (b + 2))) : ℝ) := fun d hd => by
            have hdk : d ≠ k := (Finset.mem_erase.mp hd).1
            have hdi : d ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
            have h1 : k ≠ σ⁻¹ d := fun h => hdi (by have := congrArg σ h; simpa [hσk] using this.symm)
            have h2 : i ≠ σ⁻¹ d := fun h => hdk (by have := congrArg σ h; simpa [hσik] using this.symm)
            have hc := card_ord_lt3 hki h1 h2
            rw [div_eq_iff hcard_pos.ne'] at hc; exact hc
          rw [Finset.sum_congr rfl fun d hd => by rw [hcard_each d hd], ← Finset.sum_mul]
          have htot : ∑ d ∈ (Finset.univ.erase i).erase k, arrowProb M i d = moveProb M i - arrowProb M k i := by
            have h1 := Finset.add_sum_erase (Finset.univ.erase i) (arrowProb M i)
              (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
            rw [arrowProb_sum_ne hnn i, hki_eq] at h1; linarith
          rw [htot]
          field_simp [hcard_pos.ne', hph_pos.ne']
          exact le_rfl
        · have hph0 : moveProb M i - arrowProb M k i = 0 := le_antisymm (not_lt.mp hph_pos) hph
          have hpx1 : px = 1 := by
            dsimp only [px, tiltPx]
            rw [hph0, mul_zero]
            have hle : (0 : ℝ) ≤ (arrowProb M k i - doubleArrowProb M k i) * arrowProb M k i :=
              mul_nonneg hc4.2.2.2.2.1.1 hc4.2.2.1.1.le
            simp [hle]
          rw [hpx1, Real.log_one, mul_zero]
          simp [hph_pos]
      · -- Case `σ i ≠ k` (and `σ k = i`)
        rw [ite_eq_right hσik]
        have hstep : ∀ ord : Perm (Fin (b + 2)),
            (if i ∉ avail (hist ord i σ) then
              log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))
            else 0) =
            if ord k < ord i ∧ ord i < ord (σ⁻¹ k) then log py else 0 := fun ord => by
          have hnot_iff : i ∉ avail (hist ord i σ) ↔ ord k < ord i := by
            rw [mem_avail_hist_iff, hinv_i, not_le]
          have hkav_iff : k ∈ avail (hist ord i σ) ↔ ord i < ord (σ⁻¹ k) := by
            rw [mem_avail_hist_iff]
            have hne_ik : i ≠ σ⁻¹ k := fun h => hσik (by have := congrArg σ h; simpa using this)
            exact ⟨fun h => lt_of_le_of_ne h (ord.injective.ne hne_ik), fun h => h.le⟩
          by_cases h1 : ord k < ord i
          · rw [ite_eq_left (hnot_iff.mpr h1), hratio ord (hnot_iff.mpr h1), ite_eq_right hσik]
            by_cases h2 : ord i < ord (σ⁻¹ k)
            · rw [ite_eq_left (hkav_iff.mpr h2), ite_eq_left ⟨h1, h2⟩]
            · rw [ite_eq_right (fun h => h2 (hkav_iff.mp h)), ite_eq_right (fun h => h2 h.2)]
          · rw [ite_eq_right (fun h => h1 (hnot_iff.mp h)), ite_eq_right (fun h => h1 h.1)]
        simp_rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h1 : k ≠ σ⁻¹ k := fun h => hki (by have := congrArg σ h; simpa [hσk] using this.symm)
        have h2 : i ≠ σ⁻¹ k := fun h => hσik (by have := congrArg σ h; simpa using this)
        have hc := card_ord_lt3 hki h1 h2
        have hcf : ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
            ord k < ord i ∧ ord i < ord (σ⁻¹ k)).card : ℝ) =
            (1 / 6) * (Fintype.card (Perm (Fin (b + 2))) : ℝ) := (div_eq_iff hcard_pos.ne').mp hc
        rw [hcf]
        exact le_of_eq (by field_simp [hcard_pos.ne'])
    -- Multiply `hper_σ` by `μ σ ≥ 0` and sum over `σ` with `σ k = i`!
    have hsum_σ :
        ∑ σ : Perm (Fin (b + 2)) with σ k = i,
          μ σ * (if σ i = k then (1 / 6 : ℝ) * log px else (1 / 6 : ℝ) * log py) ≤
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ σ : Perm (Fin (b + 2)) with σ k = i, ∑ ord : Perm (Fin (b + 2)),
            if i ∉ avail (hist ord i σ) then
              μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ hσ => ?_
      have hσk : σ k = i := (Finset.mem_filter.mp hσ).2
      rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ_pos
      · have hμ0 : μ σ = 0 := h0.symm
        simp [hμ0]
      · have hle := mul_le_mul_of_nonneg_left (hper_σ σ hσk hσ_pos) hσ_pos.le
        have hrhs : μ σ * ((1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
            ∑ ord : Perm (Fin (b + 2)),
              if i ∉ avail (hist ord i σ) then
                log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))
              else 0) =
            (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
              ∑ ord : Perm (Fin (b + 2)),
                if i ∉ avail (hist ord i σ) then
                  μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
                else 0 := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun ord _ => by split_ifs <;> ring
        exact hle.trans_eq hrhs
    have hlhs_eq :
        ∑ σ : Perm (Fin (b + 2)) with σ k = i,
          μ σ * (if σ i = k then (1 / 6 : ℝ) * log px else (1 / 6 : ℝ) * log py) =
        (1 / 6) * divPlus (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
          (arrowProb M k i) (moveProb M i - arrowProb M k i) := by
      have hsplit : ∀ σ : Perm (Fin (b + 2)),
          μ σ * (if σ i = k then (1 / 6 : ℝ) * log px else (1 / 6 : ℝ) * log py) =
          (if σ i = k then μ σ * ((1 / 6) * log px) else 0) +
          (if σ i ≠ k then μ σ * ((1 / 6) * log py) else 0) := fun σ => by
        by_cases h : σ i = k <;> simp [h]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_filter,
        ← Finset.sum_mul]
      have hXeq : (∑ σ : Perm (Fin (b + 2)) with σ k = i ∧ σ i ≠ k, μ σ) =
          arrowProb M k i - doubleArrowProb M k i := by
        have h1 : arrowProb M k i =
            (∑ σ : Perm (Fin (b + 2)) with σ k = i ∧ σ i = k, μ σ) +
            (∑ σ : Perm (Fin (b + 2)) with σ k = i ∧ σ i ≠ k, μ σ) := by
          unfold arrowProb; rw [← Finset.sum_union]
          · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
          · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.2 h1.2
        unfold doubleArrowProb; linarith
      rw [hXeq]
      change doubleArrowProb M k i * ((1 / 6) * log px) +
        (arrowProb M k i - doubleArrowProb M k i) * ((1 / 6) * log py) = _
      rw [← hts.2.2.2.2.2]; ring
    exact hlhs_eq.ge.trans hsum_σ
  -- Sum `hinner` over `k` and compare with the full sum over `σ`!
  have hsum_k :
      (1 / 6) * ∑ k : Fin (b + 2),
        (if k ≠ i ∧ 0 < M k i then
          divPlus (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
            (arrowProb M k i) (moveProb M i - arrowProb M k i)
        else 0) ≤
      (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ k : Fin (b + 2),
          if k ≠ i ∧ 0 < M k i then
            ∑ σ : Perm (Fin (b + 2)) with σ k = i, ∑ ord : Perm (Fin (b + 2)),
              if i ∉ avail (hist ord i σ) then
                μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
              else 0
          else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · exact hinner k hk.1 hk.2
    · simp
  refine hsum_k.trans_eq ?_
  congr 1
  -- Partition `Perm (Fin (b + 2))` by `k = σ⁻¹ i` (zero outside `k ≠ i ∧ 0 < M k i`!)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin (b + 2)) => σ⁻¹ i)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfib : (Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ⁻¹ i = k) =
      Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ k = i := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by rw [← h]; simp, fun h => by apply σ.injective; simpa using h.symm⟩
  rw [hfib]
  by_cases hk : k ≠ i ∧ 0 < M k i
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk]
    symm
    refine Finset.sum_eq_zero fun σ hσ => Finset.sum_eq_zero fun ord _ => ?_
    have hσk : σ k = i := (Finset.mem_filter.mp hσ).2
    by_cases hnot : i ∉ avail (hist ord i σ)
    · rw [ite_eq_left hnot]
      have hμ0 : μ σ = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (hlaw.nonneg σ) (Ne.symm hne)
        have hsup := hlaw.supported σ hpos k
        rw [hσk] at hsup
        have hki : k ≠ i := fun h => by
          have : σ⁻¹ i = i := by apply σ.injective; simpa [h] using hσk.symm
          exact hnot ((mem_avail_hist_iff ord i σ i).mpr (by rw [this]))
        simp only [Matrix.add_apply, Matrix.one_apply_ne hki, zero_add] at hsup
        exact hk ⟨hki, hsup⟩
      simp [hμ0]
    · rw [ite_eq_right hnot]

/-- Expected tilt improvement for Events 1, 2, 3 at row `i` when `domNb M i = some j`. -/
private lemma tilt_gain_events123 {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0)
    (hnn : ∀ a c, 0 ≤ M a c) (hcap : ∀ a c, M a c ≤ 1) (hcrit : Critical M)
    (i : Fin (b + 2)) :
    let μ := Reveal.gibbs (1 + M)
    (1 / 6) * ∑ j : Fin (b + 2),
      (if i ≠ j ∧ 0 < M i j ∧ 2 * arrowProb M i j > moveProb M i then
        divPlus (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
          (arrowProb M i j) (1 - moveProb M i) +
        divPlus (doubleFixProb M i j) (1 - moveProb M j - doubleFixProb M i j)
          (1 - moveProb M i) (moveProb M i - arrowProb M i j) +
        divPlus (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
          (moveProb M i - arrowProb M i j) (1 - moveProb M i)
      else 0) ≤
    (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
      ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
        if i ∈ avail (hist ord i σ) then
          μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
        else 0 := by
  intro μ
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hcard_pos : (0 : ℝ) < (Fintype.card (Perm (Fin (b + 2))) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Perm (Fin (b + 2)))
  cases hd : domNb M i with
  | none =>
    -- No neighbor satisfies `2 * h > p`, so LHS = 0 and RHS = 0!
    have hlhs0 : ∑ j : Fin (b + 2),
        (if i ≠ j ∧ 0 < M i j ∧ 2 * arrowProb M i j > moveProb M i then
          divPlus (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
            (arrowProb M i j) (1 - moveProb M i) +
          divPlus (doubleFixProb M i j) (1 - moveProb M j - doubleFixProb M i j)
            (1 - moveProb M i) (moveProb M i - arrowProb M i j) +
          divPlus (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
            (moveProb M i - arrowProb M i j) (1 - moveProb M i)
        else 0) = 0 := Finset.sum_eq_zero fun j _ => by
      rw [ite_eq_right]; rintro ⟨hne, hM, h2⟩
      have := (domNb_eq_some_iff hnn).mpr ⟨hne.symm, hM, h2⟩
      rw [hd] at this; cases this
    have hrhs0 : ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
        (if i ∈ avail (hist ord i σ) then
          μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
        else 0) = 0 := Finset.sum_eq_zero fun ord _ => Finset.sum_eq_zero fun σ _ => by
      split_ifs with hiav
      · rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
        · have hμ0 : μ σ = 0 := h0.symm
          simp [hμ0]
        · have hav := apply_mem_avail_hist ord i σ
          have hZ0 := baseZ_pos_of_gibbs hdiag hnn ord σ hσ i
          have heq : tiltedQ M i (hist ord i σ) (σ i) = basePredQ M i (hist ord i σ) (σ i) := by
            simp [tiltedQ, basePredQ, hav, not_le.mpr hZ0, hZ0, hiav, hd]
          rw [heq, sub_self, mul_zero]
      · rfl
    rw [hlhs0, hrhs0, mul_zero, mul_zero]
  | some j =>
    have hj := (domNb_eq_some_iff hnn).mp hd
    have hij : i ≠ j := hj.1.symm
    have hc' := edge_probs_constraints hsym hdiag hnn hcap hcrit hj.2.1
    have hph : 0 ≤ moveProb M i - arrowProb M i j := sub_nonneg.mpr (arrowProb_le_moveProb hnn hij)
    have hf_pos : 0 < 1 - moveProb M i := one_sub_moveProb_pos hdiag hnn i
    set p := moveProb M i; set q := moveProb M j; set h := arrowProb M i j
    set δ := doubleFixProb M i j; set z := doubleArrowProb M i j
    set X := h - z; set B₀ := 1 - p - δ; set A₀ := 1 - q - δ
    have hlhs_single :
        ∑ k : Fin (b + 2),
          (if i ≠ k ∧ 0 < M i k ∧ 2 * arrowProb M i k > moveProb M i then
            divPlus (arrowProb M i k - doubleArrowProb M i k) (1 - moveProb M i - doubleFixProb M i k)
              (arrowProb M i k) (1 - moveProb M i) +
            divPlus (doubleFixProb M i k) (1 - moveProb M k - doubleFixProb M i k)
              (1 - moveProb M i) (moveProb M i - arrowProb M i k) +
            divPlus (arrowProb M i k - doubleArrowProb M i k) (1 - moveProb M i - doubleFixProb M i k)
              (moveProb M i - arrowProb M i k) (1 - moveProb M i)
          else 0) =
        divPlus X B₀ h (1 - p) + divPlus δ A₀ (1 - p) (p - h) + divPlus X B₀ (p - h) (1 - p) := by
      rw [Finset.sum_eq_single j]
      · simp [hij, hj.2.1, hj.2.2, X, B₀, A₀, p, q, h, δ, z]
      · intro k _ hkj
        rw [ite_eq_right]; rintro ⟨hik, hMk, h2k⟩
        exact hkj (domNb_unique hnn hik.symm hj.1 h2k hj.2.2)
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hlhs_single]
    -- Partition the RHS (`i ∈ avail H`) into 3 pairwise-disjoint events E1, E2, E3 (0 outside)!
    let E1 (ord σ : Perm (Fin (b + 2))) : Prop :=
      i ∈ avail (hist ord i σ) ∧ j ∈ avail (hist ord i σ) ∧ (hist ord i σ j).isSome
    let E2 (ord σ : Perm (Fin (b + 2))) : Prop :=
      i ∈ avail (hist ord i σ) ∧ hist ord i σ j = some j
    let E3 (ord σ : Perm (Fin (b + 2))) : Prop :=
      i ∈ avail (hist ord i σ) ∧ j ∉ avail (hist ord i σ) ∧ hist ord i σ j = none
    have hsplit_rhs : ∀ ord σ : Perm (Fin (b + 2)),
        (if i ∈ avail (hist ord i σ) then
          μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
        else 0) =
        (if E1 ord σ then μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) else 0) +
        (if E2 ord σ then μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) else 0) +
        (if E3 ord σ then μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) else 0) := by
      intro ord σ
      by_cases hiav : i ∈ avail (hist ord i σ)
      · have hnot12 : ¬ (E1 ord σ ∧ E2 ord σ) := fun ⟨h1, h2⟩ => by
          have hjnot : j ∉ avail (hist ord i σ) := fun hav => by
            have := (Finset.mem_filter.mp hav).2 j; exact this h2.2
          exact hjnot h1.2.1
        have hnot13 : ¬ (E1 ord σ ∧ E3 ord σ) := fun ⟨h1, h3⟩ => h3.2.1 h1.2.1
        have hnot23 : ¬ (E2 ord σ ∧ E3 ord σ) := fun ⟨h2, h3⟩ => by
          have h22 := h2.2; rw [h3.2.2] at h22; cases h22
        by_cases h1 : E1 ord σ
        · have h2 : ¬ E2 ord σ := fun h => hnot12 ⟨h1, h⟩
          have h3 : ¬ E3 ord σ := fun h => hnot13 ⟨h1, h⟩
          simp [hiav, h1, h2, h3]
        · by_cases h2 : E2 ord σ
          · have h3 : ¬ E3 ord σ := fun h => hnot23 ⟨h2, h⟩
            simp [hiav, h1, h2, h3]
          · by_cases h3 : E3 ord σ
            · simp [hiav, h1, h2, h3]
            · simp only [hiav, h1, h2, h3, ite_true, ite_false, add_zero]
              rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
              · have hμ0 : μ σ = 0 := h0.symm
                simp [hμ0]
              · have hav := apply_mem_avail_hist ord i σ
                have hZ0 := baseZ_pos_of_gibbs hdiag hnn ord σ hσ i
                have hn1 : ¬ (j ∈ avail (hist ord i σ) ∧ (hist ord i σ j).isSome) := fun h => h1 ⟨hiav, h⟩
                have hn2 : ¬ (hist ord i σ j = some j) := fun h => h2 ⟨hiav, h⟩
                have hn3 : ¬ (j ∉ avail (hist ord i σ) ∧ hist ord i σ j = none) := fun h => h3 ⟨hiav, h⟩
                have heq : tiltedQ M i (hist ord i σ) (σ i) = basePredQ M i (hist ord i σ) (σ i) := by
                  simp [tiltedQ, basePredQ, hav, not_le.mpr hZ0, hZ0, hiav, hd, hn1, hn2, hn3]
                rw [heq, sub_self, mul_zero]
      · simp [E1, E2, E3, hiav]
    simp_rw [hsplit_rhs, Finset.sum_add_distrib, mul_add]
    -- Prove the 3 individual bounds for E1, E2, E3!
    have hE1 : (1 / 6) * divPlus X B₀ h (1 - p) ≤
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
            if E1 ord σ then
              μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
            else 0 := by
      set px := tiltPx X B₀ h (1 - p)
      set py := tiltPy X B₀ h (1 - p)
      have hts := tilt_spec hc'.2.2.2.2.1.1 hc'.2.2.2.2.1.2.1 hc'.2.2.1.1.le hf_pos.le
      rw [Finset.sum_comm, Finset.mul_sum]
      have hper_σ : ∀ σ : Perm (Fin (b + 2)),
          (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
            ∑ ord : Perm (Fin (b + 2)),
              (if E1 ord σ then
                μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
              else 0) =
          (if σ i = j ∧ σ j ≠ i then μ σ * ((1 / 6) * log px)
           else if σ i = i ∧ σ j ≠ j then μ σ * ((1 / 6) * log py) else 0) := by
        intro σ
        rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
        · have hμ0 : μ σ = 0 := h0.symm
          simp [hμ0]
        · have hlog : ∀ ord : Perm (Fin (b + 2)), E1 ord σ →
              log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)) =
              if σ i = j then log px else if σ i = i then log py else 0 := fun ord h1 => by
            have hav := apply_mem_avail_hist ord i σ
            have hZ0 := baseZ_pos_of_gibbs hdiag hnn ord σ hσ i
            have hbw := baseWeight_pos_of_gibbs hdiag hnn hσ i
            have hbq : basePredQ M i (hist ord i σ) (σ i) =
                baseWeight M i (σ i) / ∑ d ∈ avail (hist ord i σ), baseWeight M i d := by
              simp [basePredQ, hav, hZ0]
            have htq_pos := tiltedQ_pos_of_gibbs hsym hdiag hnn hcap hcrit ord σ i hσ
            rw [hbq]
            rw [tiltedQ, ite_eq_right (not_not.mpr hav), ite_eq_right (not_le.mpr hZ0),
              ite_eq_right (not_not.mpr h1.1), hd] at htq_pos ⊢
            dsimp only at htq_pos ⊢
            rw [ite_eq_left h1.2] at htq_pos ⊢
            have hwt_pos : 0 < (if σ i = j then px * baseWeight M i j
                else if σ i = i then py * baseWeight M i i else baseWeight M i (σ i)) :=
              pos_of_mul_pos_left htq_pos (inv_nonneg.mpr hZ0.le)
            rw [Real.log_div hwt_pos.ne' hZ0.ne', Real.log_div hbw.ne' hZ0.ne', sub_sub_sub_cancel_right]
            by_cases hσij : σ i = j
            · have hbwj_pos : 0 < baseWeight M i j := by rwa [hσij] at hbw
              rw [ite_eq_left hσij, ite_eq_left hσij, hσij]
              rw [Real.log_mul (by linarith [hts.1] : px ≠ 0) hbwj_pos.ne']; ring
            · rw [ite_eq_right hσij, ite_eq_right hσij]
              by_cases hσii : σ i = i
              · have hbwi_pos : 0 < baseWeight M i i := by rwa [hσii] at hbw
                rw [ite_eq_left hσii, ite_eq_left hσii, hσii]
                have hpy_pos : 0 < py := pos_of_mul_pos_left
                  (by simpa [hσij, hσii, hij] using hwt_pos) hbwi_pos.le
                rw [Real.log_mul hpy_pos.ne' hbwi_pos.ne']; ring
              · rw [ite_eq_right hσii, ite_eq_right hσii, sub_self]
          have hE1_iff : ∀ ord : Perm (Fin (b + 2)), E1 ord σ ↔
              ord j < ord i ∧ ord i ≤ ord (σ⁻¹ i) ∧ ord i ≤ ord (σ⁻¹ j) := fun ord => by
            simp only [E1, mem_avail_hist_iff, hist]
            constructor
            · rintro ⟨h1, h2, h3⟩
              by_cases hji : ord j < ord i
              · exact ⟨hji, h1, h2⟩
              · rw [ite_eq_right hji] at h3; exact Bool.noConfusion h3
            · rintro ⟨hji, h1, h2⟩; exact ⟨h1, h2, by simp [hji]⟩
          by_cases hc1 : σ i = j ∧ σ j ≠ i
          · rw [ite_eq_left hc1]
            have hinv_j : σ⁻¹ j = i := by apply σ.injective; simpa using hc1.1.symm
            have hne1 : j ≠ σ⁻¹ i := fun h => hc1.2 (by have := congrArg σ h; simpa using this)
            have hne2 : i ≠ σ⁻¹ i := fun h => hij.symm (by have := congrArg σ h; simpa [hc1.1] using this)
            have hterm : ∀ ord : Perm (Fin (b + 2)),
                (if E1 ord σ then
                  μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
                else 0) = if ord j < ord i ∧ ord i < ord (σ⁻¹ i) then μ σ * log px else 0 := fun ord => by
              by_cases h1 : E1 ord σ
              · rw [ite_eq_left h1, hlog ord h1, ite_eq_left hc1.1]
                obtain ⟨hji, hle, _⟩ := (hE1_iff ord).mp h1
                rw [ite_eq_left ⟨hji, lt_of_le_of_ne hle (ord.injective.ne hne2)⟩]
              · rw [ite_eq_right h1]
                have hn : ¬ (ord j < ord i ∧ ord i < ord (σ⁻¹ i)) := fun ⟨ha, hb⟩ =>
                  h1 ((hE1_iff ord).mpr ⟨ha, hb.le, by rw [hinv_j]⟩)
                rw [ite_eq_right hn]
            simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard := card_ord_lt3 hij.symm hne1 hne2
            have hcf : ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                ord j < ord i ∧ ord i < ord (σ⁻¹ i)).card : ℝ) =
                (1 / 6) * (Fintype.card (Perm (Fin (b + 2))) : ℝ) := (div_eq_iff hcard_pos.ne').mp hcard
            rw [hcf]; field_simp [hcard_pos.ne']
          · rw [ite_eq_right hc1]
            by_cases hc2 : σ i = i ∧ σ j ≠ j
            · rw [ite_eq_left hc2]
              have hinv_i : σ⁻¹ i = i := by apply σ.injective; simpa using hc2.1.symm
              have hne1 : j ≠ σ⁻¹ j := fun h => hc2.2 (by have := congrArg σ h; simpa using this)
              have hne2 : i ≠ σ⁻¹ j := fun h => hij (by have := congrArg σ h; simpa [hc2.1] using this)
              have hterm : ∀ ord : Perm (Fin (b + 2)),
                  (if E1 ord σ then
                    μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
                  else 0) = if ord j < ord i ∧ ord i < ord (σ⁻¹ j) then μ σ * log py else 0 := fun ord => by
                by_cases h1 : E1 ord σ
                · rw [ite_eq_left h1, hlog ord h1, ite_eq_right (hc2.1.symm ▸ hij), ite_eq_left hc2.1]
                  obtain ⟨hji, _, hle⟩ := (hE1_iff ord).mp h1
                  rw [ite_eq_left ⟨hji, lt_of_le_of_ne hle (ord.injective.ne hne2)⟩]
                · rw [ite_eq_right h1]
                  have hn : ¬ (ord j < ord i ∧ ord i < ord (σ⁻¹ j)) := fun ⟨ha, hb⟩ =>
                    h1 ((hE1_iff ord).mpr ⟨ha, by rw [hinv_i], hb.le⟩)
                  rw [ite_eq_right hn]
              simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hcard := card_ord_lt3 hij.symm hne1 hne2
              have hcf : ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                  ord j < ord i ∧ ord i < ord (σ⁻¹ j)).card : ℝ) =
                  (1 / 6) * (Fintype.card (Perm (Fin (b + 2))) : ℝ) := (div_eq_iff hcard_pos.ne').mp hcard
              rw [hcf]; field_simp [hcard_pos.ne']
            · rw [ite_eq_right hc2]
              refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ord _ => ?_)
              by_cases h1 : E1 ord σ
              · rw [ite_eq_left h1, hlog ord h1]
                obtain ⟨hji, hi1, hj1⟩ := (hE1_iff ord).mp h1
                have hnotj : σ i ≠ j := fun h => by
                  have hσji : σ j = i := by
                    by_contra hne; exact hc1 ⟨h, hne⟩
                  have : σ⁻¹ i = j := by apply σ.injective; simpa using hσji.symm
                  rw [this] at hi1; exact not_lt_of_ge hi1 hji
                have hnoti : σ i ≠ i := fun h => by
                  have hσjj : σ j = j := by
                    by_contra hne; exact hc2 ⟨h, hne⟩
                  have : σ⁻¹ j = j := by apply σ.injective; simpa using hσjj.symm
                  rw [this] at hj1; exact not_lt_of_ge hj1 hji
                rw [ite_eq_right hnotj, ite_eq_right hnoti, mul_zero]
              · rw [ite_eq_right h1]
      rw [Finset.sum_congr rfl fun σ _ => hper_σ σ]
      have hsplit2 : ∀ σ : Perm (Fin (b + 2)),
          (if σ i = j ∧ σ j ≠ i then μ σ * ((1 / 6) * log px)
           else if σ i = i ∧ σ j ≠ j then μ σ * ((1 / 6) * log py) else 0) =
          (if σ i = j ∧ σ j ≠ i then μ σ * ((1 / 6) * log px) else 0) +
          (if σ i = i ∧ σ j ≠ j then μ σ * ((1 / 6) * log py) else 0) := fun σ => by
        by_cases h1 : σ i = j ∧ σ j ≠ i
        · have h2 : ¬ (σ i = i ∧ σ j ≠ j) := fun h => hij (h.1.symm.trans h1.1)
          rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
        · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
      simp_rw [hsplit2, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
      have hXeq : (∑ σ : Perm (Fin (b + 2)) with σ i = j ∧ σ j ≠ i, μ σ) = X := by
        have h1 : arrowProb M i j =
            (∑ σ : Perm (Fin (b + 2)) with σ i = j ∧ σ j = i, μ σ) +
            (∑ σ : Perm (Fin (b + 2)) with σ i = j ∧ σ j ≠ i, μ σ) := by
          unfold arrowProb; rw [← Finset.sum_union]
          · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
          · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.2 h1.2
        change _ = arrowProb M i j - doubleArrowProb M i j; unfold doubleArrowProb; linarith
      have hBeq : (∑ σ : Perm (Fin (b + 2)) with σ i = i ∧ σ j ≠ j, μ σ) = B₀ := by
        have h1 : Reveal.home μ i =
            (∑ σ : Perm (Fin (b + 2)) with σ i = i ∧ σ j = j, μ σ) +
            (∑ σ : Perm (Fin (b + 2)) with σ i = i ∧ σ j ≠ j, μ σ) := by
          unfold Reveal.home; rw [← Finset.sum_union]
          · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
          · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.2 h1.2
        change _ = 1 - moveProb M i - doubleFixProb M i j; unfold moveProb doubleFixProb; linarith
      rw [hXeq, hBeq, ← hts.2.2.2.2.2]; exact le_of_eq (by ring)
    -- Event 2 bound
    have hE2 : (1 / 6) * divPlus δ A₀ (1 - p) (p - h) ≤
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
            if E2 ord σ then
              μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
            else 0 := by
      set px := tiltPx δ A₀ (1 - p) (p - h)
      set py := tiltPy δ A₀ (1 - p) (p - h)
      have hts := tilt_spec (hc'.2.2.2.1.1.trans hc'.2.2.2.1.2.1) hc'.2.2.2.2.1.2.2.1 hf_pos.le hph
      rw [Finset.sum_comm, Finset.mul_sum]
      have hper_σ : ∀ σ : Perm (Fin (b + 2)),
          (if σ i = i ∧ σ j = j then μ σ * ((1 / 6) * log px)
           else if σ i ≠ i ∧ σ j = j then μ σ * ((1 / 6) * log py) else 0) ≤
          (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
            ∑ ord : Perm (Fin (b + 2)),
              (if E2 ord σ then
                μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
              else 0) := by
        intro σ
        rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
        · have hμ0 : μ σ = 0 := h0.symm
          simp [hμ0]
        · have hlog : ∀ ord : Perm (Fin (b + 2)), E2 ord σ →
              log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)) =
              if σ i = i then
                log (1 + (1 - py) * (∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d) / (1 - p))
              else log py := fun ord h2 => by
            have hav := apply_mem_avail_hist ord i σ
            have hZ0 := baseZ_pos_of_gibbs hdiag hnn ord σ hσ i
            have hbw := baseWeight_pos_of_gibbs hdiag hnn hσ i
            have hbq : basePredQ M i (hist ord i σ) (σ i) =
                baseWeight M i (σ i) / ∑ d ∈ avail (hist ord i σ), baseWeight M i d := by
              simp [basePredQ, hav, hZ0]
            have hn1 : ¬ (j ∈ avail (hist ord i σ) ∧ (hist ord i σ j).isSome) := fun h =>
              (Finset.mem_filter.mp h.1).2 j h2.2
            have htq_pos := tiltedQ_pos_of_gibbs hsym hdiag hnn hcap hcrit ord σ i hσ
            rw [hbq]
            rw [tiltedQ, ite_eq_right (not_not.mpr hav), ite_eq_right (not_le.mpr hZ0),
              ite_eq_right (not_not.mpr h2.1), hd] at htq_pos ⊢
            dsimp only at htq_pos ⊢
            rw [ite_eq_right hn1, ite_eq_left h2.2] at htq_pos ⊢
            have hwt_pos : 0 < (if σ i = i then 1 + (1 - py) * ∑ d ∈ (avail (hist ord i σ)).erase i, baseWeight M i d
                else py * baseWeight M i (σ i)) :=
              pos_of_mul_pos_left htq_pos (inv_nonneg.mpr hZ0.le)
            rw [Real.log_div hwt_pos.ne' hZ0.ne', Real.log_div hbw.ne' hZ0.ne', sub_sub_sub_cancel_right]
            by_cases hσii : σ i = i
            · rw [ite_eq_left hσii, ite_eq_left hσii]
              have hbwi : baseWeight M i (σ i) = 1 := by simp [baseWeight, hσii]
              have hv_eq : ∑ d ∈ (avail (hist ord i σ)).erase i, baseWeight M i d =
                  (∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d) / (1 - p) := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun d hd => by simp [baseWeight, (Finset.mem_erase.mp hd).1, p]
              rw [hbwi, Real.log_one, sub_zero, hv_eq]; ring_nf
            · rw [ite_eq_right hσii, ite_eq_right hσii]
              have hpy_pos : 0 < py := pos_of_mul_pos_left (by rwa [ite_eq_right hσii] at hwt_pos) hbw.le
              rw [Real.log_mul hpy_pos.ne' hbw.ne']; ring
          have hE2_iff : ∀ ord : Perm (Fin (b + 2)), E2 ord σ ↔
              ord i ≤ ord (σ⁻¹ i) ∧ ord j < ord i ∧ σ j = j := fun ord => by
            simp only [E2, mem_avail_hist_iff, hist]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hji : ord j < ord i
              · rw [ite_eq_left hji] at h2; exact ⟨h1, hji, Option.some.inj h2⟩
              · rw [ite_eq_right hji] at h2; cases h2
            · rintro ⟨h1, hji, hσj⟩; exact ⟨h1, by simp [hji, hσj]⟩
          by_cases hc1 : σ i = i ∧ σ j = j
          · rw [ite_eq_left hc1]
            have hinv_i : σ⁻¹ i = i := by apply σ.injective; simpa using hc1.1.symm
            have hinv_j : σ⁻¹ j = j := by apply σ.injective; simpa using hc1.2.symm
            have hstep : ∀ ord : Perm (Fin (b + 2)),
                (if ord j < ord i then
                  if 0 < p - h then
                    μ σ * (((∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d) / (p - h)) * log px)
                  else 0
                else 0) ≤
                (if E2 ord σ then
                  μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
                else 0) := fun ord => by
              by_cases hji : ord j < ord i
              · have h2 : E2 ord σ := (hE2_iff ord).mpr ⟨by rw [hinv_i], hji, hc1.2⟩
                rw [ite_eq_left hji, ite_eq_left h2, hlog ord h2, ite_eq_left hc1.1]
                have hμ_nn : 0 ≤ μ σ := hσ.le
                split_ifs with hph_pos
                · refine mul_le_mul_of_nonneg_left ?_ hμ_nn
                  have hv_nn : 0 ≤ ∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d :=
                    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun τ _ => hlaw.nonneg τ
                  have hv_le : ∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d ≤ p - h := by
                    have hsub : (avail (hist ord i σ)).erase i ⊆ (Finset.univ.erase i).erase j := fun d hd => by
                      obtain ⟨hdi, hdav⟩ := Finset.mem_erase.mp hd
                      refine Finset.mem_erase.mpr ⟨fun hdj => ?_, Finset.mem_erase.mpr ⟨hdi, Finset.mem_univ _⟩⟩
                      have := (mem_avail_hist_iff ord i σ d).mp hdav
                      rw [hdj, hinv_j] at this; exact not_lt_of_ge this hji
                    have htot : ∑ d ∈ (Finset.univ.erase i).erase j, arrowProb M i d = p - h := by
                      have h1 := Finset.add_sum_erase (Finset.univ.erase i) (arrowProb M i)
                        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
                      rw [arrowProb_sum_ne hnn i] at h1; linarith
                    rw [← htot]
                    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
                      Finset.sum_nonneg fun τ _ => hlaw.nonneg τ
                  have hf_p_nn : 0 ≤ 1 - p := hf_pos.le
                  have h1py_nn : 0 ≤ 1 - py := by linarith [hts.2.2.1]
                  have hch := log_one_add_chord (div_nonneg h1py_nn hf_p_nn) hv_nn hph_pos hv_le
                  have hval : 1 + (1 - py) / (1 - p) * (p - h) = px := by
                    have hsum := hts.2.2.2.2.1
                    field_simp [hf_pos.ne']; linarith
                  rw [hval] at hch
                  have hmul : (1 - py) * (∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d) / (1 - p) =
                      (1 - py) / (1 - p) * ∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d := by ring
                  rwa [hmul]
                · refine mul_nonneg hμ_nn (Real.log_nonneg (by
                    have : 0 ≤ (1 - py) * (∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d) / (1 - p) :=
                      div_nonneg (mul_nonneg (by linarith [hts.2.2.1])
                        (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun τ _ => hlaw.nonneg τ)) hf_pos.le
                    linarith))
              · rw [ite_eq_right hji, ite_eq_right (fun h => hji ((hE2_iff ord).mp h).2.1)]
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ord _ => hstep ord) (by positivity))
            by_cases hph_pos : 0 < p - h
            · simp only [hph_pos, ite_true]
              have hsum_ord : ∑ ord : Perm (Fin (b + 2)),
                  (if ord j < ord i then
                    μ σ * (((∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d) / (p - h)) * log px)
                  else 0) =
                  μ σ * ((∑ d ∈ (Finset.univ.erase i).erase j,
                    arrowProb M i d * ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                      ord j < ord i ∧ ord i < ord (σ⁻¹ d)).card : ℝ)) / (p - h) * log px) := by
                have hpull : ∀ ord : Perm (Fin (b + 2)),
                    (if ord j < ord i then μ σ * (((∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d) / (p - h)) * log px) else 0) =
                    μ σ * ((if ord j < ord i then ∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d else 0) / (p - h) * log px) :=
                  fun ord => by split_ifs <;> ring
                simp_rw [hpull]
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
                congr 3
                have hexp : ∀ ord : Perm (Fin (b + 2)),
                    (if ord j < ord i then ∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d else 0) =
                    ∑ d ∈ (Finset.univ.erase i).erase j,
                      if ord j < ord i ∧ ord i < ord (σ⁻¹ d) then arrowProb M i d else 0 := fun ord => by
                  by_cases hji : ord j < ord i
                  · rw [ite_eq_left hji]
                    have hfilt : (avail (hist ord i σ)).erase i =
                        ((Finset.univ.erase i).erase j).filter (fun d => ord i < ord (σ⁻¹ d)) := by
                      ext d
                      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, mem_avail_hist_iff]
                      constructor
                      · rintro ⟨hdi, hle⟩
                        have hdj : d ≠ j := fun h => by rw [h, hinv_j] at hle; exact not_lt_of_ge hle hji
                        have hne : i ≠ σ⁻¹ d := fun h => hdi (by have := congrArg σ h; simpa [hc1.1] using this.symm)
                        exact ⟨⟨hdj, hdi⟩, lt_of_le_of_ne hle (ord.injective.ne hne)⟩
                      · rintro ⟨⟨_, hdi⟩, hlt⟩; exact ⟨hdi, hlt.le⟩
                    rw [hfilt, Finset.sum_filter]
                    exact Finset.sum_congr rfl fun d _ => by simp [hji]
                  · rw [ite_eq_right hji]; exact (Finset.sum_eq_zero fun d _ => by simp [hji]).symm
                simp_rw [hexp]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              rw [hsum_ord]
              have hcard_each : ∀ d ∈ (Finset.univ.erase i).erase j,
                  ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                    ord j < ord i ∧ ord i < ord (σ⁻¹ d)).card : ℝ) =
                  (1 / 6) * (Fintype.card (Perm (Fin (b + 2))) : ℝ) := fun d hd => by
                have hdj : d ≠ j := (Finset.mem_erase.mp hd).1
                have hdi : d ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
                have h1 : j ≠ σ⁻¹ d := fun h => hdj (by have := congrArg σ h; simpa [hc1.2] using this.symm)
                have h2 : i ≠ σ⁻¹ d := fun h => hdi (by have := congrArg σ h; simpa [hc1.1] using this.symm)
                have hc := card_ord_lt3 hij.symm h1 h2
                rw [div_eq_iff hcard_pos.ne'] at hc; exact hc
              rw [Finset.sum_congr rfl fun d hd => by rw [hcard_each d hd], ← Finset.sum_mul]
              have htot : ∑ d ∈ (Finset.univ.erase i).erase j, arrowProb M i d = p - h := by
                have h1 := Finset.add_sum_erase (Finset.univ.erase i) (arrowProb M i)
                  (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
                rw [arrowProb_sum_ne hnn i] at h1; linarith
              rw [htot]; field_simp [hcard_pos.ne', hph_pos.ne']; exact le_rfl
            · have hph0 : p - h = 0 := le_antisymm (not_lt.mp hph_pos) hph
              have hpx1 : px = 1 := by
                dsimp only [px, tiltPx]; rw [hph0, mul_zero]
                have hle : (0 : ℝ) ≤ A₀ * (1 - p) := mul_nonneg hc'.2.2.2.2.1.2.2.1 hf_pos.le
                simp [hle]
              rw [hpx1, Real.log_one, mul_zero, mul_zero]; simp [hph_pos]
          · rw [ite_eq_right hc1]
            by_cases hc2 : σ i ≠ i ∧ σ j = j
            · rw [ite_eq_left hc2]
              have hne1 : j ≠ σ⁻¹ i := fun h => hij.symm (by have := congrArg σ h; simpa [hc2.2] using this)
              have hne2 : i ≠ σ⁻¹ i := fun h => hc2.1 (by have := congrArg σ h; simpa using this)
              have hterm : ∀ ord : Perm (Fin (b + 2)),
                  (if E2 ord σ then
                    μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
                  else 0) = if ord j < ord i ∧ ord i < ord (σ⁻¹ i) then μ σ * log py else 0 := fun ord => by
                by_cases h2 : E2 ord σ
                · rw [ite_eq_left h2, hlog ord h2, ite_eq_right hc2.1]
                  obtain ⟨hle, hji, _⟩ := (hE2_iff ord).mp h2
                  rw [ite_eq_left ⟨hji, lt_of_le_of_ne hle (ord.injective.ne hne2)⟩]
                · rw [ite_eq_right h2]
                  have hn : ¬ (ord j < ord i ∧ ord i < ord (σ⁻¹ i)) := fun ⟨ha, hb⟩ =>
                    h2 ((hE2_iff ord).mpr ⟨hb.le, ha, hc2.2⟩)
                  rw [ite_eq_right hn]
              simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hc := card_ord_lt3 hij.symm hne1 hne2
              have hcf : ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                  ord j < ord i ∧ ord i < ord (σ⁻¹ i)).card : ℝ) =
                  (1 / 6) * (Fintype.card (Perm (Fin (b + 2))) : ℝ) := (div_eq_iff hcard_pos.ne').mp hc
              rw [hcf]; exact le_of_eq (by field_simp [hcard_pos.ne'])
            · rw [ite_eq_right hc2]
              have hnotj : σ j ≠ j := fun h => by
                by_cases hi : σ i = i
                · exact hc1 ⟨hi, h⟩
                · exact hc2 ⟨hi, h⟩
              have h0 : ∑ ord : Perm (Fin (b + 2)),
                  (if E2 ord σ then μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) else 0) = 0 :=
                Finset.sum_eq_zero fun ord _ => by
                  rw [ite_eq_right fun h => hnotj ((hE2_iff ord).mp h).2.2]
              rw [h0, mul_zero]
      refine le_trans ?_ (Finset.sum_le_sum fun σ _ => hper_σ σ)
      have hsplit2 : ∀ σ : Perm (Fin (b + 2)),
          (if σ i = i ∧ σ j = j then μ σ * ((1 / 6) * log px)
           else if σ i ≠ i ∧ σ j = j then μ σ * ((1 / 6) * log py) else 0) =
          (if σ i = i ∧ σ j = j then μ σ * ((1 / 6) * log px) else 0) +
          (if σ i ≠ i ∧ σ j = j then μ σ * ((1 / 6) * log py) else 0) := fun σ => by
        by_cases h1 : σ i = i ∧ σ j = j
        · simp [h1]
        · simp [h1]
      simp_rw [hsplit2, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
      have hAeq : (∑ σ : Perm (Fin (b + 2)) with σ i ≠ i ∧ σ j = j, μ σ) = A₀ := by
        have h1 : Reveal.home μ j =
            (∑ σ : Perm (Fin (b + 2)) with σ i = i ∧ σ j = j, μ σ) +
            (∑ σ : Perm (Fin (b + 2)) with σ i ≠ i ∧ σ j = j, μ σ) := by
          unfold Reveal.home; rw [← Finset.sum_union]
          · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
          · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.1 h1.1
        change _ = 1 - moveProb M j - doubleFixProb M i j; unfold moveProb doubleFixProb; linarith
      rw [hAeq]
      change _ ≤ doubleFixProb M i j * ((1 / 6) * log px) + A₀ * ((1 / 6) * log py)
      rw [← hts.2.2.2.2.2]; exact le_of_eq (by ring)
    -- Event 3 bound
    have hE3 : (1 / 6) * divPlus X B₀ (p - h) (1 - p) ≤
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
            if E3 ord σ then
              μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
            else 0 := by
      set px := tiltPx X B₀ (p - h) (1 - p)
      set py := tiltPy X B₀ (p - h) (1 - p)
      have hts := tilt_spec hc'.2.2.2.2.1.1 hc'.2.2.2.2.1.2.1 hph hf_pos.le
      rw [Finset.sum_comm, Finset.mul_sum]
      have hper_σ : ∀ σ : Perm (Fin (b + 2)),
          (if σ j = i ∧ σ i ≠ j then μ σ * ((1 / 6) * log px)
           else if σ i = i ∧ σ j ≠ j then μ σ * ((1 / 6) * log py) else 0) ≤
          (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
            ∑ ord : Perm (Fin (b + 2)),
              (if E3 ord σ then
                μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
              else 0) := by
        intro σ
        rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
        · have hμ0 : μ σ = 0 := h0.symm
          simp [hμ0]
        · have hlog_ge : ∀ ord : Perm (Fin (b + 2)), E3 ord σ →
              (if σ i = i then log py else log px) ≤
              log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)) := fun ord h3 => by
            have hav := apply_mem_avail_hist ord i σ
            have hZ0 := baseZ_pos_of_gibbs hdiag hnn ord σ hσ i
            have hbw := baseWeight_pos_of_gibbs hdiag hnn hσ i
            have hbq : basePredQ M i (hist ord i σ) (σ i) =
                baseWeight M i (σ i) / ∑ d ∈ avail (hist ord i σ), baseWeight M i d := by
              simp [basePredQ, hav, hZ0]
            have hn1 : ¬ (j ∈ avail (hist ord i σ) ∧ (hist ord i σ j).isSome) := fun h => h3.2.1 h.1
            have hn2 : ¬ (hist ord i σ j = some j) := fun h => by rw [h3.2.2] at h; cases h
            set v := ∑ d ∈ (avail (hist ord i σ)).erase i, baseWeight M i d
            set Zt := py + px * v
            have hv_le : v ≤ (p - h) / (1 - p) := by
              have hsub : (avail (hist ord i σ)).erase i ⊆ (Finset.univ.erase i).erase j := fun d hd => by
                obtain ⟨hdi, hdav⟩ := Finset.mem_erase.mp hd
                exact Finset.mem_erase.mpr ⟨fun hdj => h3.2.1 (hdj ▸ hdav), Finset.mem_erase.mpr ⟨hdi, Finset.mem_univ _⟩⟩
              have hv_eq : v = (∑ d ∈ (avail (hist ord i σ)).erase i, arrowProb M i d) / (1 - p) := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun d hd => by simp [baseWeight, (Finset.mem_erase.mp hd).1, p]
              have htot : ∑ d ∈ (Finset.univ.erase i).erase j, arrowProb M i d = p - h := by
                have h1 := Finset.add_sum_erase (Finset.univ.erase i) (arrowProb M i)
                  (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
                rw [arrowProb_sum_ne hnn i] at h1; linarith
              rw [hv_eq, div_le_div_iff_of_pos_right hf_pos, ← htot]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
                Finset.sum_nonneg fun τ _ => hlaw.nonneg τ
            have hZ0_eq : (∑ d ∈ avail (hist ord i σ), baseWeight M i d) = 1 + v := by
              have := Finset.add_sum_erase (avail (hist ord i σ)) (baseWeight M i) h3.1
              simpa [baseWeight, v] using this.symm
            have hZt_le : Zt ≤ ∑ d ∈ avail (hist ord i σ), baseWeight M i d := by
              rw [hZ0_eq]
              have hsum := hts.2.2.2.2.1
              have h1 : (px - 1) * v ≤ (px - 1) * ((p - h) / (1 - p)) :=
                mul_le_mul_of_nonneg_left hv_le (by linarith [hts.1])
              have h2 : (px - 1) * ((p - h) / (1 - p)) = 1 - py := by
                field_simp [hf_pos.ne']; linarith
              linarith
            have hZt_pos : 0 < Zt := by
              by_cases hσii : σ i = i
              · have hsj : σ j ≠ j := by
                  intro hjj
                  have hge : ord i ≤ ord j := by
                    by_contra hlt; push Not at hlt
                    have : hist ord i σ j = some (σ j) := by simp [hist, hlt]
                    have h32 := h3.2.2; rw [this] at h32; cases h32
                  have hnotj := h3.2.1; rw [mem_avail_hist_iff] at hnotj
                  have : σ⁻¹ j = j := by apply σ.injective; simpa using hjj.symm
                  rw [this] at hnotj; exact hnotj hge
                have hB0_pos : 0 < B₀ := by
                  have hBeq : B₀ = ∑ τ : Perm (Fin (b + 2)) with τ i = i ∧ τ j ≠ j, μ τ := by
                    have h1 : Reveal.home μ i =
                        (∑ τ : Perm (Fin (b + 2)) with τ i = i ∧ τ j = j, μ τ) +
                        (∑ τ : Perm (Fin (b + 2)) with τ i = i ∧ τ j ≠ j, μ τ) := by
                      unfold Reveal.home; rw [← Finset.sum_union]
                      · congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
                      · rw [Finset.disjoint_filter]; intro τ _ h1 h2; exact h2.2 h1.2
                    change 1 - moveProb M i - doubleFixProb M i j = _; unfold moveProb doubleFixProb; linarith
                  rw [hBeq]
                  exact lt_of_lt_of_le hσ (Finset.single_le_sum (fun τ _ => hlaw.nonneg τ)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσii, hsj⟩))
                have hv_nn : 0 ≤ v := Finset.sum_nonneg fun d _ => baseWeight_nonneg hdiag hnn i d
                have hpy_pos := hts.2.2.2.1 hB0_pos
                nlinarith [hts.1, hv_nn]
              · have hv_pos : 0 < v := lt_of_lt_of_le hbw
                  (Finset.single_le_sum (fun d _ => baseWeight_nonneg hdiag hnn i d)
                    (Finset.mem_erase.mpr ⟨hσii, hav⟩))
                nlinarith [hts.1, hts.2.1, hv_pos]
            have htq_pos := tiltedQ_pos_of_gibbs hsym hdiag hnn hcap hcrit ord σ i hσ
            rw [hbq]
            rw [tiltedQ, ite_eq_right (not_not.mpr hav), ite_eq_right (not_le.mpr hZ0),
              ite_eq_right (not_not.mpr h3.1), hd] at htq_pos ⊢
            dsimp only at htq_pos ⊢
            rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left h3.2, ite_eq_left hZt_pos] at htq_pos ⊢
            have hwt_pos : 0 < (if σ i = i then py else px * baseWeight M i (σ i)) :=
              pos_of_mul_pos_left htq_pos (inv_nonneg.mpr hZt_pos.le)
            rw [Real.log_div hwt_pos.ne' hZt_pos.ne', Real.log_div hbw.ne' hZ0.ne']
            have hlog_Z : log Zt ≤ log (∑ d ∈ avail (hist ord i σ), baseWeight M i d) :=
              Real.log_le_log hZt_pos hZt_le
            by_cases hσii : σ i = i
            · rw [ite_eq_left hσii, ite_eq_left hσii]
              have hbwi : baseWeight M i (σ i) = 1 := by simp [baseWeight, hσii]
              rw [hbwi, Real.log_one]; linarith
            · rw [ite_eq_right hσii, ite_eq_right hσii,
                Real.log_mul (by linarith [hts.1] : px ≠ 0) hbw.ne']
              linarith
          have hE3_iff : ∀ ord : Perm (Fin (b + 2)), E3 ord σ ↔
              ord (σ⁻¹ j) < ord i ∧ ord i ≤ ord (σ⁻¹ i) ∧ ord i ≤ ord j := fun ord => by
            simp only [E3, mem_avail_hist_iff, hist, not_le]
            constructor
            · rintro ⟨h1, h2, h3⟩
              by_cases hji : ord j < ord i
              · rw [ite_eq_left hji] at h3; cases h3
              · exact ⟨h2, h1, not_lt.mp hji⟩
            · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by simp [not_lt_of_ge h3]⟩
          by_cases hc1 : σ j = i ∧ σ i ≠ j
          · rw [ite_eq_left hc1]
            have hinv_i : σ⁻¹ i = j := by apply σ.injective; simpa using hc1.1.symm
            have hne1 : σ⁻¹ j ≠ i := fun h => hc1.2 (by have := congrArg σ h; simpa using this.symm)
            have hne2 : σ⁻¹ j ≠ j := fun h => hij (by have := congrArg σ h; simpa [hc1.1] using this.symm)
            have hσii : σ i ≠ i := fun h => hij (σ.injective (h.trans hc1.1.symm))
            have hstep : ∀ ord : Perm (Fin (b + 2)),
                (if ord (σ⁻¹ j) < ord i ∧ ord i < ord j then μ σ * log px else 0) ≤
                (if E3 ord σ then
                  μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
                else 0) := fun ord => by
              by_cases hord : ord (σ⁻¹ j) < ord i ∧ ord i < ord j
              · have h3 : E3 ord σ := (hE3_iff ord).mpr ⟨hord.1, by rw [hinv_i]; exact hord.2.le, hord.2.le⟩
                rw [ite_eq_left hord, ite_eq_left h3]
                exact mul_le_mul_of_nonneg_left (by simpa [hσii] using hlog_ge ord h3) hσ.le
              · rw [ite_eq_right hord]
                have hn : ¬ E3 ord σ := fun h3 => by
                  obtain ⟨ha, _, hc⟩ := (hE3_iff ord).mp h3
                  exact hord ⟨ha, lt_of_le_of_ne hc (ord.injective.ne hij)⟩
                rw [ite_eq_right hn]
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ord _ => hstep ord) (by positivity))
            simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hc := card_ord_lt3 hne1 hne2 hij
            have hcf : ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                ord (σ⁻¹ j) < ord i ∧ ord i < ord j).card : ℝ) =
                (1 / 6) * (Fintype.card (Perm (Fin (b + 2))) : ℝ) := (div_eq_iff hcard_pos.ne').mp hc
            rw [hcf]; exact le_of_eq (by field_simp [hcard_pos.ne'])
          · rw [ite_eq_right hc1]
            by_cases hc2 : σ i = i ∧ σ j ≠ j
            · rw [ite_eq_left hc2]
              have hinv_i : σ⁻¹ i = i := by apply σ.injective; simpa using hc2.1.symm
              have hne1 : σ⁻¹ j ≠ i := fun h => hij.symm (by have := congrArg σ h; simpa [hc2.1] using this)
              have hne2 : σ⁻¹ j ≠ j := fun h => hc2.2 (by have := congrArg σ h; simpa using this.symm)
              have hstep : ∀ ord : Perm (Fin (b + 2)),
                  (if ord (σ⁻¹ j) < ord i ∧ ord i < ord j then μ σ * log py else 0) ≤
                  (if E3 ord σ then
                    μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
                  else 0) := fun ord => by
                by_cases hord : ord (σ⁻¹ j) < ord i ∧ ord i < ord j
                · have h3 : E3 ord σ := (hE3_iff ord).mpr ⟨hord.1, by rw [hinv_i], hord.2.le⟩
                  rw [ite_eq_left hord, ite_eq_left h3]
                  exact mul_le_mul_of_nonneg_left (by simpa [hc2.1] using hlog_ge ord h3) hσ.le
                · rw [ite_eq_right hord]
                  have hn : ¬ E3 ord σ := fun h3 => by
                    obtain ⟨ha, _, hc⟩ := (hE3_iff ord).mp h3
                    exact hord ⟨ha, lt_of_le_of_ne hc (ord.injective.ne hij)⟩
                  rw [ite_eq_right hn]
              refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ord _ => hstep ord) (by positivity))
              simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hc := card_ord_lt3 hne1 hne2 hij
              have hcf : ((Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
                  ord (σ⁻¹ j) < ord i ∧ ord i < ord j).card : ℝ) =
                  (1 / 6) * (Fintype.card (Perm (Fin (b + 2))) : ℝ) := (div_eq_iff hcard_pos.ne').mp hc
              rw [hcf]; exact le_of_eq (by field_simp [hcard_pos.ne'])
            · rw [ite_eq_right hc2]
              refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ord _ => ?_)
              by_cases h3 : E3 ord σ
              · rw [ite_eq_left h3]
                have hσii : σ i ≠ i := fun h => by
                  have hσjj : σ j = j := by by_contra hne; exact hc2 ⟨h, hne⟩
                  obtain ⟨ha, _, hc⟩ := (hE3_iff ord).mp h3
                  have : σ⁻¹ j = j := by apply σ.injective; simpa using hσjj.symm
                  rw [this] at ha; exact not_lt_of_ge hc ha
                exact mul_nonneg hσ.le ((Real.log_nonneg hts.1).trans (by simpa [hσii] using hlog_ge ord h3))
              · rw [ite_eq_right h3]
      refine le_trans ?_ (Finset.sum_le_sum fun σ _ => hper_σ σ)
      have hsplit2 : ∀ σ : Perm (Fin (b + 2)),
          (if σ j = i ∧ σ i ≠ j then μ σ * ((1 / 6) * log px)
           else if σ i = i ∧ σ j ≠ j then μ σ * ((1 / 6) * log py) else 0) =
          (if σ j = i ∧ σ i ≠ j then μ σ * ((1 / 6) * log px) else 0) +
          (if σ i = i ∧ σ j ≠ j then μ σ * ((1 / 6) * log py) else 0) := fun σ => by
        by_cases h1 : σ j = i ∧ σ i ≠ j
        · have h2 : ¬ (σ i = i ∧ σ j ≠ j) := fun h => hij (σ.injective (h.1.trans h1.1.symm))
          rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
        · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
      simp_rw [hsplit2, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
      have hXeq : (∑ σ : Perm (Fin (b + 2)) with σ j = i ∧ σ i ≠ j, μ σ) = X := by
        have h1 : arrowProb M j i =
            (∑ σ : Perm (Fin (b + 2)) with σ j = i ∧ σ i = j, μ σ) +
            (∑ σ : Perm (Fin (b + 2)) with σ j = i ∧ σ i ≠ j, μ σ) := by
          unfold arrowProb; rw [← Finset.sum_union]
          · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
          · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.2 h1.2
        have hzeq : (∑ σ : Perm (Fin (b + 2)) with σ j = i ∧ σ i = j, μ σ) = doubleArrowProb M i j := by
          unfold doubleArrowProb; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [← arrowProb_symm hsym i j, hzeq] at h1
        change _ = arrowProb M i j - doubleArrowProb M i j; linarith
      have hBeq : (∑ σ : Perm (Fin (b + 2)) with σ i = i ∧ σ j ≠ j, μ σ) = B₀ := by
        have h1 : Reveal.home μ i =
            (∑ σ : Perm (Fin (b + 2)) with σ i = i ∧ σ j = j, μ σ) +
            (∑ σ : Perm (Fin (b + 2)) with σ i = i ∧ σ j ≠ j, μ σ) := by
          unfold Reveal.home; rw [← Finset.sum_union]
          · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
          · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.2 h1.2
        change _ = 1 - moveProb M i - doubleFixProb M i j; unfold moveProb doubleFixProb; linarith
      rw [hXeq, hBeq, ← hts.2.2.2.2.2]; exact le_of_eq (by ring)
    linarith [hE1, hE2, hE3]

/-- Main revelation-and-tilts theorem:
    `log (1 + M).permanent + (1 / 6) * ∑_{i ≠ j, M i j > 0} S_{ij} ≤ ∑_i baselineRow M u i`. -/
theorem predictor_gibbs_bound {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0)
    (hnn : ∀ a c, 0 ≤ M a c) (hcap : ∀ a c, M a c ≤ 1) (hcrit : Critical M)
    {u : Fin (b + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    log (1 + M).permanent + (1 / 6) * ∑ i : Fin (b + 2), ∑ j : Fin (b + 2),
      (if i ≠ j ∧ 0 < M i j then edgeSaving M i j else 0) ≤
    ∑ i : Fin (b + 2), baselineRow M u i := by
  let P := tilted_stepPred hsym hdiag hnn hcap hcrit
  have hgibbs := gibbs_stepPred_bound hnn hu P
    (fun ord σ i hσ => tiltedQ_pos_of_gibbs hsym hdiag hnn hcap hcrit ord σ i hσ)
  let μ := Reveal.gibbs (1 + M)
  let W := Matrix.of fun r c => (1 + M) r c * (u c / u r)
  -- Rewrite `hgibbs` RHS as `∑ i, baselineRow M u i - ∑ i, tiltGain i`!
  have hdecomp :
      (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
          μ σ * ∑ i : Fin (b + 2), (log (W i (σ i)) - log (P.q i (hist ord i σ) (σ i))) =
      (∑ i : Fin (b + 2), baselineRow M u i) -
      ∑ i : Fin (b + 2), (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
          μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) := by
    simp only [baselineRow, ← Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub]
    congr 1
    simp_rw [Finset.mul_sum]
    calc ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
            ∑ i : Fin (b + 2), μ σ * (log (W i (σ i)) - log (P.q i (hist ord i σ) (σ i)))
        = ∑ ord : Perm (Fin (b + 2)), ∑ i : Fin (b + 2), ∑ σ : Perm (Fin (b + 2)),
            μ σ * (log (W i (σ i)) - log (P.q i (hist ord i σ) (σ i))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin (b + 2), ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
            μ σ * (log (W i (σ i)) - log (P.q i (hist ord i σ) (σ i))) := Finset.sum_comm
      _ = ∑ i : Fin (b + 2), ((∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
              μ σ * (log (W i (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))) -
            (∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
              μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ord _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun σ _ => by change μ σ * (log (W i (σ i)) - log (tiltedQ M i (hist ord i σ) (σ i))) = _; ring
      _ = _ := by
          simp only [← Finset.sum_sub_distrib]
          rfl
  -- Combine `tilt_gain_event4` and `tilt_gain_events123` for every row `i`!
  have hgain_row : ∀ i : Fin (b + 2),
      (1 / 6) * (∑ k : Fin (b + 2),
        if k ≠ i ∧ 0 < M k i then
          divPlus (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
            (arrowProb M k i) (moveProb M i - arrowProb M k i)
        else 0) +
      (1 / 6) * (∑ j : Fin (b + 2),
        if i ≠ j ∧ 0 < M i j ∧ 2 * arrowProb M i j > moveProb M i then
          divPlus (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
            (arrowProb M i j) (1 - moveProb M i) +
          divPlus (doubleFixProb M i j) (1 - moveProb M j - doubleFixProb M i j)
            (1 - moveProb M i) (moveProb M i - arrowProb M i j) +
          divPlus (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
            (moveProb M i - arrowProb M i j) (1 - moveProb M i)
        else 0) ≤
      (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
          μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) := fun i => by
    have h4 := tilt_gain_event4 hsym hdiag hnn hcap hcrit i
    have h123 := tilt_gain_events123 hsym hdiag hnn hcap hcrit i
    have hadd :
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          (∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
            if i ∉ avail (hist ord i σ) then
              μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
            else 0) +
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          (∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
            if i ∈ avail (hist ord i σ) then
              μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i)))
            else 0) =
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
            μ σ * (log (tiltedQ M i (hist ord i σ) (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun ord _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by by_cases h : i ∈ avail (hist ord i σ) <;> simp [h]
    linarith
  have hsum_gain := Finset.sum_le_sum (s := Finset.univ) fun i _ => hgain_row i
  have hS_eq :
      (1 / 6) * ∑ i : Fin (b + 2), ∑ j : Fin (b + 2),
        (if i ≠ j ∧ 0 < M i j then edgeSaving M i j else 0) =
      ∑ i : Fin (b + 2),
        ((1 / 6) * (∑ k : Fin (b + 2),
          if k ≠ i ∧ 0 < M k i then
            divPlus (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
              (arrowProb M k i) (moveProb M i - arrowProb M k i)
          else 0) +
        (1 / 6) * (∑ j : Fin (b + 2),
          if i ≠ j ∧ 0 < M i j ∧ 2 * arrowProb M i j > moveProb M i then
            divPlus (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
              (arrowProb M i j) (1 - moveProb M i) +
            divPlus (doubleFixProb M i j) (1 - moveProb M j - doubleFixProb M i j)
              (1 - moveProb M i) (moveProb M i - arrowProb M i j) +
            divPlus (arrowProb M i j - doubleArrowProb M i j) (1 - moveProb M i - doubleFixProb M i j)
              (moveProb M i - arrowProb M i j) (1 - moveProb M i)
          else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i k =>
      if k ≠ i ∧ 0 < M k i then
        divPlus (doubleArrowProb M k i) (arrowProb M k i - doubleArrowProb M k i)
          (arrowProb M k i) (moveProb M i - arrowProb M k i)
      else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold edgeSaving
    by_cases h1 : i ≠ j ∧ 0 < M i j
    · by_cases h2 : 2 * arrowProb M i j > moveProb M i <;> simp [h1, h2]
    · have hn : ¬ (i ≠ j ∧ 0 < M i j ∧ 2 * arrowProb M i j > moveProb M i) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, hn]
  dsimp only at hgibbs
  linarith [hgibbs, hdecomp, hsum_gain, hS_eq]

end FourTilts

end TwoEnds
end Lieb
