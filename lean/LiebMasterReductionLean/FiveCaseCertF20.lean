module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import LiebMasterReductionLean.FiveCaseCholeskyDD

@[expose] public section


open scoped BigOperators Matrix

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace LiebSubgroup.CertF20

/-! ### Pure-`ℤ` Kernel-Fast 14-Cell SOS + RLT + Secant Certificate for `F_{20}` Region 2

All 14 cells (`C01`–`C14`) are verified in Lean's kernel with **ZERO `Nat.gcd` and ZERO `ℚ` division**:
every matrix identity is multiplied by an exact integer common denominator `D_cell : ℤ`, reducing
to ~3,600 pure `Int.add`/`Int.mul` kernel operations per cell (`decide`, kernel-checked)!
-/

/-! #### 0. Pure-`ℤ` Rational Data Carrier `QInt` (No `Nat.gcd` Anywhere!) -/

structure QInt where
  num : ℤ
  denM1 : ℕ
  deriving DecidableEq

namespace QInt

def den (q : QInt) : ℕ := q.denM1 + 1
def denZ (q : QInt) : ℤ := (q.den : ℤ)
lemma den_pos (q : QInt) : 0 < q.den := Nat.succ_pos _
lemma denZ_pos (q : QInt) : (0 : ℤ) < q.denZ := by unfold denZ; exact_mod_cast den_pos q
lemma den_ne_zero (q : QInt) : (q.den : ℝ) ≠ 0 := by exact_mod_cast (den_pos q).ne'
noncomputable def toReal (q : QInt) : ℝ := (q.num : ℝ) / (q.den : ℝ)

def zero : QInt := ⟨0, 0⟩
def one : QInt := ⟨1, 0⟩

def nonnegB (q : QInt) : Bool := decide (0 ≤ q.num)
def posB (q : QInt) : Bool := decide (0 < q.num)
def ltB (a b : QInt) : Bool := decide (a.num * b.denZ < b.num * a.denZ)
def leB (a b : QInt) : Bool := decide (a.num * b.denZ ≤ b.num * a.denZ)

def sumEqOneB (D : ℤ) (L : List QInt) : Bool :=
  decide (0 < D) &&
  L.all (fun q => decide (D % q.denZ = 0)) &&
  decide ((L.map (fun q => q.num * (D / q.denZ))).sum = D)

lemma nonnegB_sound {q : QInt} (h : nonnegB q = true) : 0 ≤ q.toReal := by
  simp only [nonnegB, decide_eq_true_eq] at h
  exact div_nonneg (by exact_mod_cast h) (by exact_mod_cast le_of_lt (den_pos q))

lemma posB_sound {q : QInt} (h : posB q = true) : 0 < q.toReal := by
  simp only [posB, decide_eq_true_eq] at h
  exact div_pos (by exact_mod_cast h) (by exact_mod_cast den_pos q)

lemma ltB_sound {a b : QInt} (h : ltB a b = true) : a.toReal < b.toReal := by
  rw [ltB, decide_eq_true_eq] at h
  unfold denZ at h
  have hR : (a.num : ℝ) * (b.den : ℝ) < (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast h
  have ha : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast den_pos a
  have hb : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast den_pos b
  exact (div_lt_div_iff₀ ha hb).mpr hR

lemma leB_sound {a b : QInt} (h : leB a b = true) : a.toReal ≤ b.toReal := by
  rw [leB, decide_eq_true_eq] at h
  unfold denZ at h
  have hR : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast h
  have ha : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast den_pos a
  have hb : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast den_pos b
  exact (div_le_div_iff₀ ha hb).mpr hR

lemma int_mul_div_toReal {D d : ℤ} {n : ℤ} (hd : d ≠ 0) (hmod : D % d = 0) :
    ((n * (D / d) : ℤ) : ℝ) = (D : ℝ) * ((n : ℝ) / (d : ℝ)) := by
  have hdvd : d ∣ D := Int.dvd_of_emod_eq_zero hmod
  have hmul : d * (D / d) = D := Int.mul_ediv_cancel' hdvd
  have hmulR : (d : ℝ) * ((D / d : ℤ) : ℝ) = (D : ℝ) := by exact_mod_cast hmul
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp [hdR]
  calc (n : ℝ) * ((D / d : ℤ) : ℝ) * (d : ℝ) = (n : ℝ) * ((d : ℝ) * ((D / d : ℤ) : ℝ)) := by ring
  _ = (n : ℝ) * (D : ℝ) := by rw [hmulR]

lemma sumEqOneB_sound {D : ℤ} {L : List QInt} (h : sumEqOneB D L = true) :
    (L.map toReal).sum = 1 := by
  simp only [sumEqOneB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hD_pos, hmod⟩, hsum⟩
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hscale : ∀ (L' : List QInt), (∀ q ∈ L', D % q.denZ = 0) →
      ((L'.map (fun q => q.num * (D / q.denZ))).sum : ℝ) = (D : ℝ) * (L'.map toReal).sum := by
    intro L'
    induction L' with
    | nil => intro _; simp
    | cons q qs ih =>
      intro hm
      simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
      rw [ih (fun x hx => hm x (by simp [hx]))]
      congr 1
      have h1 := int_mul_div_toReal (n := q.num) (denZ_pos q).ne' (hm q (by simp))
      simpa [toReal, denZ] using h1
  have hS : (D : ℝ) * (L.map toReal).sum = (D : ℝ) := by
    rw [← hscale L hmod]; exact_mod_cast hsum
  exact mul_left_cancel₀ hD_ne (by linarith)

end QInt

/-! #### 1. Universal Exact Secant Bound (`s⁵ ≤ a s⁴ + b s² + d`) & Pure-`ℤ` Coefficient Checker -/

def checkSecantTuple (s1 s0 a b d : QInt) : Bool :=
  let u0 : ℤ := s0.num * s1.denZ
  let u1 : ℤ := s1.num * s0.denZ
  let D : ℤ := s0.denZ * s1.denZ
  let diff : ℤ := u1 ^ 2 - u0 ^ 2
  QInt.posB s0 &&
  QInt.ltB s0 s1 &&
  decide (a.num * (2 * D * diff ^ 2) = a.denZ * (2 * (u1 ^ 5 - u0 ^ 5) - 5 * u0 ^ 3 * diff)) &&
  decide (b.num * (2 * D ^ 3 * a.denZ) = b.denZ * (5 * u0 ^ 3 * a.denZ - 4 * a.num * u0 ^ 2 * D)) &&
  decide (d.num * (D ^ 5 * a.denZ * b.denZ) =
    d.denZ * (u0 ^ 5 * a.denZ * b.denZ - a.num * b.denZ * u0 ^ 4 * D - b.num * a.denZ * u0 ^ 2 * D ^ 3))

theorem secant_bound_of_check (s1 s0 a b d : QInt) (hchk : checkSecantTuple s1 s0 a b d = true)
    {s : ℝ} (hs_nn : 0 ≤ s) (hs_le : s ≤ s1.toReal) :
    s ^ 5 ≤ a.toReal * s ^ 4 + b.toReal * s ^ 2 + d.toReal := by
  simp only [checkSecantTuple, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hs0_p, hs0_lt⟩, hA_int⟩, hB_int⟩, hD_int⟩
  have h0 : 0 < s0.toReal := QInt.posB_sound hs0_p
  have h1 : s0.toReal < s1.toReal := QInt.ltB_sound hs0_lt
  have hs1_pos : 0 < s1.toReal := lt_trans h0 h1
  have hdiff_ne : s1.toReal ^ 2 - s0.toReal ^ 2 ≠ 0 := by nlinarith
  have hsum_ne : s0.toReal + s1.toReal ≠ 0 := by linarith
  have hd0 : (s0.den : ℝ) ≠ 0 := QInt.den_ne_zero s0
  have hd1 : (s1.den : ℝ) ≠ 0 := QInt.den_ne_zero s1
  have hda : (a.den : ℝ) ≠ 0 := QInt.den_ne_zero a
  have hdb : (b.den : ℝ) ≠ 0 := QInt.den_ne_zero b
  have hdd : (d.den : ℝ) ≠ 0 := QInt.den_ne_zero d
  have hA_eq : a.toReal =
      (s1.toReal ^ 5 - s0.toReal ^ 5 - (5 / 2 : ℝ) * s0.toReal ^ 3 * (s1.toReal ^ 2 - s0.toReal ^ 2)) /
        (s1.toReal ^ 2 - s0.toReal ^ 2) ^ 2 := by
    have hR : (a.num : ℝ) * (2 * ((s0.den : ℝ) * (s1.den : ℝ)) * (((s1.num : ℝ) * (s0.den : ℝ)) ^ 2 - ((s0.num : ℝ) * (s1.den : ℝ)) ^ 2) ^ 2) =
        (a.den : ℝ) * (2 * (((s1.num : ℝ) * (s0.den : ℝ)) ^ 5 - ((s0.num : ℝ) * (s1.den : ℝ)) ^ 5) -
          5 * ((s0.num : ℝ) * (s1.den : ℝ)) ^ 3 * (((s1.num : ℝ) * (s0.den : ℝ)) ^ 2 - ((s0.num : ℝ) * (s1.den : ℝ)) ^ 2)) := by
      exact_mod_cast hA_int
    rw [eq_div_iff (pow_ne_zero 2 hdiff_ne)]
    simp only [QInt.toReal]
    field_simp [hd0, hd1, hda]
    linear_combination hR
  have hB_eq : b.toReal = (5 * s0.toReal ^ 3 - 4 * a.toReal * s0.toReal ^ 2) / 2 := by
    have hR : (b.num : ℝ) * (2 * ((s0.den : ℝ) * (s1.den : ℝ)) ^ 3 * (a.den : ℝ)) =
        (b.den : ℝ) * (5 * ((s0.num : ℝ) * (s1.den : ℝ)) ^ 3 * (a.den : ℝ) -
          4 * (a.num : ℝ) * ((s0.num : ℝ) * (s1.den : ℝ)) ^ 2 * ((s0.den : ℝ) * (s1.den : ℝ))) := by
      exact_mod_cast hB_int
    simp only [QInt.toReal]
    have hne : (s1.den : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hd1
    field_simp [hd0, hda, hdb]
    apply mul_right_cancel₀ hne
    linear_combination hR
  have hD_eq : d.toReal = s0.toReal ^ 5 - a.toReal * s0.toReal ^ 4 - b.toReal * s0.toReal ^ 2 := by
    have hR : (d.num : ℝ) * (((s0.den : ℝ) * (s1.den : ℝ)) ^ 5 * (a.den : ℝ) * (b.den : ℝ)) =
        (d.den : ℝ) * (((s0.num : ℝ) * (s1.den : ℝ)) ^ 5 * (a.den : ℝ) * (b.den : ℝ) -
          (a.num : ℝ) * (b.den : ℝ) * ((s0.num : ℝ) * (s1.den : ℝ)) ^ 4 * ((s0.den : ℝ) * (s1.den : ℝ)) -
          (b.num : ℝ) * (a.den : ℝ) * ((s0.num : ℝ) * (s1.den : ℝ)) ^ 2 * ((s0.den : ℝ) * (s1.den : ℝ)) ^ 3) := by
      exact_mod_cast hD_int
    simp only [QInt.toReal]
    have hne : (s1.den : ℝ) ^ 5 ≠ 0 := pow_ne_zero 5 hd1
    field_simp [hd0, hda, hdb, hdd]
    apply mul_right_cancel₀ hne
    linear_combination hR
  have hfac :
      a.toReal * s ^ 4 + b.toReal * s ^ 2 + d.toReal - s ^ 5 =
        (s1.toReal - s) * (s - s0.toReal) ^ 2 *
          (s ^ 2 + (s0.toReal * (s0.toReal + 2 * s1.toReal) ^ 2 / (2 * (s0.toReal + s1.toReal) ^ 2)) * s +
            s0.toReal ^ 2 * s1.toReal * (s0.toReal + 2 * s1.toReal) / (2 * (s0.toReal + s1.toReal) ^ 2)) := by
    rw [hD_eq, hB_eq, hA_eq]
    field_simp [hdiff_ne, hsum_ne]
    ring
  have hpos_quad :
      0 ≤ s ^ 2 + (s0.toReal * (s0.toReal + 2 * s1.toReal) ^ 2 / (2 * (s0.toReal + s1.toReal) ^ 2)) * s +
          s0.toReal ^ 2 * s1.toReal * (s0.toReal + 2 * s1.toReal) / (2 * (s0.toReal + s1.toReal) ^ 2) := by
    have ht1 : 0 ≤ s0.toReal * (s0.toReal + 2 * s1.toReal) ^ 2 / (2 * (s0.toReal + s1.toReal) ^ 2) := by positivity
    have ht2 : 0 ≤ s0.toReal ^ 2 * s1.toReal * (s0.toReal + 2 * s1.toReal) / (2 * (s0.toReal + s1.toReal) ^ 2) := by positivity
    nlinarith [sq_nonneg s]
  have hprod : 0 ≤ (s1.toReal - s) * (s - s0.toReal) ^ 2 *
      (s ^ 2 + (s0.toReal * (s0.toReal + 2 * s1.toReal) ^ 2 / (2 * (s0.toReal + s1.toReal) ^ 2)) * s +
        s0.toReal ^ 2 * s1.toReal * (s0.toReal + 2 * s1.toReal) / (2 * (s0.toReal + s1.toReal) ^ 2)) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hpos_quad
  linarith

lemma amgm5_pow5 {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    3125 * (a * b * c * d * e) ≤ (a + b + c + d + e) ^ 5 := by
  let x : Fin 5 → ℝ := ![a, b, c, d, e]
  let w : Fin 5 → ℝ := fun _ => (1 / 5 : ℝ)
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ x i := by
    intro i _; fin_cases i <;> simp [x, ha, hb, hc, hd, he]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ w i := fun _ _ => by norm_num [w]
  have hwsum : ∑ i : Fin 5, w i = 1 := by simp [w]
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ w x hw hwsum hx
  have hlhs_nn : 0 ≤ ∏ i : Fin 5, x i ^ w i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i (Finset.mem_univ i)) _
  have hpow := pow_le_pow_left₀ hlhs_nn ham 5
  rw [← Finset.prod_pow] at hpow
  have hsimp : ∀ i : Fin 5, (x i ^ w i) ^ 5 = x i := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i (Finset.mem_univ i))]
    norm_num [w]
  simp_rw [hsimp] at hpow
  have hprod5 : ∏ i : Fin 5, x i = a * b * c * d * e := by simp [Fin.prod_univ_five, x]
  have hsum5 : ∑ i : Fin 5, w i * x i = (a + b + c + d + e) / 5 := by simp [Fin.sum_univ_five, w, x]; ring
  rw [hprod5, hsum5] at hpow
  nlinarith [hpow]

lemma cycle5_secant_bound {y0 y1 y2 y3 y4 : ℝ}
    (h0 : 0 ≤ y0) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) (h4 : 0 ≤ y4)
    (s1 s0 a b d : QInt) (hchk : checkSecantTuple s1 s0 a b d = true)
    (hcap : (y0 + y1 + y2 + y3 + y4) / 5 ≤ s1.toReal ^ 2) :
    2 * Real.sqrt (y0 * y1 * y2 * y3 * y4) ≤
      (2 * a.toReal / 25) * (y0 + y1 + y2 + y3 + y4) ^ 2 +
      (2 * b.toReal / 5) * (y0 + y1 + y2 + y3 + y4) +
      2 * d.toReal := by
  have hs0_p : 0 < s0.toReal := QInt.posB_sound (by simp only [checkSecantTuple, Bool.and_eq_true] at hchk; exact hchk.1.1.1.1)
  have hs1_p : 0 < s1.toReal := lt_trans hs0_p (QInt.ltB_sound (by simp only [checkSecantTuple, Bool.and_eq_true] at hchk; exact hchk.1.1.1.2))
  let S := y0 + y1 + y2 + y3 + y4
  let u := S / 5
  have hu_nn : 0 ≤ u := by dsimp [u, S]; linarith
  let s := Real.sqrt u
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg u
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_nn
  have hs_le : s ≤ s1.toReal := by
    rw [← Real.sqrt_sq (le_of_lt hs1_p)]
    exact Real.sqrt_le_sqrt hcap
  have ham := amgm5_pow5 h0 h1 h2 h3 h4
  have hprod_le : y0 * y1 * y2 * y3 * y4 ≤ (s ^ 5) ^ 2 := by
    have h10 : (s ^ 5) ^ 2 = u ^ 5 := by rw [← pow_mul, mul_comm 5 2, pow_mul, hs_sq]
    rw [h10]; dsimp [u, S]; nlinarith [ham]
  have hsqrt_le : Real.sqrt (y0 * y1 * y2 * y3 * y4) ≤ s ^ 5 := by
    rw [← Real.sqrt_sq (pow_nonneg hs_nn 5)]
    exact Real.sqrt_le_sqrt hprod_le
  have hsec := secant_bound_of_check s1 s0 a b d hchk hs_nn hs_le
  have hs4 : s ^ 4 = u ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]
  rw [hs4, hs_sq] at hsec
  dsimp [u, S] at hsec
  linarith

lemma cycle5_matching_bound {a0 a1 a2 a3 a4 : ℝ}
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (hle0 : a0 ≤ 1) (hle1 : a1 ≤ 1) (hle2 : a2 ≤ 1) (hle3 : a3 ≤ 1) (hle4 : a4 ≤ 1) :
    2 * Real.sqrt (a0 * a1 * a2 * a3 * a4) ≤
      (2 / 5 : ℝ) * (a0 * a2 + a1 * a3 + a2 * a4 + a3 * a0 + a4 * a1) := by
  have hpair : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * Real.sqrt (u * v) ≤ u + v := by
    intro u v hu hv
    rw [Real.sqrt_mul hu]
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v), Real.sq_sqrt hu, Real.sq_sqrt hv]
  have h5 : ∀ p q r s t : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ s → 0 ≤ t → t ≤ 1 →
      2 * Real.sqrt (p * q * r * s * t) ≤ p * r + q * s := by
    intro p q r s t hp hq hr hs ht ht1
    have hle : p * q * r * s * t ≤ (p * r) * (q * s) := by nlinarith [mul_nonneg (mul_nonneg hp hr) (mul_nonneg hq hs)]
    have h1 := Real.sqrt_le_sqrt hle
    have h2 := hpair (p * r) (q * s) (mul_nonneg hp hr) (mul_nonneg hq hs)
    linarith
  have c0 := h5 a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 hle4
  have c1 := h5 a1 a2 a3 a4 a0 h1 h2 h3 h4 h0 hle0
  have c2 := h5 a2 a3 a4 a0 a1 h2 h3 h4 h0 h1 hle1
  have c3 := h5 a3 a4 a0 a1 a2 h3 h4 h0 h1 h2 hle2
  have c4 := h5 a4 a0 a1 a2 a3 h4 h0 h1 h2 h3 hle3
  have e1 : a1 * a2 * a3 * a4 * a0 = a0 * a1 * a2 * a3 * a4 := by ring
  have e2 : a2 * a3 * a4 * a0 * a1 = a0 * a1 * a2 * a3 * a4 := by ring
  have e3 : a3 * a4 * a0 * a1 * a2 = a0 * a1 * a2 * a3 * a4 := by ring
  have e4 : a4 * a0 * a1 * a2 * a3 = a0 * a1 * a2 * a3 * a4 := by ring
  rw [e1] at c1; rw [e2] at c2; rw [e3] at c3; rw [e4] at c4
  linarith

lemma cycle4_split_bound {u1 u2 v1 v2 : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    {w0 w1 w2 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hwsum : w0 + w1 + w2 = 1) :
    2 * Real.sqrt (u1 * u2 * v1 * v2) ≤
      w0 * (u1 * u2 + v1 * v2) + w1 * (u1 * v1 + u2 * v2) + w2 * (u1 * v2 + u2 * v1) := by
  have hpair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2 * Real.sqrt (a * b) ≤ a + b := by
    intro a b ha hb
    rw [Real.sqrt_mul ha]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  have b0 : 2 * Real.sqrt (u1 * u2 * v1 * v2) ≤ u1 * u2 + v1 * v2 := by
    rw [show u1 * u2 * v1 * v2 = (u1 * u2) * (v1 * v2) by ring]
    exact hpair _ _ (mul_nonneg hu1 hu2) (mul_nonneg hv1 hv2)
  have b1 : 2 * Real.sqrt (u1 * u2 * v1 * v2) ≤ u1 * v1 + u2 * v2 := by
    rw [show u1 * u2 * v1 * v2 = (u1 * v1) * (u2 * v2) by ring]
    exact hpair _ _ (mul_nonneg hu1 hv1) (mul_nonneg hu2 hv2)
  have b2 : 2 * Real.sqrt (u1 * u2 * v1 * v2) ≤ u1 * v2 + u2 * v1 := by
    rw [show u1 * u2 * v1 * v2 = (u1 * v2) * (u2 * v1) by ring]
    exact hpair _ _ (mul_nonneg hu1 hv2) (mul_nonneg hu2 hv1)
  have m0 := mul_le_mul_of_nonneg_left b0 hw0
  have m1 := mul_le_mul_of_nonneg_left b1 hw1
  have m2 := mul_le_mul_of_nonneg_left b2 hw2
  have htot : (w0 + w1 + w2) * (2 * Real.sqrt (u1 * u2 * v1 * v2)) ≤
      w0 * (u1 * u2 + v1 * v2) + w1 * (u1 * v1 + u2 * v2) + w2 * (u1 * v2 + u2 * v1) := by linarith
  rwa [hwsum, one_mul] at htot

/-! #### 2. Pure-`ℤ` `11 × 11` Quadratic Forms (`evalQuad11Z`) -/

def yExt (y : Fin 10 → ℝ) : Fin 11 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨i + 1, hi⟩ => y ⟨i, by omega⟩

def evalQuad11Z (M : Fin 11 → Fin 11 → ℤ) (y : Fin 10 → ℝ) : ℝ :=
  ∑ i : Fin 11, ∑ j : Fin 11, (M i j : ℝ) * yExt y i * yExt y j

def zZero : Fin 11 → Fin 11 → ℤ := fun _ _ => 0
def zAdd (A B : Fin 11 → Fin 11 → ℤ) : Fin 11 → Fin 11 → ℤ := fun i j => A i j + B i j
def zSub (A B : Fin 11 → Fin 11 → ℤ) : Fin 11 → Fin 11 → ℤ := fun i j => A i j - B i j
def zScale (s : ℤ) (A : Fin 11 → Fin 11 → ℤ) : Fin 11 → Fin 11 → ℤ := fun i j => s * A i j
def zSum (Ms : List (Fin 11 → Fin 11 → ℤ)) : Fin 11 → Fin 11 → ℤ := Ms.foldl zAdd zZero

lemma evalQuad11Z_zero (y : Fin 10 → ℝ) : evalQuad11Z zZero y = 0 := by simp [evalQuad11Z, zZero]

lemma evalQuad11Z_add (A B : Fin 11 → Fin 11 → ℤ) (y : Fin 10 → ℝ) :
    evalQuad11Z (zAdd A B) y = evalQuad11Z A y + evalQuad11Z B y := by
  unfold evalQuad11Z zAdd
  simp_rw [Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma evalQuad11Z_sub (A B : Fin 11 → Fin 11 → ℤ) (y : Fin 10 → ℝ) :
    evalQuad11Z (zSub A B) y = evalQuad11Z A y - evalQuad11Z B y := by
  unfold evalQuad11Z zSub
  simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

lemma evalQuad11Z_scale (s : ℤ) (A : Fin 11 → Fin 11 → ℤ) (y : Fin 10 → ℝ) :
    evalQuad11Z (zScale s A) y = (s : ℝ) * evalQuad11Z A y := by
  unfold evalQuad11Z zScale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  push_cast; ring

lemma evalQuad11Z_sum (Ms : List (Fin 11 → Fin 11 → ℤ)) (y : Fin 10 → ℝ) :
    evalQuad11Z (zSum Ms) y = (Ms.map (fun M => evalQuad11Z M y)).sum := by
  have h : ∀ (acc : Fin 11 → Fin 11 → ℤ) (L : List (Fin 11 → Fin 11 → ℤ)),
      evalQuad11Z (L.foldl zAdd acc) y = evalQuad11Z acc y + (L.map (fun M => evalQuad11Z M y)).sum := by
    intro acc L
    induction L generalizing acc with
    | nil => simp
    | cons m ms ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalQuad11Z_add]; ring
  rw [zSum, h, evalQuad11Z_zero, zero_add]

-- Scaled by `2`: `zConst2 c` evaluates to `2 * c`, `zY2 k` evaluates to `2 * y k`, `zYY2 a b` evaluates to `2 * y a * y b`!
def zConst (c : ℤ) : Fin 11 → Fin 11 → ℤ := fun i j => if i.val = 0 ∧ j.val = 0 then c else 0
def zY2 (k : Fin 10) : Fin 11 → Fin 11 → ℤ :=
  fun i j => if (i.val = 0 ∧ j.val = k.val + 1) ∨ (i.val = k.val + 1 ∧ j.val = 0) then 1 else 0
def zYY2 (a b : Fin 10) : Fin 11 → Fin 11 → ℤ :=
  fun i j =>
    if a = b then (if i.val = a.val + 1 ∧ j.val = a.val + 1 then 2 else 0)
    else (if (i.val = a.val + 1 ∧ j.val = b.val + 1) ∨ (i.val = b.val + 1 ∧ j.val = a.val + 1) then 1 else 0)
def zLinProd2 (u v : Fin 11 → ℤ) : Fin 11 → Fin 11 → ℤ := fun i j => u i * v j + u j * v i

lemma evalQuad11Z_const (c : ℤ) (y : Fin 10 → ℝ) : evalQuad11Z (zConst c) y = (c : ℝ) := by
  unfold evalQuad11Z zConst
  rw [Finset.sum_eq_single (0 : Fin 11)]
  · rw [Finset.sum_eq_single (0 : Fin 11)]
    · simp [yExt]
    · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; apply Finset.sum_eq_zero; intro j _
    have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalQuad11Z_y2 (k : Fin 10) (y : Fin 10 → ℝ) : evalQuad11Z (zY2 k) y = 2 * y k := by
  unfold evalQuad11Z zY2
  let k1 : Fin 11 := ⟨k.val + 1, by omega⟩
  have hne : (0 : Fin 11) ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k1] at this
  have hrow0 : ∑ j : Fin 11, (((if (0 : Fin 11).val = 0 ∧ j.val = k.val + 1 ∨ (0 : Fin 11).val = k.val + 1 ∧ j.val = 0 then (1 : ℤ) else 0 : ℤ) : ℝ)) * yExt y 0 * yExt y j = y k := by
    rw [Finset.sum_eq_single k1]
    · simp [k1, yExt]
    · intro j _ hj; have : j.val ≠ k.val + 1 := fun h => hj (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrowk : ∑ j : Fin 11, (((if k1.val = 0 ∧ j.val = k.val + 1 ∨ k1.val = k.val + 1 ∧ j.val = 0 then (1 : ℤ) else 0 : ℤ) : ℝ)) * yExt y k1 * yExt y j = y k := by
    rw [Finset.sum_eq_single (0 : Fin 11)]
    · simp [k1, yExt]
    · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [k1, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 11)), hrow0]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k1⟩), hrowk]
  have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin 11)).erase k1,
      ∑ j : Fin 11, (((if i.val = 0 ∧ j.val = k.val + 1 ∨ i.val = k.val + 1 ∧ j.val = 0 then (1 : ℤ) else 0 : ℤ) : ℝ)) * yExt y i * yExt y j = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hik : i ≠ k1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h1 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    have h2 : i.val ≠ k.val + 1 := fun h => hik (Fin.ext h)
    apply Finset.sum_eq_zero; intro j _; simp [h1, h2]
  rw [hrest, add_zero]; ring

lemma evalQuad11Z_yy2 (a b : Fin 10) (y : Fin 10 → ℝ) : evalQuad11Z (zYY2 a b) y = 2 * y a * y b := by
  unfold evalQuad11Z zYY2
  let a1 : Fin 11 := ⟨a.val + 1, by omega⟩
  let b1 : Fin 11 := ⟨b.val + 1, by omega⟩
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    rw [Finset.sum_eq_single a1]
    · rw [Finset.sum_eq_single a1]
      · simp [a1, yExt]
      · intro j _ hj; have : j.val ≠ a.val + 1 := fun h => hj (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _
      have : i.val ≠ a.val + 1 := fun h => hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hab, ↓reduceIte]
    have hab_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hne : a1 ≠ b1 := fun h => hab_val (by have := congrArg Fin.val h; simp [a1, b1] at this; omega)
    have hrowa : ∑ j : Fin 11, (((if a1.val = a.val + 1 ∧ j.val = b.val + 1 ∨ a1.val = b.val + 1 ∧ j.val = a.val + 1 then (1 : ℤ) else 0 : ℤ) : ℝ)) * yExt y a1 * yExt y j = y a * y b := by
      rw [Finset.sum_eq_single b1]
      · simp [a1, b1, yExt]
      · intro j _ hj; have hjb : j.val ≠ b.val + 1 := fun h => hj (Fin.ext h); simp [a1, hjb, hab_val]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrowb : ∑ j : Fin 11, (((if b1.val = a.val + 1 ∧ j.val = b.val + 1 ∨ b1.val = b.val + 1 ∧ j.val = a.val + 1 then (1 : ℤ) else 0 : ℤ) : ℝ)) * yExt y b1 * yExt y j = y a * y b := by
      rw [Finset.sum_eq_single a1]
      · simp [a1, b1, yExt]; ring
      · intro j _ hj; have hja : j.val ≠ a.val + 1 := fun h => hj (Fin.ext h); simp [b1, hja, hab_val.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a1), hrowa]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b1⟩), hrowb]
    have hrest : ∑ i ∈ (Finset.univ.erase a1).erase b1,
        ∑ j : Fin 11, (((if i.val = a.val + 1 ∧ j.val = b.val + 1 ∨ i.val = b.val + 1 ∧ j.val = a.val + 1 then (1 : ℤ) else 0 : ℤ) : ℝ)) * yExt y i * yExt y j = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hib : i ≠ b1 := (Finset.mem_erase.mp hi).1
      have hia : i ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have h1 : i.val ≠ a.val + 1 := fun h => hia (Fin.ext h)
      have h2 : i.val ≠ b.val + 1 := fun h => hib (Fin.ext h)
      apply Finset.sum_eq_zero; intro j _; simp [h1, h2]
    rw [hrest, add_zero]; ring

lemma evalQuad11Z_linProd2 (u v : Fin 11 → ℤ) (y : Fin 10 → ℝ) :
    evalQuad11Z (zLinProd2 u v) y =
      2 * (∑ i : Fin 11, (u i : ℝ) * yExt y i) * (∑ j : Fin 11, (v j : ℝ) * yExt y j) := by
  unfold evalQuad11Z zLinProd2
  have h1 : ∑ i : Fin 11, ∑ j : Fin 11, (((u i * v j + u j * v i : ℤ) : ℝ)) * yExt y i * yExt y j =
      (∑ i : Fin 11, ∑ j : Fin 11, (u i : ℝ) * yExt y i * ((v j : ℝ) * yExt y j)) +
      (∑ i : Fin 11, ∑ j : Fin 11, (u j : ℝ) * yExt y j * ((v i : ℝ) * yExt y i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    push_cast; ring
  rw [h1]
  have hswap : ∑ i : Fin 11, ∑ j : Fin 11, (u j : ℝ) * yExt y j * ((v i : ℝ) * yExt y i) =
      ∑ i : Fin 11, ∑ j : Fin 11, (u i : ℝ) * yExt y i * ((v j : ℝ) * yExt y j) := Finset.sum_comm
  rw [hswap]
  have hfac : ∑ i : Fin 11, ∑ j : Fin 11, (u i : ℝ) * yExt y i * ((v j : ℝ) * yExt y j) =
      (∑ i : Fin 11, (u i : ℝ) * yExt y i) * (∑ j : Fin 11, (v j : ℝ) * yExt y j) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  rw [hfac]; ring

/-! #### 3. All 51 Pure-`ℤ` Bound Matrices Scaled by `D_BOUND` -/

def D_BOUND : ℤ := 4158960

def zA2 : Fin 11 → Fin 11 → ℤ := zSum ((List.finRange 5).map fun i => zY2 ⟨i.val, by omega⟩)
def zB2 : Fin 11 → Fin 11 → ℤ := zSum ((List.finRange 5).map fun i => zY2 ⟨i.val + 5, by omega⟩)
def zT2_2 : Fin 11 → Fin 11 → ℤ := zAdd zA2 zB2
def zMdiag2 : Fin 11 → Fin 11 → ℤ := zSum ((List.finRange 5).map fun i => zYY2 ⟨i.val, by omega⟩ ⟨i.val + 5, by omega⟩)
def zMout2 : Fin 11 → Fin 11 → ℤ := zSum ((List.finRange 5).map fun i => zYY2 ⟨i.val, by omega⟩ ⟨(i.val + 2) % 5, by omega⟩)
def zMin2 : Fin 11 → Fin 11 → ℤ := zSum ((List.finRange 5).map fun i => zYY2 ⟨5 + i.val, by omega⟩ ⟨5 + (i.val + 1) % 5, by omega⟩)
def zT22_2 : Fin 11 → Fin 11 → ℤ := zSum [zMdiag2, zMout2, zMin2]
def zAsq2 : Fin 11 → Fin 11 → ℤ := zLinProd2 (fun k => if 1 ≤ k.val ∧ k.val ≤ 5 then 1 else 0) (fun k => if 1 ≤ k.val ∧ k.val ≤ 5 then 1 else 0)
def zBsq2 : Fin 11 → Fin 11 → ℤ := zLinProd2 (fun k => if 6 ≤ k.val ∧ k.val ≤ 10 then 1 else 0) (fun k => if 6 ≤ k.val ∧ k.val ≤ 10 then 1 else 0)

def edgeIdx (u v : ℕ) : Fin 10 :=
  let a := min u v
  let b := max u v
  if a = 0 ∧ b = 1 then 0
  else if a = 1 ∧ b = 2 then 1
  else if a = 2 ∧ b = 3 then 2
  else if a = 3 ∧ b = 4 then 3
  else if a = 0 ∧ b = 4 then 4
  else if a = 2 ∧ b = 4 then 5
  else if a = 0 ∧ b = 3 then 6
  else if a = 1 ∧ b = 4 then 7
  else if a = 0 ∧ b = 2 then 8
  else 9

def planeMatZ (idx : Fin 11) : Fin 11 → Fin 11 → ℤ :=
  match idx with
  | 0  => zSum [zConst D_BOUND, zScale (D_BOUND / 8) zT2_2, zScale (D_BOUND / 10) zT22_2]
  | 1  => zSum [zConst D_BOUND, zScale (11 * (D_BOUND / 80)) zT2_2, zScale (D_BOUND / 10) zT22_2]
  | 2  => zSum [zConst D_BOUND, zScale (3 * (D_BOUND / 20)) zT2_2, zScale (D_BOUND / 15) zT22_2]
  | 3  => zSum [zConst (30 * (D_BOUND / 31)), zScale (21 * (D_BOUND / 124)) zT2_2, zScale (3 * (D_BOUND / 31)) zT22_2]
  | 4  => zSum [zConst (30 * (D_BOUND / 31)), zScale (6 * (D_BOUND / 31)) zT2_2, zScale (D_BOUND / 31) zT22_2]
  | 5  => zSum [zConst (30 * (D_BOUND / 43)), zScale (12 * (D_BOUND / 43)) zT2_2, zScale (3 * (D_BOUND / 43)) zT22_2]
  | 6  => zSum [zScale (3 * (D_BOUND / 10)) zT2_2, zScale (D_BOUND / 5) zT22_2]
  | 7  => zSum [zConst (-30 * (D_BOUND / 13)), zScale (12 * (D_BOUND / 13)) zT2_2, zScale (-3 * (D_BOUND / 13)) zT22_2]
  | 8  => zSum [zConst (-30 * D_BOUND), zScale (3 * D_BOUND) zT2_2, zScale (3 * D_BOUND) zT22_2]
  | 9  => zSum [zConst (-30 * D_BOUND), zScale (6 * D_BOUND) zT2_2, zScale (-5 * D_BOUND) zT22_2]
  | 10 => zSum [zConst (-60 * D_BOUND), zScale (6 * D_BOUND) zT2_2, zScale (2 * D_BOUND) zT22_2]

def sub4Verts : Fin 5 → Fin 4 → ℕ
  | 0 => ![1, 2, 3, 4]
  | 1 => ![0, 2, 3, 4]
  | 2 => ![0, 1, 3, 4]
  | 3 => ![0, 1, 2, 4]
  | 4 => ![0, 1, 2, 3]

def sub4MatZ (k : Fin 5) : Fin 11 → Fin 11 → ℤ :=
  let v := sub4Verts k
  let s2 := zSum [
    zY2 (edgeIdx (v 0) (v 1)), zY2 (edgeIdx (v 0) (v 2)), zY2 (edgeIdx (v 0) (v 3)),
    zY2 (edgeIdx (v 1) (v 2)), zY2 (edgeIdx (v 1) (v 3)), zY2 (edgeIdx (v 2) (v 3))]
  let m2 := zSum [
    zYY2 (edgeIdx (v 0) (v 1)) (edgeIdx (v 2) (v 3)),
    zYY2 (edgeIdx (v 0) (v 2)) (edgeIdx (v 1) (v 3)),
    zYY2 (edgeIdx (v 0) (v 3)) (edgeIdx (v 1) (v 2))]
  zSum [zConst (-6 * D_BOUND), zScale (2 * D_BOUND) s2, zScale D_BOUND m2]

def matchPairList : List (Fin 10 × Fin 10) :=
  [(0,5),(1,6),(2,7),(3,8),(4,9),
   (0,2),(1,3),(2,4),(3,0),(4,1),
   (5,6),(6,7),(7,8),(8,9),(9,5)]

def matchMatZ (idx : Fin 15) : Fin 11 → Fin 11 → ℤ :=
  let p := matchPairList.getD idx.val (0, 5)
  zSum [zConst D_BOUND, zScale (D_BOUND / 2) (zY2 p.1), zScale (D_BOUND / 2) (zY2 p.2), zScale (D_BOUND / 2) (zYY2 p.1 p.2)]

def splits32List : List ((Fin 10 × Fin 10 × Fin 10) × Fin 10) :=
  [ ((edgeIdx 0 1, edgeIdx 1 2, edgeIdx 0 2), edgeIdx 3 4),
    ((edgeIdx 0 1, edgeIdx 1 3, edgeIdx 0 3), edgeIdx 2 4),
    ((edgeIdx 0 1, edgeIdx 1 4, edgeIdx 0 4), edgeIdx 2 3),
    ((edgeIdx 0 2, edgeIdx 2 3, edgeIdx 0 3), edgeIdx 1 4),
    ((edgeIdx 0 2, edgeIdx 2 4, edgeIdx 0 4), edgeIdx 1 3),
    ((edgeIdx 0 3, edgeIdx 3 4, edgeIdx 0 4), edgeIdx 1 2),
    ((edgeIdx 1 2, edgeIdx 2 3, edgeIdx 1 3), edgeIdx 0 4),
    ((edgeIdx 1 2, edgeIdx 2 4, edgeIdx 1 4), edgeIdx 0 3),
    ((edgeIdx 1 3, edgeIdx 3 4, edgeIdx 1 4), edgeIdx 0 2),
    ((edgeIdx 2 3, edgeIdx 3 4, edgeIdx 2 4), edgeIdx 0 1) ]

def s32MatZ (idx : Fin 20) : Fin 11 → Fin 11 → ℤ :=
  let entry := splits32List.getD (idx.val / 2) (((0, 1, 8), 3))
  let (i1, i2, i3) := entry.1
  let j := entry.2
  let s3 := zSum [zY2 i1, zY2 i2, zY2 i3]
  let s3j := zSum [zYY2 i1 j, zYY2 i2 j, zYY2 i3 j]
  if idx.val % 2 = 0 then
    zSum [zConst D_BOUND, zScale (D_BOUND / 3) s3, zScale (D_BOUND / 2) (zY2 j), zScale (D_BOUND / 3) s3j]
  else
    zSum [zScale D_BOUND s3, zScale D_BOUND s3j]

/-- All 51 integer bound matrices `boundMatZ m`, scaled by `D_BOUND` so `evalQuad11Z (boundMatZ m) y ≤ D_BOUND * perVal`. -/
def boundMatZ (idx : Fin 51) : Fin 11 → Fin 11 → ℤ :=
  if h1 : idx.val < 11 then planeMatZ ⟨idx.val, h1⟩
  else if h2 : idx.val < 16 then sub4MatZ ⟨idx.val - 11, by omega⟩
  else if h3 : idx.val < 31 then matchMatZ ⟨idx.val - 16, by omega⟩
  else s32MatZ ⟨idx.val - 31, by omega⟩

def qSplitMat2 (k : Fin 5) (j : Fin 3) : Fin 11 → Fin 11 → ℤ :=
  let i1 : Fin 10 := ⟨(k.val + 1) % 5, by omega⟩
  let i2 : Fin 10 := ⟨(k.val + 3) % 5, by omega⟩
  let j1 : Fin 10 := ⟨5 + (k.val + 4) % 5, by omega⟩
  let j2 : Fin 10 := ⟨5 + k.val, by omega⟩
  match j with
  | 0 => zAdd (zYY2 i1 i2) (zYY2 j1 j2)
  | 1 => zAdd (zYY2 i1 j1) (zYY2 i2 j2)
  | 2 => zAdd (zYY2 i1 j2) (zYY2 i2 j1)

/-! #### 4. Cell Certificate Structure & Pure-`ℤ` Kernel Checkers -/

structure CellCert where
  T_lo : QInt
  T_hi : QInt
  y0_lo : QInt
  y0_hi : QInt
  s1 : QInt
  secants : List (QInt × QInt × QInt × QInt)  -- (s0, a, b, d)
  branch : ℕ
  lam : List (ℕ × QInt)
  qw : List (List QInt)
  etaA : List QInt
  etaB : List QInt
  wr : List (ℕ × Int × QInt)
  D_G : ℤ
  D_cell : ℤ
  D_lam : ℤ
  D_qw : ℤ
  D_etaA : ℤ
  D_etaB : ℤ
  scale : ℤ
  H_int : List (List ℤ)
  L_int : List (List ℤ)

/-- Integer-scaled linear constraint vectors `(den_u : ℤ, u : Fin 11 → ℤ)`. -/
def cellLinVecsZ (c : CellCert) : List (ℤ × (Fin 11 → ℤ)) :=
  let y_nn := (List.finRange 10).map fun i => ((1 : ℤ), fun k : Fin 11 => if k.val = i.val + 1 then (1 : ℤ) else 0)
  let y0_l : List (ℤ × (Fin 11 → ℤ)) :=
    if QInt.posB c.y0_lo then
      [(c.y0_lo.denZ, fun k : Fin 11 => if k.val = 0 then -c.y0_lo.num else if k.val = 1 then c.y0_lo.denZ else 0)]
    else []
  let y0_h : List (ℤ × (Fin 11 → ℤ)) :=
    [(c.y0_hi.denZ, fun k : Fin 11 => if k.val = 0 then c.y0_hi.num else if k.val = 1 then -c.y0_hi.denZ else 0)]
  let y0_ge := (List.finRange 9).map fun i =>
    ((1 : ℤ), fun k : Fin 11 => if k.val = 1 then (1 : ℤ) else if k.val = i.val + 2 then -1 else 0)
  let s2_s4 : List (ℤ × (Fin 11 → ℤ)) :=
    [((1 : ℤ), fun k : Fin 11 =>
      if k.val = 9 ∨ k.val = 2 ∨ k.val = 4 then (1 : ℤ)
      else if k.val = 5 ∨ k.val = 8 ∨ k.val = 3 then -1 else 0)]
  let br_v : List (ℤ × (Fin 11 → ℤ)) :=
    if c.branch = 1 then
      [((1 : ℤ), fun k : Fin 11 =>
        if k.val = 9 ∨ k.val = 2 ∨ k.val = 4 then (1 : ℤ)
        else if k.val = 7 ∨ k.val = 10 ∨ k.val = 6 then -1 else 0)]
    else if c.branch = 2 then
      [((1 : ℤ), fun k : Fin 11 =>
        if k.val = 7 ∨ k.val = 10 ∨ k.val = 6 then (1 : ℤ)
        else if k.val = 9 ∨ k.val = 2 ∨ k.val = 4 then -1 else 0)]
    else []
  let t2_l : List (ℤ × (Fin 11 → ℤ)) :=
    [(c.T_lo.denZ, fun k : Fin 11 => if k.val = 0 then -c.T_lo.num else c.T_lo.denZ)]
  let t2_h : List (ℤ × (Fin 11 → ℤ)) :=
    [(c.T_hi.denZ, fun k : Fin 11 => if k.val = 0 then c.T_hi.num else -c.T_hi.denZ)]
  y_nn ++ y0_l ++ y0_h ++ y0_ge ++ s2_s4 ++ br_v ++ t2_l ++ t2_h

def cellLhsMatZ (c : CellCert) : Fin 11 → Fin 11 → ℤ :=
  zSum (c.lam.map fun p =>
    if h : p.1 < 51 then
      zScale (p.2.num * (c.D_cell / (D_BOUND * p.2.denZ))) (boundMatZ ⟨p.1, h⟩)
    else zZero)

def secantPartZ (D_cell : ℤ) (e a b d : QInt) (zSq2 zLin2 : Fin 11 → Fin 11 → ℤ) : Fin 11 → Fin 11 → ℤ :=
  zSum [
    zScale (e.num * a.num * (D_cell / (25 * e.denZ * a.denZ))) zSq2,
    zScale (e.num * b.num * (D_cell / (5 * e.denZ * b.denZ))) zLin2,
    zConst (2 * e.num * d.num * (D_cell / (e.denZ * d.denZ)))
  ]

def cellUbMatZ (c : CellCert) : Fin 11 → Fin 11 → ℤ :=
  let base := zAdd (zConst c.D_cell) (zScale (c.D_cell / 2) zMdiag2)
  let qParts := (List.finRange 5).flatMap fun k =>
    let row := c.qw.getD k.val []
    (List.finRange 3).map fun j =>
      let w := row.getD j.val QInt.zero
      zScale (w.num * (c.D_cell / (2 * w.denZ))) (qSplitMat2 k j)
  let aSec := List.zipWith (fun e t => secantPartZ c.D_cell e t.2.1 t.2.2.1 t.2.2.2 zAsq2 zA2) c.etaA c.secants
  let aTail := match c.etaA.getLast? with
    | some e => [zScale (e.num * (c.D_cell / (5 * e.denZ))) zMout2]
    | none => []
  let bSec := List.zipWith (fun e t => secantPartZ c.D_cell e t.2.1 t.2.2.1 t.2.2.2 zBsq2 zB2) c.etaB c.secants
  let bTail := match c.etaB.getLast? with
    | some e => [zScale (e.num * (c.D_cell / (5 * e.denZ))) zMin2]
    | none => []
  zSum ([base] ++ qParts ++ aSec ++ aTail ++ bSec ++ bTail)

def cellRltMatZ (c : CellCert) : Fin 11 → Fin 11 → ℤ :=
  let lins := cellLinVecsZ c
  let uOne : ℤ × (Fin 11 → ℤ) := (1, fun k => if k.val = 0 then 1 else 0)
  zSum (c.wr.map fun t =>
    let pa := lins.getD t.1 uOne
    let pb := if t.2.1 < 0 then uOne else lins.getD t.2.1.toNat uOne
    zScale (t.2.2.num * (c.D_cell / (2 * t.2.2.denZ * pa.1 * pb.1))) (zLinProd2 pa.2 pb.2))

def checkCellMeta (c : CellCert) : Bool :=
  let lins := cellLinVecsZ c
  let uOne : ℤ × (Fin 11 → ℤ) := (1, fun k => if k.val = 0 then 1 else 0)
  decide (0 < c.D_G ∧ 0 < c.D_cell ∧ c.D_cell % c.D_G = 0 ∧ c.D_cell % 2 = 0) &&
  decide (c.T_hi.num * c.s1.denZ ^ 2 ≤ 5 * c.s1.num ^ 2 * c.T_hi.denZ ∨
          c.y0_hi.num * c.s1.denZ ^ 2 ≤ c.s1.num ^ 2 * c.y0_hi.denZ) &&
  c.secants.all (fun t => checkSecantTuple c.s1 t.1 t.2.1 t.2.2.1 t.2.2.2) &&
  c.lam.all (fun p => decide (p.1 < 51 ∧ c.D_cell % (D_BOUND * p.2.denZ) = 0) && QInt.nonnegB p.2) &&
  QInt.sumEqOneB c.D_lam (c.lam.map Prod.snd) &&
  decide (c.qw.length = 5) &&
  c.qw.all (fun r => decide (r.length = 3) &&
    r.all (fun x => QInt.nonnegB x && decide (c.D_cell % (2 * x.denZ) = 0)) &&
    QInt.sumEqOneB c.D_qw r) &&
  decide (c.etaA.length = c.secants.length + 1) &&
  c.etaA.all (fun x => QInt.nonnegB x && decide (c.D_cell % (5 * x.denZ) = 0)) &&
  QInt.sumEqOneB c.D_etaA c.etaA &&
  (List.zipWith (fun e t => decide (c.D_cell % (25 * e.denZ * t.2.1.denZ) = 0 ∧
      c.D_cell % (5 * e.denZ * t.2.2.1.denZ) = 0 ∧ c.D_cell % (e.denZ * t.2.2.2.denZ) = 0))
    c.etaA c.secants).all id &&
  decide (c.etaB.length = c.secants.length + 1) &&
  c.etaB.all (fun x => QInt.nonnegB x && decide (c.D_cell % (5 * x.denZ) = 0)) &&
  QInt.sumEqOneB c.D_etaB c.etaB &&
  (List.zipWith (fun e t => decide (c.D_cell % (25 * e.denZ * t.2.1.denZ) = 0 ∧
      c.D_cell % (5 * e.denZ * t.2.2.1.denZ) = 0 ∧ c.D_cell % (e.denZ * t.2.2.2.denZ) = 0))
    c.etaB c.secants).all id &&
  c.wr.all (fun t =>
    let pa := lins.getD t.1 uOne
    let pb := if t.2.1 < 0 then uOne else lins.getD t.2.1.toNat uOne
    decide (t.1 < lins.length ∧ (t.2.1 = -1 ∨ (0 ≤ t.2.1 ∧ t.2.1.toNat < lins.length)) ∧
      c.D_cell % (2 * t.2.2.denZ * pa.1 * pb.1) = 0) && QInt.nonnegB t.2.2)

def checkCellMatEq (c : CellCert) : Bool :=
  let lhs := cellLhsMatZ c
  let ub := cellUbMatZ c
  let rlt := cellRltMatZ c
  let mult := c.D_cell / c.D_G
  (List.finRange 11).all fun i =>
    (List.finRange 11).all fun j =>
      let h_ij : ℤ := (c.H_int.getD i.val []).getD j.val 0
      decide (lhs i j - ub i j - rlt i j = mult * h_ij)

/-! #### 5. Universal Cell Soundness Theorem -/

noncomputable def F20_mod (y : Fin 10 → ℝ) : ℝ :=
  1 + (y 0 * y 5 + y 1 * y 6 + y 2 * y 7 + y 3 * y 8 + y 4 * y 9) +
  2 * Real.sqrt (y 0 * y 1 * y 2 * y 3 * y 4) +
  2 * Real.sqrt (y 5 * y 6 * y 7 * y 8 * y 9) +
  2 * Real.sqrt (y 1 * y 3 * y 9 * y 5) +
  2 * Real.sqrt (y 2 * y 4 * y 5 * y 6) +
  2 * Real.sqrt (y 3 * y 0 * y 6 * y 7) +
  2 * Real.sqrt (y 4 * y 1 * y 7 * y 8) +
  2 * Real.sqrt (y 0 * y 2 * y 8 * y 9)

theorem cell_cert_sound (c : CellCert)
    (hdd : checkIntMatrixDD 11 c.scale c.H_int c.L_int = true)
    (hmeta : checkCellMeta c = true)
    (heq : checkCellMatEq c = true)
    {y : Fin 10 → ℝ} {perVal : ℝ}
    (hy_nn : ∀ i : Fin 10, 0 ≤ y i)
    (hy_le1 : ∀ i : Fin 10, y i ≤ 1)
    (hy0_max : ∀ i : Fin 10, y i ≤ y 0)
    (hs2_s4 : y 4 + y 7 + y 2 ≤ y 8 + y 1 + y 3)
    (hT_lo : c.T_lo.toReal ≤ ∑ i : Fin 10, y i)
    (hT_hi : ∑ i : Fin 10, y i ≤ c.T_hi.toReal)
    (hy0_lo : c.y0_lo.toReal ≤ y 0)
    (hy0_hi : y 0 ≤ c.y0_hi.toReal)
    (hbr : (c.branch = 1 → y 6 + y 9 + y 5 ≤ y 8 + y 1 + y 3) ∧
           (c.branch = 2 → y 8 + y 1 + y 3 ≤ y 6 + y 9 + y 5))
    (hB : ∀ m : Fin 51, evalQuad11Z (boundMatZ m) y ≤ (D_BOUND : ℝ) * perVal) :
    F20_mod y ≤ perVal := by
  simp only [checkCellMeta, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD_all, hs1_cap⟩, hsec_ok⟩, hlam_ok⟩, hlam_sum⟩, hqw_len⟩, hqw_ok⟩,
    hetaA_len⟩, hetaA_ok⟩, hetaA_sum⟩, hetaA_div⟩, hetaB_len⟩, hetaB_ok⟩, hetaB_sum⟩, hetaB_div⟩, hwr_ok⟩
  rcases hD_all with ⟨hDG_pos, hDc_pos, hDc_DG, hDc_2⟩
  have hDc_r : (0 : ℝ) < (c.D_cell : ℝ) := by exact_mod_cast hDc_pos
  -- 1. `evalQuad11Z (cellLhsMatZ c) y - evalQuad11Z (cellUbMatZ c) y - evalQuad11Z (cellRltMatZ c) y ≥ 0`!
  have hQ_nn : 0 ≤ evalQuad11Z (cellLhsMatZ c) y - evalQuad11Z (cellUbMatZ c) y - evalQuad11Z (cellRltMatZ c) y := by
    simp only [checkCellMatEq, List.all_eq_true, decide_eq_true_eq] at heq
    have hmat_eq :
        evalQuad11Z (cellLhsMatZ c) y - evalQuad11Z (cellUbMatZ c) y - evalQuad11Z (cellRltMatZ c) y =
        ((c.D_cell / c.D_G : ℤ) : ℝ) * ∑ i : Fin 11, ∑ j : Fin 11,
          (((c.H_int.getD i.val []).getD j.val 0 : ℤ) : ℝ) * yExt y i * yExt y j := by
      rw [← evalQuad11Z_sub, ← evalQuad11Z_sub, evalQuad11Z, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      have hij := heq i (List.mem_finRange i) j (List.mem_finRange j)
      change (((cellLhsMatZ c i j - cellUbMatZ c i j - cellRltMatZ c i j : ℤ) : ℝ)) * yExt y i * yExt y j = _
      rw [hij]; push_cast; ring
    rw [hmat_eq]
    have hmult_nn : (0 : ℝ) ≤ ((c.D_cell / c.D_G : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_nonneg (le_of_lt hDc_pos) (le_of_lt hDG_pos)
    exact mul_nonneg hmult_nn (quadForm_nonneg_of_checkIntMatrixDD c.scale c.H_int c.L_int hdd (yExt y))
  -- Helper expansions for `Fin 11` and `Fin 10` sums
  have hsum11 : ∀ f : Fin 11 → ℝ, ∑ k : Fin 11, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
    intro f
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have s1 : (0 : Fin 10).succ = (1 : Fin 11) := rfl
    have s2 : ((0 : Fin 9).succ).succ = (2 : Fin 11) := rfl
    have s3 : (((0 : Fin 8).succ).succ).succ = (3 : Fin 11) := rfl
    have s4 : ((((0 : Fin 7).succ).succ).succ).succ = (4 : Fin 11) := rfl
    have s5 : (((((0 : Fin 6).succ).succ).succ).succ).succ = (5 : Fin 11) := rfl
    have s6 : ((((((0 : Fin 5).succ).succ).succ).succ).succ).succ = (6 : Fin 11) := rfl
    have s7 : (((((((0 : Fin 4).succ).succ).succ).succ).succ).succ).succ = (7 : Fin 11) := rfl
    have s8 : ((((((((0 : Fin 3).succ).succ).succ).succ).succ).succ).succ).succ = (8 : Fin 11) := rfl
    have s9 : (((((((((0 : Fin 2).succ).succ).succ).succ).succ).succ).succ).succ).succ = (9 : Fin 11) := rfl
    have s10 : ((((((((((0 : Fin 1).succ).succ).succ).succ).succ).succ).succ).succ).succ).succ = (10 : Fin 11) := rfl
    simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]; ring
  have hsum10 : ∑ i : Fin 10, y i =
      y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7 + y 8 + y 9 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have s1 : (0 : Fin 9).succ = (1 : Fin 10) := rfl
    have s2 : ((0 : Fin 8).succ).succ = (2 : Fin 10) := rfl
    have s3 : (((0 : Fin 7).succ).succ).succ = (3 : Fin 10) := rfl
    have s4 : ((((0 : Fin 6).succ).succ).succ).succ = (4 : Fin 10) := rfl
    have s5 : (((((0 : Fin 5).succ).succ).succ).succ).succ = (5 : Fin 10) := rfl
    have s6 : ((((((0 : Fin 4).succ).succ).succ).succ).succ).succ = (6 : Fin 10) := rfl
    have s7 : (((((((0 : Fin 3).succ).succ).succ).succ).succ).succ).succ = (7 : Fin 10) := rfl
    have s8 : ((((((((0 : Fin 2).succ).succ).succ).succ).succ).succ).succ).succ = (8 : Fin 10) := rfl
    have s9 : (((((((((0 : Fin 1).succ).succ).succ).succ).succ).succ).succ).succ).succ = (9 : Fin 10) := rfl
    simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9]; ring
  -- 2. Every linear constraint in `cellLinVecsZ c` has `0 < p.1` and `0 ≤ ∑ k, p.2 k * yExt y k`!
  have hlin_nn : ∀ p ∈ cellLinVecsZ c, (0 : ℤ) < p.1 ∧ 0 ≤ ∑ k : Fin 11, (p.2 k : ℝ) * yExt y k := by
    intro p hp
    simp only [cellLinVecsZ, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hp
    rcases hp with ((((((⟨i, rfl⟩ | h2) | h3) | ⟨i, rfl⟩) | h5) | h6) | h7) | h8
    · refine ⟨by norm_num, ?_⟩
      rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin 11)]
      · simp [yExt, hy_nn i]
      · intro k _ hk; have : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · split_ifs at h2 with hpos
      · simp only [List.mem_singleton] at h2; subst h2
        refine ⟨QInt.denZ_pos _, ?_⟩
        rw [hsum11]; simp [yExt]
        have hd_p : (0 : ℝ) < (c.y0_lo.den : ℝ) := by exact_mod_cast QInt.den_pos c.y0_lo
        have hle := (div_le_iff₀ hd_p).mp hy0_lo
        have hden : (c.y0_lo.denZ : ℝ) = (c.y0_lo.den : ℝ) := by simp [QInt.denZ]
        rw [hden]; linarith
      · simp at h2
    · simp only [List.mem_singleton] at h3; subst h3
      refine ⟨QInt.denZ_pos _, ?_⟩
      rw [hsum11]; simp [yExt]
      have hd_p : (0 : ℝ) < (c.y0_hi.den : ℝ) := by exact_mod_cast QInt.den_pos c.y0_hi
      have hle := (le_div_iff₀ hd_p).mp hy0_hi
      have hden : (c.y0_hi.denZ : ℝ) = (c.y0_hi.den : ℝ) := by simp [QInt.denZ]
      rw [hden]; linarith
    · refine ⟨by norm_num, ?_⟩
      rw [hsum11]; fin_cases i <;> (simp [yExt]; linarith [hy0_max 1, hy0_max 2, hy0_max 3, hy0_max 4, hy0_max 5, hy0_max 6, hy0_max 7, hy0_max 8, hy0_max 9])
    · simp only [List.mem_singleton] at h5; subst h5
      refine ⟨by norm_num, ?_⟩
      rw [hsum11]; simp [yExt]; linarith
    · split_ifs at h6 with hb1 hb2
      · simp only [List.mem_singleton] at h6; subst h6
        refine ⟨by norm_num, ?_⟩; rw [hsum11]; simp [yExt]; linarith [hbr.1 hb1]
      · simp only [List.mem_singleton] at h6; subst h6
        refine ⟨by norm_num, ?_⟩; rw [hsum11]; simp [yExt]; linarith [hbr.2 hb2]
      · simp at h6
    · simp only [List.mem_singleton] at h7; subst h7
      refine ⟨QInt.denZ_pos _, ?_⟩
      rw [hsum11]; simp [yExt]
      have hd_p : (0 : ℝ) < (c.T_lo.den : ℝ) := by exact_mod_cast QInt.den_pos c.T_lo
      have hle := (div_le_iff₀ hd_p).mp hT_lo
      rw [hsum10] at hle
      have hden : (c.T_lo.denZ : ℝ) = (c.T_lo.den : ℝ) := by simp [QInt.denZ]
      rw [hden]; linarith
    · simp only [List.mem_singleton] at h8; subst h8
      refine ⟨QInt.denZ_pos _, ?_⟩
      rw [hsum11]; simp [yExt]
      have hd_p : (0 : ℝ) < (c.T_hi.den : ℝ) := by exact_mod_cast QInt.den_pos c.T_hi
      have hle := (le_div_iff₀ hd_p).mp hT_hi
      rw [hsum10] at hle
      have hden : (c.T_hi.denZ : ℝ) = (c.T_hi.den : ℝ) := by simp [QInt.denZ]
      rw [hden]; linarith
  have hgetD_mem : ∀ {α : Type} (l : List α) (i : ℕ) (d : α), i < l.length → l.getD i d ∈ l := by
    intro α l i d hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  -- 3. `evalQuad11Z (cellRltMatZ c) y ≥ 0`
  have hRLT_nn : 0 ≤ evalQuad11Z (cellRltMatZ c) y := by
    unfold cellRltMatZ
    rw [evalQuad11Z_sum]
    apply List.sum_nonneg
    intro r hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨M, ⟨t, ht, rfl⟩, rfl⟩
    have htok := hwr_ok t ht
    rw [evalQuad11Z_scale, evalQuad11Z_linProd2]
    let lins := cellLinVecsZ c
    let uOne : ℤ × (Fin 11 → ℤ) := (1, fun k => if k.val = 0 then 1 else 0)
    let pa := lins.getD t.1 uOne
    let pb := if t.2.1 < 0 then uOne else lins.getD t.2.1.toNat uOne
    have ha_ok : (0 : ℤ) < pa.1 ∧ 0 ≤ ∑ k : Fin 11, (pa.2 k : ℝ) * yExt y k :=
      hlin_nn _ (hgetD_mem lins t.1 uOne htok.1.1)
    have hb_ok : (0 : ℤ) < pb.1 ∧ 0 ≤ ∑ k : Fin 11, (pb.2 k : ℝ) * yExt y k := by
      rcases htok.1.2.1 with hneg | ⟨hge0, hlt⟩
      · have hpb : pb = uOne := by simp [pb, hneg]
        rw [hpb]
        refine ⟨by norm_num, ?_⟩
        rw [Finset.sum_eq_single (0 : Fin 11)]
        · simp [uOne, yExt]
        · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [uOne, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hnotneg : ¬ (t.2.1 < 0) := by omega
        have hpb : pb = lins.getD t.2.1.toNat uOne := by simp [pb, hnotneg]
        rw [hpb]
        exact hlin_nn _ (hgetD_mem lins t.2.1.toNat uOne hlt)
    have hden_pos : (0 : ℤ) < 2 * t.2.2.denZ * pa.1 * pb.1 := by
      have h1 := QInt.denZ_pos t.2.2
      have h2 := ha_ok.1
      have h3 := hb_ok.1
      positivity
    have hcoef_nn : (0 : ℝ) ≤ ((t.2.2.num * (c.D_cell / (2 * t.2.2.denZ * pa.1 * pb.1)) : ℤ) : ℝ) := by
      have hnum_nn : 0 ≤ t.2.2.num := by simp only [QInt.nonnegB, decide_eq_true_eq] at htok; exact htok.2
      exact_mod_cast mul_nonneg hnum_nn (Int.ediv_nonneg (le_of_lt hDc_pos) (le_of_lt hden_pos))
    have hprod_nn : 0 ≤ 2 * (∑ i : Fin 11, (pa.2 i : ℝ) * yExt y i) * (∑ j : Fin 11, (pb.2 j : ℝ) * yExt y j) :=
      mul_nonneg (mul_nonneg (by norm_num) ha_ok.2) hb_ok.2
    exact mul_nonneg hcoef_nn hprod_nn
  -- 4. `evalQuad11Z (cellLhsMatZ c) y ≤ c.D_cell * perVal`!
  have hLHS_le : evalQuad11Z (cellLhsMatZ c) y ≤ (c.D_cell : ℝ) * perVal := by
    unfold cellLhsMatZ
    rw [evalQuad11Z_sum]
    have hDB_pos : (0 : ℤ) < D_BOUND := by norm_num [D_BOUND]
    have hstep : ∀ (L : List (ℕ × QInt)),
        (∀ p ∈ L, (p.1 < 51 ∧ c.D_cell % (D_BOUND * p.2.denZ) = 0) ∧ QInt.nonnegB p.2 = true) →
        (L.map (fun p => evalQuad11Z (if h : p.1 < 51 then zScale (p.2.num * (c.D_cell / (D_BOUND * p.2.denZ))) (boundMatZ ⟨p.1, h⟩) else zZero) y)).sum ≤
          (c.D_cell : ℝ) * ((L.map Prod.snd).map QInt.toReal).sum * perVal := by
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
        have hp := hL p (by simp)
        simp only [List.map_cons, List.sum_cons, hp.1.1, ↓reduceDIte, evalQuad11Z_scale]
        have hd_pos : (0 : ℤ) < D_BOUND * p.2.denZ := mul_pos hDB_pos (QInt.denZ_pos p.2)
        have hcoef_eq : ((p.2.num * (c.D_cell / (D_BOUND * p.2.denZ)) : ℤ) : ℝ) =
            (c.D_cell : ℝ) * p.2.toReal / (D_BOUND : ℝ) := by
          rw [QInt.int_mul_div_toReal hd_pos.ne' hp.1.2]
          simp only [QInt.toReal, QInt.denZ]
          have hDB_ne : (D_BOUND : ℝ) ≠ 0 := by exact_mod_cast hDB_pos.ne'
          have hpd_ne := QInt.den_ne_zero p.2
          push_cast; field_simp [hDB_ne, hpd_ne]
        have hcoef_nn : (0 : ℝ) ≤ ((p.2.num * (c.D_cell / (D_BOUND * p.2.denZ)) : ℤ) : ℝ) := by
          rw [hcoef_eq]
          exact div_nonneg (mul_nonneg (le_of_lt hDc_r) (QInt.nonnegB_sound hp.2)) (by exact_mod_cast le_of_lt hDB_pos)
        have h1 : ((p.2.num * (c.D_cell / (D_BOUND * p.2.denZ)) : ℤ) : ℝ) * evalQuad11Z (boundMatZ ⟨p.1, hp.1.1⟩) y ≤
            (c.D_cell : ℝ) * p.2.toReal * perVal := by
          have hb := mul_le_mul_of_nonneg_left (hB ⟨p.1, hp.1.1⟩) hcoef_nn
          have hDB_ne : (D_BOUND : ℝ) ≠ 0 := by exact_mod_cast hDB_pos.ne'
          calc ((p.2.num * (c.D_cell / (D_BOUND * p.2.denZ)) : ℤ) : ℝ) * evalQuad11Z (boundMatZ ⟨p.1, hp.1.1⟩) y
              ≤ ((p.2.num * (c.D_cell / (D_BOUND * p.2.denZ)) : ℤ) : ℝ) * ((D_BOUND : ℝ) * perVal) := hb
            _ = (c.D_cell : ℝ) * p.2.toReal / (D_BOUND : ℝ) * ((D_BOUND : ℝ) * perVal) := by rw [hcoef_eq]
            _ = (c.D_cell : ℝ) * p.2.toReal * perVal := by field_simp [hDB_ne]
        have h2 := ih (fun q hq => hL q (by simp [hq]))
        linarith
    have hmain := hstep c.lam hlam_ok
    rw [QInt.sumEqOneB_sound hlam_sum, mul_one] at hmain
    rw [List.map_map]
    exact hmain
  -- 5. `(c.D_cell : ℝ) * F20_mod y ≤ evalQuad11Z (cellUbMatZ c) y`!
  have hUB_ge : (c.D_cell : ℝ) * F20_mod y ≤ evalQuad11Z (cellUbMatZ c) y := by
    have hevalA : evalQuad11Z zA2 y = 2 * (y 0 + y 1 + y 2 + y 3 + y 4) := by
      simp only [zA2, evalQuad11Z_sum, List.finRange, List.ofFn_succ, List.ofFn_zero,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalQuad11Z_y2, Fin.val_zero, Fin.val_succ, add_zero]
      change 2 * y 0 + (2 * y 1 + (2 * y 2 + (2 * y 3 + 2 * y 4))) = _; ring
    have hevalB : evalQuad11Z zB2 y = 2 * (y 5 + y 6 + y 7 + y 8 + y 9) := by
      simp only [zB2, evalQuad11Z_sum, List.finRange, List.ofFn_succ, List.ofFn_zero,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalQuad11Z_y2, Fin.val_zero, Fin.val_succ, add_zero]
      change 2 * y 5 + (2 * y 6 + (2 * y 7 + (2 * y 8 + 2 * y 9))) = _; ring
    have hevalAsq : evalQuad11Z zAsq2 y = 2 * (y 0 + y 1 + y 2 + y 3 + y 4) ^ 2 := by
      rw [zAsq2, evalQuad11Z_linProd2]
      have h1 : ∑ i : Fin 11, (((if 1 ≤ i.val ∧ i.val ≤ 5 then (1 : ℤ) else 0 : ℤ) : ℝ)) * yExt y i =
          y 0 + y 1 + y 2 + y 3 + y 4 := by
        rw [hsum11]; simp [yExt]
      rw [h1]; ring
    have hevalBsq : evalQuad11Z zBsq2 y = 2 * (y 5 + y 6 + y 7 + y 8 + y 9) ^ 2 := by
      rw [zBsq2, evalQuad11Z_linProd2]
      have h1 : ∑ i : Fin 11, (((if 6 ≤ i.val ∧ i.val ≤ 10 then (1 : ℤ) else 0 : ℤ) : ℝ)) * yExt y i =
          y 5 + y 6 + y 7 + y 8 + y 9 := by
        rw [hsum11]; simp [yExt]
      rw [h1]; ring
    have hevalMdiag : evalQuad11Z zMdiag2 y = 2 * (y 0 * y 5 + y 1 * y 6 + y 2 * y 7 + y 3 * y 8 + y 4 * y 9) := by
      simp only [zMdiag2, evalQuad11Z_sum, List.finRange, List.ofFn_succ, List.ofFn_zero,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalQuad11Z_yy2, Fin.val_zero, Fin.val_succ, add_zero]
      change 2 * y 0 * y 5 + (2 * y 1 * y 6 + (2 * y 2 * y 7 + (2 * y 3 * y 8 + 2 * y 4 * y 9))) = _; ring
    have hevalMout : evalQuad11Z zMout2 y = 2 * (y 0 * y 2 + y 1 * y 3 + y 2 * y 4 + y 3 * y 0 + y 4 * y 1) := by
      simp only [zMout2, evalQuad11Z_sum, List.finRange, List.ofFn_succ, List.ofFn_zero,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalQuad11Z_yy2, Fin.val_zero, Fin.val_succ, add_zero]
      change 2 * y 0 * y 2 + (2 * y 1 * y 3 + (2 * y 2 * y 4 + (2 * y 3 * y 0 + 2 * y 4 * y 1))) = _; ring
    have hevalMin : evalQuad11Z zMin2 y = 2 * (y 5 * y 6 + y 6 * y 7 + y 7 * y 8 + y 8 * y 9 + y 9 * y 5) := by
      simp only [zMin2, evalQuad11Z_sum, List.finRange, List.ofFn_succ, List.ofFn_zero,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalQuad11Z_yy2, Fin.val_zero, Fin.val_succ, add_zero]
      change 2 * y 5 * y 6 + (2 * y 6 * y 7 + (2 * y 7 * y 8 + (2 * y 8 * y 9 + 2 * y 9 * y 5))) = _; ring
    have hA_cap : (y 0 + y 1 + y 2 + y 3 + y 4) / 5 ≤ c.s1.toReal ^ 2 := by
      rcases hs1_cap with hcapT | hcapY
      · have hR : (c.T_hi.num : ℝ) * (c.s1.den : ℝ) ^ 2 ≤ 5 * (c.s1.num : ℝ) ^ 2 * (c.T_hi.den : ℝ) := by exact_mod_cast hcapT
        have hd1 : (0 : ℝ) < (c.s1.den : ℝ) := by exact_mod_cast QInt.den_pos c.s1
        have hdT : (0 : ℝ) < (c.T_hi.den : ℝ) := by exact_mod_cast QInt.den_pos c.T_hi
        have hTle : c.T_hi.toReal / 5 ≤ c.s1.toReal ^ 2 := by
          simp only [QInt.toReal, div_pow, div_div]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        nlinarith [hy_nn 5, hy_nn 6, hy_nn 7, hy_nn 8, hy_nn 9, hsum10, hT_hi]
      · have hR : (c.y0_hi.num : ℝ) * (c.s1.den : ℝ) ^ 2 ≤ (c.s1.num : ℝ) ^ 2 * (c.y0_hi.den : ℝ) := by exact_mod_cast hcapY
        have hd1 : (0 : ℝ) < (c.s1.den : ℝ) := by exact_mod_cast QInt.den_pos c.s1
        have hdY : (0 : ℝ) < (c.y0_hi.den : ℝ) := by exact_mod_cast QInt.den_pos c.y0_hi
        have hYle : c.y0_hi.toReal ≤ c.s1.toReal ^ 2 := by
          simp only [QInt.toReal, div_pow]
          rw [div_le_div_iff₀ hdY (by positivity)]
          nlinarith
        nlinarith [hy0_max 0, hy0_max 1, hy0_max 2, hy0_max 3, hy0_max 4, hy0_hi]
    have hB_cap : (y 5 + y 6 + y 7 + y 8 + y 9) / 5 ≤ c.s1.toReal ^ 2 := by
      rcases hs1_cap with hcapT | hcapY
      · have hR : (c.T_hi.num : ℝ) * (c.s1.den : ℝ) ^ 2 ≤ 5 * (c.s1.num : ℝ) ^ 2 * (c.T_hi.den : ℝ) := by exact_mod_cast hcapT
        have hd1 : (0 : ℝ) < (c.s1.den : ℝ) := by exact_mod_cast QInt.den_pos c.s1
        have hdT : (0 : ℝ) < (c.T_hi.den : ℝ) := by exact_mod_cast QInt.den_pos c.T_hi
        have hTle : c.T_hi.toReal / 5 ≤ c.s1.toReal ^ 2 := by
          simp only [QInt.toReal, div_pow, div_div]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        nlinarith [hy_nn 0, hy_nn 1, hy_nn 2, hy_nn 3, hy_nn 4, hsum10, hT_hi]
      · have hR : (c.y0_hi.num : ℝ) * (c.s1.den : ℝ) ^ 2 ≤ (c.s1.num : ℝ) ^ 2 * (c.y0_hi.den : ℝ) := by exact_mod_cast hcapY
        have hd1 : (0 : ℝ) < (c.s1.den : ℝ) := by exact_mod_cast QInt.den_pos c.s1
        have hdY : (0 : ℝ) < (c.y0_hi.den : ℝ) := by exact_mod_cast QInt.den_pos c.y0_hi
        have hYle : c.y0_hi.toReal ≤ c.s1.toReal ^ 2 := by
          simp only [QInt.toReal, div_pow]
          rw [div_le_div_iff₀ hdY (by positivity)]
          nlinarith
        nlinarith [hy0_max 5, hy0_max 6, hy0_max 7, hy0_max 8, hy0_max 9, hy0_hi]
    -- Helper for `secantPartZ` evaluation!
    have hsec_eval : ∀ (e a b d : QInt) (zSq2 zLin2 : Fin 11 → Fin 11 → ℤ) (S : ℝ),
        evalQuad11Z zSq2 y = 2 * S ^ 2 → evalQuad11Z zLin2 y = 2 * S →
        c.D_cell % (25 * e.denZ * a.denZ) = 0 →
        c.D_cell % (5 * e.denZ * b.denZ) = 0 →
        c.D_cell % (e.denZ * d.denZ) = 0 →
        evalQuad11Z (secantPartZ c.D_cell e a b d zSq2 zLin2) y =
          (c.D_cell : ℝ) * e.toReal * ((2 * a.toReal / 25) * S ^ 2 + (2 * b.toReal / 5) * S + 2 * d.toReal) := by
      intro e a b d zSq2 zLin2 S hsq hlin hda hdb hdd
      unfold secantPartZ
      simp only [evalQuad11Z_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        evalQuad11Z_scale, evalQuad11Z_const, hsq, hlin, add_zero]
      have he_ne := QInt.den_ne_zero e
      have ha_ne := QInt.den_ne_zero a
      have hb_ne := QInt.den_ne_zero b
      have hd_ne := QInt.den_ne_zero d
      have h1 : ((e.num * a.num * (c.D_cell / (25 * e.denZ * a.denZ)) : ℤ) : ℝ) =
          (c.D_cell : ℝ) * e.toReal * a.toReal / 25 := by
        have hd_p : (25 * e.denZ * a.denZ) ≠ 0 := by have := QInt.denZ_pos e; have := QInt.denZ_pos a; positivity
        rw [QInt.int_mul_div_toReal hd_p hda]; simp only [QInt.toReal, QInt.denZ]; push_cast; field_simp [he_ne, ha_ne]
      have h2 : ((e.num * b.num * (c.D_cell / (5 * e.denZ * b.denZ)) : ℤ) : ℝ) =
          (c.D_cell : ℝ) * e.toReal * b.toReal / 5 := by
        have hd_p : (5 * e.denZ * b.denZ) ≠ 0 := by have := QInt.denZ_pos e; have := QInt.denZ_pos b; positivity
        rw [QInt.int_mul_div_toReal hd_p hdb]; simp only [QInt.toReal, QInt.denZ]; push_cast; field_simp [he_ne, hb_ne]
      have h3 : ((2 * e.num * d.num * (c.D_cell / (e.denZ * d.denZ)) : ℤ) : ℝ) =
          2 * (c.D_cell : ℝ) * e.toReal * d.toReal := by
        have hd_p : (e.denZ * d.denZ) ≠ 0 := by have := QInt.denZ_pos e; have := QInt.denZ_pos d; positivity
        have h3' := QInt.int_mul_div_toReal (n := 2 * e.num * d.num) hd_p hdd
        rw [h3']; simp only [QInt.toReal, QInt.denZ]; push_cast; field_simp [he_ne, hd_ne]
      rw [h1, h2, h3]; ring
    -- Helper for `eta` convex combinations!
    have h_eta_bound : ∀ (eta : List QInt) (zSq2 zLin2 zM2 : Fin 11 → Fin 11 → ℤ) (S Mval val : ℝ),
        eta.length = c.secants.length + 1 →
        (∀ x ∈ eta, QInt.nonnegB x = true ∧ c.D_cell % (5 * x.denZ) = 0) →
        (eta.map QInt.toReal).sum = 1 →
        (∀ x ∈ List.zipWith (fun e t => decide (c.D_cell % (25 * e.denZ * t.2.1.denZ) = 0 ∧
            c.D_cell % (5 * e.denZ * t.2.2.1.denZ) = 0 ∧ c.D_cell % (e.denZ * t.2.2.2.denZ) = 0)) eta c.secants, x = true) →
        evalQuad11Z zSq2 y = 2 * S ^ 2 → evalQuad11Z zLin2 y = 2 * S → evalQuad11Z zM2 y = 2 * Mval →
        (∀ t ∈ c.secants, val ≤ (2 * t.2.1.toReal / 25) * S ^ 2 + (2 * t.2.2.1.toReal / 5) * S + 2 * t.2.2.2.toReal) →
        val ≤ (2 / 5 : ℝ) * Mval →
        (c.D_cell : ℝ) * val ≤
          ((List.zipWith (fun e t => secantPartZ c.D_cell e t.2.1 t.2.2.1 t.2.2.2 zSq2 zLin2) eta c.secants).map
            (fun M => evalQuad11Z M y)).sum +
          ((match eta.getLast? with
            | some e => [zScale (e.num * (c.D_cell / (5 * e.denZ))) zM2]
            | none => []).map (fun M => evalQuad11Z M y)).sum := by
      intro eta zSq2 zLin2 zM2 S Mval val hlen hok hsum hdiv hsq hlin hm hsec_ub hm_ub
      have hrec : ∀ (es : List QInt) (secs : List (QInt × QInt × QInt × QInt)),
          es.length = secs.length + 1 →
          (∀ x ∈ es, QInt.nonnegB x = true ∧ c.D_cell % (5 * x.denZ) = 0) →
          (∀ x ∈ List.zipWith (fun e t => decide (c.D_cell % (25 * e.denZ * t.2.1.denZ) = 0 ∧
              c.D_cell % (5 * e.denZ * t.2.2.1.denZ) = 0 ∧ c.D_cell % (e.denZ * t.2.2.2.denZ) = 0)) es secs, x = true) →
          (∀ t ∈ secs, val ≤ (2 * t.2.1.toReal / 25) * S ^ 2 + (2 * t.2.2.1.toReal / 5) * S + 2 * t.2.2.2.toReal) →
          (c.D_cell : ℝ) * (es.map QInt.toReal).sum * val ≤
            ((List.zipWith (fun e t => secantPartZ c.D_cell e t.2.1 t.2.2.1 t.2.2.2 zSq2 zLin2) es secs).map
              (fun M => evalQuad11Z M y)).sum +
            ((match es.getLast? with
              | some e => [zScale (e.num * (c.D_cell / (5 * e.denZ))) zM2]
              | none => []).map (fun M => evalQuad11Z M y)).sum := by
        intro es secs
        induction secs generalizing es with
        | nil =>
          intro hl ho _ _
          cases es with
          | nil => simp at hl
          | cons e rest =>
            cases rest with
            | cons _ _ => simp at hl
            | nil =>
              have he := ho e (by simp)
              simp only [List.zipWith_nil_right, List.map_nil, List.sum_nil, zero_add,
                List.getLast?_singleton, List.map_cons, List.sum_cons, add_zero, evalQuad11Z_scale, hm]
              have h5ne : (5 * e.denZ) ≠ 0 := by have := QInt.denZ_pos e; positivity
              have hcoef : ((e.num * (c.D_cell / (5 * e.denZ)) : ℤ) : ℝ) = (c.D_cell : ℝ) * e.toReal / 5 := by
                rw [QInt.int_mul_div_toReal h5ne he.2]; simp only [QInt.toReal, QInt.denZ]; push_cast
                have he_ne := QInt.den_ne_zero e; field_simp [he_ne]
              rw [hcoef]
              have hnn : 0 ≤ (c.D_cell : ℝ) * e.toReal := mul_nonneg (le_of_lt hDc_r) (QInt.nonnegB_sound he.1)
              have hmul := mul_le_mul_of_nonneg_left hm_ub hnn
              linarith
        | cons t ts ih =>
          intro hl ho hd hs_ub
          cases es with
          | nil => simp at hl
          | cons e es' =>
            cases es' with
            | nil => simp at hl
            | cons e2 es'' =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
              have he := ho e (by simp)
              rw [List.zipWith_cons_cons] at hd
              have hd0 : c.D_cell % (25 * e.denZ * t.2.1.denZ) = 0 ∧
                  c.D_cell % (5 * e.denZ * t.2.2.1.denZ) = 0 ∧ c.D_cell % (e.denZ * t.2.2.2.denZ) = 0 := by
                have := hd _ List.mem_cons_self
                exact decide_eq_true_eq.mp this
              have hlast : (e :: e2 :: es'').getLast? = (e2 :: es'').getLast? := rfl
              simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, hlast]
              rw [hsec_eval e t.2.1 t.2.2.1 t.2.2.2 zSq2 zLin2 S hsq hlin hd0.1 hd0.2.1 hd0.2.2]
              have hnn : 0 ≤ (c.D_cell : ℝ) * e.toReal := mul_nonneg (le_of_lt hDc_r) (QInt.nonnegB_sound he.1)
              have h1 := mul_le_mul_of_nonneg_left (hs_ub t (by simp)) hnn
              have h2 := ih (e2 :: es'') (by simp [hl]) (fun x hx => ho x (by simp [hx]))
                (fun x hx => hd x (List.mem_cons_of_mem _ hx))
                (fun t' ht' => hs_ub t' (by simp [ht']))
              simp only [List.map_cons, List.sum_cons] at h2 ⊢
              linarith
      have hfin := hrec eta c.secants hlen hok hdiv hsec_ub
      rwa [hsum, mul_one] at hfin
    have hA_ge := h_eta_bound c.etaA zAsq2 zA2 zMout2 (y 0 + y 1 + y 2 + y 3 + y 4)
      (y 0 * y 2 + y 1 * y 3 + y 2 * y 4 + y 3 * y 0 + y 4 * y 1)
      (2 * Real.sqrt (y 0 * y 1 * y 2 * y 3 * y 4))
      hetaA_len hetaA_ok (QInt.sumEqOneB_sound hetaA_sum)
      (fun x hx => by simpa using hetaA_div x hx)
      hevalAsq hevalA hevalMout
      (fun t ht => cycle5_secant_bound (hy_nn 0) (hy_nn 1) (hy_nn 2) (hy_nn 3) (hy_nn 4) c.s1 t.1 t.2.1 t.2.2.1 t.2.2.2 (hsec_ok t ht) hA_cap)
      (cycle5_matching_bound (hy_nn 0) (hy_nn 1) (hy_nn 2) (hy_nn 3) (hy_nn 4) (hy_le1 0) (hy_le1 1) (hy_le1 2) (hy_le1 3) (hy_le1 4))
    have hB_ge := h_eta_bound c.etaB zBsq2 zB2 zMin2 (y 5 + y 6 + y 7 + y 8 + y 9)
      (y 5 * y 6 + y 6 * y 7 + y 7 * y 8 + y 8 * y 9 + y 9 * y 5)
      (2 * Real.sqrt (y 5 * y 6 * y 7 * y 8 * y 9))
      hetaB_len hetaB_ok (QInt.sumEqOneB_sound hetaB_sum)
      (fun x hx => by simpa using hetaB_div x hx)
      hevalBsq hevalB hevalMin
      (fun t ht => cycle5_secant_bound (hy_nn 5) (hy_nn 6) (hy_nn 7) (hy_nn 8) (hy_nn 9) c.s1 t.1 t.2.1 t.2.2.1 t.2.2.2 (hsec_ok t ht) hB_cap)
      (by
        have hcm := cycle5_matching_bound (hy_nn 5) (hy_nn 7) (hy_nn 9) (hy_nn 6) (hy_nn 8)
          (hy_le1 5) (hy_le1 7) (hy_le1 9) (hy_le1 6) (hy_le1 8)
        have e1 : y 5 * y 7 * y 9 * y 6 * y 8 = y 5 * y 6 * y 7 * y 8 * y 9 := by ring
        have e2 : y 5 * y 9 + y 7 * y 6 + y 9 * y 8 + y 6 * y 5 + y 8 * y 7 =
            y 5 * y 6 + y 6 * y 7 + y 7 * y 8 + y 8 * y 9 + y 9 * y 5 := by ring
        rwa [e1, e2] at hcm)
    -- 4-cycle bounds `hQ_ge`
    have hfr3 : List.finRange 3 = [(0 : Fin 3), 1, 2] := rfl
    have hfr5 : List.finRange 5 = [(0 : Fin 5), 1, 2, 3, 4] := rfl
    have hQ_ge : ∀ k : Fin 5,
        (c.D_cell : ℝ) * (2 * Real.sqrt (y ⟨(k.val + 1) % 5, by omega⟩ * y ⟨(k.val + 3) % 5, by omega⟩ *
          y ⟨5 + (k.val + 4) % 5, by omega⟩ * y ⟨5 + k.val, by omega⟩)) ≤
        (((List.finRange 3).map fun j =>
          let w := (c.qw.getD k.val []).getD j.val QInt.zero
          zScale (w.num * (c.D_cell / (2 * w.denZ))) (qSplitMat2 k j)).map (fun M => evalQuad11Z M y)).sum := by
      intro k
      have hk_lt : k.val < c.qw.length := by omega
      have hrow_mem : c.qw.getD k.val [] ∈ c.qw := hgetD_mem c.qw k.val [] hk_lt
      have hrow_ok := hqw_ok _ hrow_mem
      rcases hrow_ok with ⟨⟨hrow_len, hrow_all⟩, hrow_sum⟩
      have hr_ex : ∃ w0 w1 w2, c.qw.getD k.val [] = [w0, w1, w2] := by
        generalize c.qw.getD k.val [] = r at hrow_len
        match r with
        | [w0, w1, w2] => exact ⟨w0, w1, w2, rfl⟩
        | [] => simp at hrow_len
        | [_] => simp at hrow_len
        | [_, _] => simp at hrow_len
        | _ :: _ :: _ :: _ :: _ => simp at hrow_len
      rcases hr_ex with ⟨w0, w1, w2, hr_eq⟩
      rw [hr_eq] at hrow_all hrow_sum ⊢
      have hok0 := hrow_all w0 (by simp)
      have hok1 := hrow_all w1 (by simp)
      have hok2 := hrow_all w2 (by simp)
      have hwsum : w0.toReal + w1.toReal + w2.toReal = 1 := by
        have hs := QInt.sumEqOneB_sound hrow_sum
        simpa [add_assoc] using hs
      have hcs := cycle4_split_bound
        (hy_nn ⟨(k.val + 1) % 5, by omega⟩) (hy_nn ⟨(k.val + 3) % 5, by omega⟩)
        (hy_nn ⟨5 + (k.val + 4) % 5, by omega⟩) (hy_nn ⟨5 + k.val, by omega⟩)
        (QInt.nonnegB_sound hok0.1) (QInt.nonnegB_sound hok1.1) (QInt.nonnegB_sound hok2.1) hwsum
      have hc_eq : ∀ (w : QInt), c.D_cell % (2 * w.denZ) = 0 →
          ((w.num * (c.D_cell / (2 * w.denZ)) : ℤ) : ℝ) = (c.D_cell : ℝ) * w.toReal / 2 := by
        intro w hm
        have h2ne : (2 * w.denZ) ≠ 0 := by have := QInt.denZ_pos w; positivity
        rw [QInt.int_mul_div_toReal h2ne hm]; simp only [QInt.toReal, QInt.denZ]; push_cast
        have hw_ne := QInt.den_ne_zero w; field_simp [hw_ne]
      rw [hfr3]
      have hv0 : (0 : Fin 3).val = 0 := rfl
      have hv1 : (1 : Fin 3).val = 1 := rfl
      have hv2 : (2 : Fin 3).val = 2 := rfl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        evalQuad11Z_scale, qSplitMat2, evalQuad11Z_add, evalQuad11Z_yy2,
        hv0, hv1, hv2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, add_zero]
      rw [hc_eq w0 hok0.2, hc_eq w1 hok1.2, hc_eq w2 hok2.2]
      have hmul := mul_le_mul_of_nonneg_left hcs (le_of_lt hDc_r)
      linarith
    -- Assemble all parts of `cellUbMatZ c`!
    unfold cellUbMatZ F20_mod
    rw [evalQuad11Z_sum]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, evalQuad11Z_add, evalQuad11Z_const, evalQuad11Z_scale, hevalMdiag, add_zero]
    have hD2 : ((c.D_cell / 2 : ℤ) : ℝ) = (c.D_cell : ℝ) / 2 := by
      have h := QInt.int_mul_div_toReal (n := 1) (d := 2) (by norm_num) hDc_2
      simpa [div_eq_mul_inv] using h
    rw [hD2]
    have hQ5 :
        (c.D_cell : ℝ) * (
          2 * Real.sqrt (y 1 * y 3 * y 9 * y 5) +
          2 * Real.sqrt (y 2 * y 4 * y 5 * y 6) +
          2 * Real.sqrt (y 3 * y 0 * y 6 * y 7) +
          2 * Real.sqrt (y 4 * y 1 * y 7 * y 8) +
          2 * Real.sqrt (y 0 * y 2 * y 8 * y 9)) ≤
        (((List.finRange 5).flatMap fun k =>
          (List.finRange 3).map fun j =>
            let w := (c.qw.getD k.val []).getD j.val QInt.zero
            zScale (w.num * (c.D_cell / (2 * w.denZ))) (qSplitMat2 k j)).map (fun M => evalQuad11Z M y)).sum := by
      have h0 : (c.D_cell : ℝ) * (2 * Real.sqrt (y 1 * y 3 * y 9 * y 5)) ≤ _ := hQ_ge 0
      have h1 : (c.D_cell : ℝ) * (2 * Real.sqrt (y 2 * y 4 * y 5 * y 6)) ≤ _ := hQ_ge 1
      have h2 : (c.D_cell : ℝ) * (2 * Real.sqrt (y 3 * y 0 * y 6 * y 7)) ≤ _ := hQ_ge 2
      have h3 : (c.D_cell : ℝ) * (2 * Real.sqrt (y 4 * y 1 * y 7 * y 8)) ≤ _ := hQ_ge 3
      have h4 : (c.D_cell : ℝ) * (2 * Real.sqrt (y 0 * y 2 * y 8 * y 9)) ≤ _ := hQ_ge 4
      rw [hfr5]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append]
      linarith
    linarith
  have hfinal : (c.D_cell : ℝ) * F20_mod y ≤ (c.D_cell : ℝ) * perVal := by linarith
  exact le_of_mul_le_mul_left hfinal hDc_r

/-! #### 6. The 14 Pure-`ℤ` Kernel-Verified Cell Certificates (`C01`–`C14`) -/

def cell_C01 : CellCert := {
  T_lo := ⟨11, 11⟩
  T_hi := ⟨11, 4⟩
  y0_lo := ⟨0, 0⟩
  y0_hi := ⟨1, 0⟩
  s1 := ⟨7, 7⟩
  secants := [(⟨9, 19⟩, ⟨129743, 112359⟩, ⟨-10779561, 44943999⟩, ⟨3536379, 179775999⟩), (⟨1, 1⟩, ⟨1167, 967⟩, ⟨-281, 967⟩, ⟨441, 15487⟩), (⟨11, 19⟩, ⟨163567, 129959⟩, ⟨-17961119, 51983999⟩, ⟨16500407, 415871999⟩), (⟨3, 4⟩, ⟨182891, 139239⟩, ⟨-706149, 1740499⟩, ⟨186543, 3480999⟩), (⟨13, 19⟩, ⟨203919, 148839⟩, ⟨-28049437, 59535999⟩, ⟨4198467, 59535999⟩)]
  branch := 0
  lam := [(5, ⟨367, 499⟩), (31, ⟨1, 999⟩), (32, ⟨11, 999⟩), (33, ⟨83, 999⟩), (49, ⟨171, 999⟩)]
  qw := [[⟨33, 124⟩, ⟨343, 999⟩, ⟨393, 999⟩], [⟨153, 499⟩, ⟨83, 249⟩, ⟨181, 499⟩], [⟨39, 124⟩, ⟨517, 999⟩, ⟨171, 999⟩], [⟨139, 499⟩, ⟨567, 999⟩, ⟨31, 199⟩], [⟨129, 249⟩, ⟨18, 124⟩, ⟨17, 49⟩]]
  etaA := [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(1, 11, ⟨16, 124⟩), (2, 4, ⟨1, 249⟩), (2, 9, ⟨101, 999⟩), (2, 17, ⟨49, 199⟩), (2, 20, ⟨12, 124⟩), (2, 22, ⟨3, 124⟩), (3, 18, ⟨101, 499⟩), (3, 22, ⟨7, 999⟩), (4, 14, ⟨22, 124⟩), (4, 19, ⟨107, 499⟩), (5, 7, ⟨59, 249⟩), (5, 8, ⟨23, 99⟩), (5, 15, ⟨1, 199⟩), (5, 20, ⟨7, 499⟩), (5, 22, ⟨59, 999⟩), (6, 11, ⟨9, 39⟩), (6, 16, ⟨21, 124⟩), (7, 20, ⟨19, 249⟩), (8, 18, ⟨79, 499⟩), (9, 19, ⟨271, 999⟩), (11, 20, ⟨9, 499⟩), (11, 22, ⟨27, 999⟩), (13, 20, ⟨73, 999⟩), (14, 22, ⟨29, 999⟩), (17, 22, ⟨2, 124⟩), (18, 20, ⟨2, 124⟩), (18, 22, ⟨17, 999⟩), (20, 22, ⟨1, 124⟩), (21, 22, ⟨91, 499⟩)]
  D_G := 28988880000
  D_cell := 158636817941258963180160000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([1607208401, -122060659, 41243365, 248997005, 295379213, 286682549, 80861501, -91139187, -127858435, -277634315, -91139187] : List ℤ),
    ([-122060659, 5178090960, 206498040, -2222500440, -1430137720, -750135000, -3206866760, -1608882840, 275394360, 507305400, -2290121520] : List ℤ),
    ([41243365, 206498040, 6279668400, 902231160, 1845605720, -1019461920, -43483320, -4748108880, 1043599680, -2855404680, 28988880] : List ℤ),
    ([248997005, -2222500440, 902231160, 5844835200, 597847920, 676387560, 1753827240, 260899920, -1805737560, -1174049640, 1956749400] : List ℤ),
    ([295379213, -1430137720, 1845605720, 597847920, 5149102080, 1221108840, 1174049640, -2000232720, 507305400, -3100574200, -202922160] : List ℤ),
    ([286682549, -750135000, -1019461920, 676387560, 1221108840, 6627534960, 550788720, -72472200, -2724954720, 2130682680, -5168447640] : List ℤ),
    ([80861501, -3206866760, -43483320, 1753827240, 1174049640, 550788720, 4453368960, 1304479960, -112379640, -213840720, 1913246440] : List ℤ),
    ([-91139187, -1608882840, -4748108880, 260899920, -2000232720, -72472200, 1304479960, 7468212480, -787550880, 2467630680, 2598080640] : List ℤ),
    ([-127858435, 275394360, 1043599680, -1805737560, 507305400, -2724954720, -112379640, -787550880, 4105502400, -1758678360, 2250214080] : List ℤ),
    ([-277634315, 507305400, -2855404680, -1174049640, -3100574200, 2130682680, -213840720, 2467630680, -1758678360, 7381245840, -3527000040] : List ℤ),
    ([-91139187, -2290121520, 28988880, 1956749400, -202922160, -5168447640, 1913246440, 2598080640, 2250214080, -3527000040, 10454067120] : List ℤ)
  ]
  L_int := [
    ([29389, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-4153, 66463, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([1403, 3195, 74324, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([8473, -32910, 13394, 61376, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([10051, -20890, 25540, -8421, 56080, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([9755, -10677, -13442, 6882, 23204, 70060, 0, 0, 0, 0, 0] : List ℤ),
    ([2751, -48078, 1430, 2103, 2198, -509, 37138, 0, 0, 0, 0] : List ℤ),
    ([-3101, -24401, -62777, 5295, -14816, -11979, 6595, 41764, 0, 0, 0] : List ℤ),
    ([-4351, 3872, 13957, -29790, 438, -32240, 2991, -1726, 34559, 0, 0] : List ℤ),
    ([-9447, 7043, -38543, -5637, -34265, 37308, 8401, 2496, -7524, 47772, 0] : List ℤ),
    ([-3101, -34651, 1938, 13306, -14854, -74636, 5917, 15348, 10107, -18818, 42443] : List ℤ)
  ]
}

theorem cert_C01_dd : checkIntMatrixDD 11 cell_C01.scale cell_C01.H_int cell_C01.L_int = true := by decide
theorem cert_C01_meta : checkCellMeta cell_C01 = true := by decide
theorem cert_C01_eq : checkCellMatEq cell_C01 = true := by decide


def cell_C02 : CellCert := {
  T_lo := ⟨11, 4⟩
  T_hi := ⟨59, 19⟩
  y0_lo := ⟨1, 1⟩
  y0_hi := ⟨1, 0⟩
  s1 := ⟨4, 4⟩
  secants := [(⟨9, 19⟩, ⟨27371, 24999⟩, ⟨-2155977, 9999999⟩, ⟨269001, 15624999⟩), (⟨1, 1⟩, ⟨3879, 3379⟩, ⟨-3533, 13519⟩, ⟨21, 844⟩), (⟨11, 19⟩, ⟨7013, 5831⟩, ⟨-726847, 2332799⟩, ⟨629563, 18224999⟩), (⟨3, 4⟩, ⟨617, 489⟩, ⟨-4491, 12249⟩, ⟨7128, 153124⟩), (⟨13, 19⟩, ⟨44319, 33639⟩, ⟨-5741437, 13455999⟩, ⟨257049, 4204999⟩)]
  branch := 0
  lam := [(14, ⟨1, 499⟩), (32, ⟨179, 499⟩), (34, ⟨333, 999⟩), (36, ⟨47, 199⟩), (50, ⟨9, 124⟩)]
  qw := [[⟨401, 499⟩, ⟨1, 19⟩, ⟨37, 249⟩], [⟨747, 999⟩, ⟨147, 999⟩, ⟨53, 499⟩], [⟨121, 499⟩, ⟨213, 499⟩, ⟨83, 249⟩], [⟨57, 499⟩, ⟨443, 499⟩, ⟨0, 0⟩], [⟨331, 999⟩, ⟨43, 99⟩, ⟨239, 999⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(10, -1, ⟨1, 49⟩), (23, -1, ⟨1, 499⟩), (0, 10, ⟨11, 499⟩), (0, 23, ⟨3, 999⟩), (1, 9, ⟨7, 124⟩), (1, 10, ⟨39, 999⟩), (1, 23, ⟨7, 199⟩), (2, 10, ⟨1199, 999⟩), (2, 23, ⟨53, 999⟩), (3, 10, ⟨349, 999⟩), (3, 14, ⟨83, 499⟩), (3, 23, ⟨3, 999⟩), (4, 10, ⟨489, 499⟩), (4, 21, ⟨83, 499⟩), (4, 23, ⟨113, 999⟩), (5, 10, ⟨26, 124⟩), (5, 16, ⟨31, 199⟩), (5, 23, ⟨3, 999⟩), (6, 9, ⟨97, 499⟩), (6, 10, ⟨33, 499⟩), (6, 17, ⟨71, 249⟩), (6, 23, ⟨3, 499⟩), (7, 10, ⟨479, 499⟩), (7, 23, ⟨4, 124⟩), (8, 10, ⟨13, 499⟩), (8, 23, ⟨1, 124⟩), (9, 10, ⟨173, 999⟩), (9, 20, ⟨271, 999⟩), (9, 23, ⟨3, 249⟩), (10, 10, ⟨23, 499⟩), (10, 11, ⟨153, 499⟩), (10, 12, ⟨9, 199⟩), (10, 13, ⟨11, 499⟩), (10, 14, ⟨3, 124⟩), (10, 15, ⟨11, 499⟩), (10, 16, ⟨3, 124⟩), (10, 17, ⟨4, 124⟩), (10, 18, ⟨11, 499⟩), (10, 19, ⟨101, 999⟩), (10, 20, ⟨1, 39⟩), (10, 21, ⟨3, 199⟩), (10, 22, ⟨7, 199⟩), (10, 23, ⟨97, 999⟩), (11, 23, ⟨3, 999⟩), (12, 21, ⟨29, 99⟩), (12, 23, ⟨3, 999⟩), (13, 23, ⟨3, 999⟩), (14, 23, ⟨83, 999⟩), (15, 23, ⟨3, 999⟩), (16, 18, ⟨57, 999⟩), (16, 21, ⟨9, 249⟩), (16, 23, ⟨73, 499⟩), (17, 21, ⟨71, 999⟩), (17, 23, ⟨3, 499⟩), (18, 19, ⟨159, 999⟩), (18, 23, ⟨3, 999⟩), (19, 21, ⟨13, 499⟩), (19, 23, ⟨1, 199⟩), (20, 23, ⟨1, 249⟩), (21, 23, ⟨3, 999⟩), (22, 23, ⟨171, 999⟩), (23, 23, ⟨1, 499⟩)]
  D_G := 291600000
  D_cell := 1691906920499250000000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([53518604, -20130485, -21136505, -26808125, -33398285, -20028425, -15217025, -12716555, 13352485, -13693415, -7846835] : List ℤ),
    ([-20130485, 27935200, 9710200, 7960600, 11022400, 7669000, 6561000, 874800, -3790800, 4082400, 874800] : List ℤ),
    ([-21136505, 9710200, 115998400, -9098000, 44848000, -40590800, 17204400, -81064800, 15892200, -27847800, 40095000] : List ℤ),
    ([-26808125, 7960600, -9098000, 34933600, 16854400, 27497800, 8602200, 30326400, -17350200, 18370800, -5394600] : List ℤ),
    ([-33398285, 11022400, 44848000, 16854400, 47180800, 1399600, 15163200, -13705200, -6561000, 1312200, 17641800] : List ℤ),
    ([-20028425, 7669000, -40590800, 27497800, 1399600, 100835200, 23328000, 33096600, -36304200, 37762200, -79752600] : List ℤ),
    ([-15217025, 6561000, 17204400, 8602200, 15163200, 23328000, 24727600, -11430800, -9389600, 6502600, -18283400] : List ℤ),
    ([-12716555, 874800, -81064800, 30326400, -13705200, 33096600, -11430800, 104042800, -20616200, 32455000, -5890400] : List ℤ),
    ([13352485, -3790800, 15892200, -17350200, -6561000, -36304200, -9389600, -20616200, 28810000, -17117000, 26185600] : List ℤ),
    ([-13693415, 4082400, -27847800, 18370800, 1312200, 37762200, 6502600, 32455000, -17117000, 30559600, -24990200] : List ℤ),
    ([-7846835, 874800, 40095000, -5394600, 17641800, -79752600, -18283400, -5890400, 26185600, -24990200, 102584800] : List ℤ)
  ]
  L_int := [
    ([6978, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-2885, 3846, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-3029, 253, 10096, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-3842, -812, -2033, 3250, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-4786, -724, 3024, 1240, 2871, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-2870, -159, -4877, 1977, -53, 7749, 0, 0, 0, 0, 0] : List ℤ),
    ([-2181, 70, 1048, 743, 239, 2676, 2505, 0, 0, 0, 0] : List ℤ),
    ([-1822, -1139, -8547, 1545, 237, -2200, -672, 3716, 0, 0, 0] : List ℤ),
    ([1913, 450, 2137, -1628, -530, -2210, -95, -172, 2775, 0, 0] : List ℤ),
    ([-1962, -410, -3337, 1143, 103, 1747, 80, 538, -62, 2432, 0] : List ℤ),
    ([-1124, -616, 3649, -860, 642, -8200, -833, 1380, 645, -274, 3364] : List ℤ)
  ]
}

theorem cert_C02_dd : checkIntMatrixDD 11 cell_C02.scale cell_C02.H_int cell_C02.L_int = true := by decide
theorem cert_C02_meta : checkCellMeta cell_C02 = true := by decide
theorem cert_C02_eq : checkCellMatEq cell_C02 = true := by decide


def cell_C03 : CellCert := {
  T_lo := ⟨11, 4⟩
  T_hi := ⟨103, 39⟩
  y0_lo := ⟨0, 0⟩
  y0_hi := ⟨1, 1⟩
  s1 := ⟨3, 3⟩
  secants := [(⟨9, 19⟩, ⟨2703, 2559⟩, ⟨-102303, 511999⟩, ⟨255879, 16383999⟩), (⟨1, 1⟩, ⟨111, 99⟩, ⟨-97, 399⟩, ⟨9, 399⟩), (⟨11, 19⟩, ⟨31533, 27039⟩, ⟨-1566103, 5407999⟩, ⟨5402529, 173055999⟩), (⟨3, 4⟩, ⟨661, 539⟩, ⟨-128, 374⟩, ⟨21, 499⟩), (⟨13, 19⟩, ⟨40251, 31359⟩, ⟨-2496299, 6271999⟩, ⟨11053107, 200703999⟩)]
  branch := 0
  lam := [(5, ⟨81, 99⟩), (32, ⟨27, 249⟩), (34, ⟨51, 999⟩), (50, ⟨31, 999⟩)]
  qw := [[⟨211, 499⟩, ⟨63, 199⟩, ⟨263, 999⟩], [⟨199, 499⟩, ⟨97, 249⟩, ⟨107, 499⟩], [⟨17, 99⟩, ⟨329, 499⟩, ⟨43, 249⟩], [⟨21, 499⟩, ⟨879, 999⟩, ⟨79, 999⟩], [⟨423, 999⟩, ⟨311, 999⟩, ⟨133, 499⟩]]
  etaA := [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(22, -1, ⟨7, 999⟩), (0, 22, ⟨7, 499⟩), (1, 11, ⟨47, 999⟩), (1, 22, ⟨1, 24⟩), (2, 20, ⟨31, 249⟩), (2, 22, ⟨77, 999⟩), (3, 22, ⟨7, 249⟩), (4, 14, ⟨9, 99⟩), (4, 19, ⟨81, 999⟩), (4, 20, ⟨7, 39⟩), (4, 22, ⟨1, 24⟩), (5, 15, ⟨1, 499⟩), (5, 22, ⟨11, 499⟩), (6, 16, ⟨111, 499⟩), (6, 22, ⟨33, 999⟩), (7, 20, ⟨159, 999⟩), (7, 22, ⟨3, 99⟩), (8, 22, ⟨31, 999⟩), (9, 19, ⟨257, 999⟩), (9, 22, ⟨33, 999⟩), (10, 11, ⟨29, 999⟩), (10, 13, ⟨217, 999⟩), (10, 17, ⟨39, 249⟩), (10, 18, ⟨11, 999⟩), (10, 22, ⟨207, 999⟩), (11, 15, ⟨11, 124⟩), (11, 20, ⟨107, 999⟩), (11, 22, ⟨21, 999⟩), (12, 22, ⟨17, 999⟩), (13, 15, ⟨19, 499⟩), (13, 20, ⟨7, 249⟩), (13, 22, ⟨27, 999⟩), (14, 15, ⟨41, 999⟩), (14, 22, ⟨21, 999⟩), (15, 17, ⟨7, 124⟩), (15, 18, ⟨161, 999⟩), (15, 22, ⟨19, 499⟩), (16, 20, ⟨61, 999⟩), (16, 22, ⟨23, 999⟩), (17, 22, ⟨1, 39⟩), (18, 20, ⟨1, 24⟩), (18, 22, ⟨3, 124⟩), (19, 22, ⟨3, 124⟩), (20, 22, ⟨19, 499⟩), (21, 22, ⟨99, 499⟩), (22, 22, ⟨9, 499⟩)]
  D_G := 6880000
  D_cell := 122077786521600000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([1327135, -520066, -376446, -646056, -423402, -496158, -309452, -402160, -103826, -301110, -393302] : List ℤ),
    ([-520066, 1012736, 145856, 754816, 187216, 1019616, 103280, 10320, -577920, 120400, -436880] : List ℤ),
    ([-376446, 145856, 2079136, 104576, 1102256, 32416, 172000, -1372480, 134160, -928800, 381840] : List ℤ),
    ([-646056, 754816, 104576, 1631936, 314416, 686016, -75680, 402480, -877120, -10320, 275200] : List ℤ),
    ([-423402, 187216, 1102256, 314416, 1088416, -2064, 103200, -646720, 24080, -546880, 498800] : List ℤ),
    ([-496158, 1019616, 32416, 686016, -2064, 2319936, 240800, -337120, -815280, 316480, -1568560] : List ℤ),
    ([-309452, 103280, 172000, -75680, 103200, 240800, 531136, -22624, 266256, 173376, -108624] : List ℤ),
    ([-402160, 10320, -1372480, 402480, -646720, -337120, -22624, 2223616, 142496, 1026496, 692816] : List ℤ),
    ([-103826, -577920, 134160, -877120, 24080, -815280, 266256, 142496, 1494336, 228496, 544896] : List ℤ),
    ([-301110, 120400, -928800, -10320, -546880, 316480, 173376, 1026496, 228496, 1212256, -253104] : List ℤ),
    ([-393302, -436880, 381840, 275200, 498800, -1568560, -108624, 692816, 544896, -253104, 2457536] : List ℤ)
  ]
  L_int := [
    ([1081, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-481, 789, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-348, -27, 1341, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-598, 592, -65, 873, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-392, -2, 720, 147, 486, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-459, 1012, -74, -220, -194, 914, 0, 0, 0, 0, 0] : List ℤ),
    ([-286, -44, 53, -249, -22, 108, 460, 0, 0, 0, 0] : List ℤ),
    ([-372, -214, -1124, 268, -46, -356, 55, 643, 0, 0, 0] : List ℤ),
    ([-96, -791, 59, -530, 42, -179, 194, 114, 577, 0, 0] : List ℤ),
    ([-279, -17, -765, -248, -141, 74, 132, 214, 123, 475, 0] : List ℤ),
    ([-364, -775, 174, 605, 289, -819, -23, 232, 46, -75, 594] : List ℤ)
  ]
}

theorem cert_C03_dd : checkIntMatrixDD 11 cell_C03.scale cell_C03.H_int cell_C03.L_int = true := by decide
theorem cert_C03_meta : checkCellMeta cell_C03 = true := by decide
theorem cert_C03_eq : checkCellMatEq cell_C03 = true := by decide


def cell_C04 : CellCert := {
  T_lo := ⟨103, 39⟩
  T_hi := ⟨59, 19⟩
  y0_lo := ⟨0, 0⟩
  y0_hi := ⟨2, 4⟩
  s1 := ⟨2, 2⟩
  secants := [(⟨9, 19⟩, ⟨534809, 538679⟩, ⟨-12517281, 71823999⟩, ⟨234009, 17955999⟩), (⟨1, 1⟩, ⟨617, 587⟩, ⟨-499, 2351⟩, ⟨11, 587⟩), (⟨11, 19⟩, ⟨708371, 639479⟩, ⟨-65032297, 255791999⟩, ⟨1654433, 63947999⟩), (⟨3, 4⟩, ⟨12647, 10829⟩, ⟨-27147, 90249⟩, ⟨1566, 45124⟩)]
  branch := 0
  lam := [(5, ⟨893, 999⟩), (32, ⟨77, 999⟩), (34, ⟨19, 999⟩), (50, ⟨11, 999⟩)]
  qw := [[⟨433, 999⟩, ⟨289, 999⟩, ⟨139, 499⟩], [⟨38, 124⟩, ⟨17, 39⟩, ⟨271, 999⟩], [⟨0, 0⟩, ⟨717, 999⟩, ⟨283, 999⟩], [⟨9, 249⟩, ⟨797, 999⟩, ⟨167, 999⟩], [⟨211, 999⟩, ⟨63, 99⟩, ⟨159, 999⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(15, -1, ⟨3, 999⟩), (22, -1, ⟨9, 999⟩), (0, 15, ⟨7, 999⟩), (0, 22, ⟨21, 999⟩), (1, 15, ⟨1, 124⟩), (1, 22, ⟨3, 124⟩), (2, 15, ⟨1, 99⟩), (2, 22, ⟨23, 249⟩), (3, 15, ⟨1, 124⟩), (3, 22, ⟨3, 124⟩), (4, 15, ⟨9, 999⟩), (4, 19, ⟨13, 499⟩), (4, 22, ⟨3, 39⟩), (5, 15, ⟨11, 999⟩), (5, 22, ⟨1, 39⟩), (6, 15, ⟨7, 999⟩), (6, 16, ⟨31, 999⟩), (6, 22, ⟨31, 999⟩), (7, 15, ⟨7, 999⟩), (7, 22, ⟨41, 499⟩), (8, 15, ⟨1, 124⟩), (8, 22, ⟨23, 999⟩), (9, 15, ⟨13, 999⟩), (9, 19, ⟨139, 999⟩), (9, 22, ⟨7, 199⟩), (10, 13, ⟨39, 249⟩), (10, 14, ⟨39, 199⟩), (10, 15, ⟨83, 999⟩), (10, 16, ⟨361, 999⟩), (10, 20, ⟨107, 124⟩), (10, 22, ⟨461, 499⟩), (11, 15, ⟨17, 499⟩), (11, 20, ⟨183, 999⟩), (11, 22, ⟨137, 999⟩), (12, 15, ⟨1, 49⟩), (12, 22, ⟨27, 999⟩), (13, 15, ⟨13, 249⟩), (13, 20, ⟨121, 999⟩), (13, 22, ⟨77, 499⟩), (14, 15, ⟨27, 999⟩), (14, 22, ⟨7, 249⟩), (15, 15, ⟨9, 499⟩), (15, 16, ⟨23, 249⟩), (15, 17, ⟨173, 999⟩), (15, 18, ⟨37, 999⟩), (15, 19, ⟨3, 199⟩), (15, 20, ⟨27, 499⟩), (15, 21, ⟨7, 999⟩), (15, 22, ⟨61, 499⟩), (16, 18, ⟨97, 499⟩), (16, 20, ⟨3, 9⟩), (16, 22, ⟨29, 499⟩), (17, 22, ⟨27, 999⟩), (18, 20, ⟨103, 499⟩), (18, 22, ⟨119, 499⟩), (19, 22, ⟨51, 999⟩), (20, 22, ⟨11, 999⟩), (21, 22, ⟨273, 999⟩), (22, 22, ⟨11, 499⟩)]
  D_G := 549952800000
  D_cell := 35197623923966212800000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([158028035609, -92814380150, -79223671580, -53760856940, -84571962560, -23760931700, -20426842850, -38100950960, -51698533940, 3516727180, -86730527300] : List ℤ),
    ([-92814380150, 122299396000, 48055768000, 73244885200, 88093610800, 27432538000, -19357059600, 3574693200, -17323513200, -50320681200, 34097073600] : List ℤ),
    ([-79223671580, 48055768000, 133848404800, 25782679600, 69670192000, 45197292400, 16498584000, -55653944400, 25847781600, -58294996800, 26122758000] : List ℤ),
    ([-53760856940, 73244885200, 25782679600, 118999679200, 38156617600, 64720616800, -6324457200, -11549008800, -75727221600, -3574693200, -24747876000] : List ℤ),
    ([-84571962560, 88093610800, 69670192000, 38156617600, 90402133600, 33207042400, 3849669600, -16773560400, 6324457200, -59228637600, 24472899600] : List ℤ),
    ([-23760931700, 27432538000, 45197292400, 64720616800, 33207042400, 109100528800, 28872522000, -58844949600, -59119926000, -10724079600, -90025994400] : List ℤ),
    ([-20426842850, -19357059600, 16498584000, -6324457200, 3849669600, 28872522000, 35956806400, -5123388800, 16158505600, 15333576400, -14747562800] : List ℤ),
    ([-38100950960, 3574693200, -55653944400, -11549008800, -16773560400, -58844949600, -5123388800, 91502039200, 45747245200, 54930178000, 77478242800] : List ℤ),
    ([-51698533940, -17323513200, 25847781600, -75727221600, 6324457200, -59119926000, 16158505600, 45747245200, 113500151200, 13025053600, 97001567200] : List ℤ),
    ([3516727180, -50320681200, -58294996800, -3574693200, -59228637600, -10724079600, 15333576400, 54930178000, 13025053600, 90402133600, 5050738000] : List ℤ),
    ([-86730527300, 34097073600, 26122758000, -24747876000, 24472899600, -90025994400, -14747562800, 77478242800, 97001567200, 5050738000, 156946422400] : List ℤ)
  ]
  L_int := [
    ([396700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-233966, 258654, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-199707, 5146, 305420, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-135520, 160592, -6902, 272285, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-213189, 147744, 86224, -50925, 111530, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-59897, 51879, 107945, 180021, 113271, 212777, 0, 0, 0, 0, 0] : List ℤ),
    ([-51492, -121415, 22396, 23322, 90264, 71657, 59820, 0, 0, 0, 0] : List ℤ),
    ([-96045, -73057, -243791, -53309, -73071, -78100, -734, 50666, 0, 0, 0] : List ℤ),
    ([-130322, -184859, 2531, -233888, -56271, -42908, 9283, 8244, 42598, 0, 0] : List ℤ),
    ([8865, -186530, -181929, 96686, -82217, 51836, -22251, 19348, 9804, 44882, 0] : List ℤ),
    ([-218630, -65938, -56315, -162243, -141677, -227310, 1851, 23297, 13637, -6193, 46207] : List ℤ)
  ]
}

theorem cert_C04_dd : checkIntMatrixDD 11 cell_C04.scale cell_C04.H_int cell_C04.L_int = true := by decide
theorem cert_C04_meta : checkCellMeta cell_C04 = true := by decide
theorem cert_C04_eq : checkCellMatEq cell_C04 = true := by decide


def cell_C05 : CellCert := {
  T_lo := ⟨103, 39⟩
  T_hi := ⟨59, 19⟩
  y0_lo := ⟨2, 4⟩
  y0_hi := ⟨1, 1⟩
  s1 := ⟨3, 3⟩
  secants := [(⟨9, 19⟩, ⟨2703, 2559⟩, ⟨-102303, 511999⟩, ⟨255879, 16383999⟩), (⟨1, 1⟩, ⟨111, 99⟩, ⟨-97, 399⟩, ⟨9, 399⟩), (⟨11, 19⟩, ⟨31533, 27039⟩, ⟨-1566103, 5407999⟩, ⟨5402529, 173055999⟩), (⟨3, 4⟩, ⟨661, 539⟩, ⟨-128, 374⟩, ⟨21, 499⟩), (⟨13, 19⟩, ⟨40251, 31359⟩, ⟨-2496299, 6271999⟩, ⟨11053107, 200703999⟩)]
  branch := 1
  lam := [(5, ⟨399, 499⟩), (32, ⟨77, 499⟩), (34, ⟨13, 999⟩), (48, ⟨9, 999⟩), (50, ⟨13, 499⟩)]
  qw := [[⟨117, 199⟩, ⟨28, 124⟩, ⟨191, 999⟩], [⟨489, 999⟩, ⟨63, 199⟩, ⟨49, 249⟩], [⟨0, 0⟩, ⟨149, 249⟩, ⟨101, 249⟩], [⟨3, 24⟩, ⟨737, 999⟩, ⟨143, 999⟩], [⟨3, 19⟩, ⟨177, 499⟩, ⟨62, 124⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(24, -1, ⟨1, 124⟩), (0, 24, ⟨2, 124⟩), (1, 24, ⟨21, 999⟩), (2, 21, ⟨7, 99⟩), (2, 24, ⟨37, 499⟩), (3, 24, ⟨1, 49⟩), (4, 21, ⟨13, 249⟩), (4, 22, ⟨7, 199⟩), (4, 24, ⟨67, 499⟩), (5, 22, ⟨7, 999⟩), (5, 24, ⟨19, 499⟩), (6, 17, ⟨11, 199⟩), (6, 24, ⟨19, 499⟩), (7, 21, ⟨2, 24⟩), (7, 24, ⟨47, 999⟩), (8, 24, ⟨9, 499⟩), (9, 22, ⟨133, 999⟩), (9, 24, ⟨9, 199⟩), (10, 11, ⟨1809, 999⟩), (10, 16, ⟨163, 249⟩), (10, 24, ⟨21, 249⟩), (11, 21, ⟨147, 499⟩), (11, 22, ⟨327, 999⟩), (11, 24, ⟨261, 499⟩), (12, 21, ⟨29, 199⟩), (12, 24, ⟨11, 199⟩), (13, 24, ⟨21, 999⟩), (14, 22, ⟨17, 499⟩), (14, 24, ⟨71, 999⟩), (15, 16, ⟨9, 199⟩), (15, 24, ⟨19, 999⟩), (16, 21, ⟨3, 39⟩), (16, 24, ⟨3, 124⟩), (17, 20, ⟨259, 999⟩), (17, 21, ⟨43, 199⟩), (17, 24, ⟨27, 999⟩), (18, 22, ⟨1, 9⟩), (18, 24, ⟨1, 39⟩), (19, 22, ⟨91, 499⟩), (19, 24, ⟨17, 124⟩), (20, 24, ⟨3, 124⟩), (21, 24, ⟨1, 99⟩), (22, 24, ⟨3, 249⟩), (23, 24, ⟨229, 999⟩), (24, 24, ⟨21, 999⟩)]
  D_G := 46508800000
  D_cell := 122077786521600000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([30511139797, -30672405480, -7250573800, -6337838600, -11618912840, -11800297160, -9206268840, -3540334280, -5001873320, -1488133480, -3807759880] : List ℤ),
    ([-30672405480, 44076720000, 1567676800, 9459030400, 12133286400, 11636832000, 6356563200, 4278809600, -1092956800, -4278809600, 3650940800] : List ℤ),
    ([-7250573800, 1567676800, 11520560000, 1056080000, 4691878400, 1901350400, 6580995200, -6293830400, 3441651200, -2371948800, 1302246400] : List ℤ),
    ([-6337838600, 9459030400, 1056080000, 10590384000, 4032643200, 2831526400, 1651062400, 1092956800, -6224067200, -4720643200, 2651001600] : List ℤ),
    ([-11618912840, 12133286400, 4691878400, 4032643200, 5567433600, 5079091200, 4627625600, -674377600, 348816000, -1294134400, 883667200] : List ℤ),
    ([-11800297160, 11636832000, 1901350400, 2831526400, 5079091200, 12636771200, 5627564800, 581360000, -1674316800, 4534608000, -7526313600] : List ℤ),
    ([-9206268840, 6356563200, 6580995200, 1651062400, 4627625600, 5627564800, 5753468800, -2656512000, 1590931200, 497974400, -1563555200] : List ℤ),
    ([-3540334280, 4278809600, -6293830400, 1092956800, -674377600, 581360000, -2656512000, 7846364800, 854902400, 3846608000, 2590870400] : List ℤ),
    ([-5001873320, -1092956800, 3441651200, -6224067200, 348816000, -1674316800, 1590931200, 854902400, 9613699200, 4064009600, 3497792000] : List ℤ),
    ([-1488133480, -4278809600, -2371948800, -4720643200, -1294134400, 4534608000, 497974400, 3846608000, 4064009600, 9334646400, -4493609600] : List ℤ),
    ([-3807759880, 3650940800, 1302246400, 2651001600, 883667200, -7526313600, -1563555200, 2590870400, 3497792000, -4493609600, 11939139200] : List ℤ)
  ]
  L_int := [
    ([174454, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-175820, 114399, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-41562, -50172, 84847, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-36330, 26850, 10528, 91443, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-66602, 3701, 24863, 13691, 15342, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-67641, -2236, -12047, 6135, 52004, 71360, 0, 0, 0, 0, 0] : List ℤ),
    ([-52772, -25540, 36611, 374, 19039, 20313, 11123, 0, 0, 0, 0] : List ℤ),
    ([-20294, 6213, -80446, 11327, -13294, -15761, -4906, 16429, 0, 0, 0] : List ℤ),
    ([-28672, -53619, -5188, -63115, -24067, -30231, -516, 6379, 17178, 0, 0] : List ℤ),
    ([-8530, -50512, -62004, -33043, 20768, 31115, 1135, 8873, 5141, 13827, 0] : List ℤ),
    ([-21827, -1631, 3692, 20373, -60923, -82941, -4960, 5040, 4725, -5605, 16122] : List ℤ)
  ]
}

theorem cert_C05_dd : checkIntMatrixDD 11 cell_C05.scale cell_C05.H_int cell_C05.L_int = true := by decide
theorem cert_C05_meta : checkCellMeta cell_C05 = true := by decide
theorem cert_C05_eq : checkCellMatEq cell_C05 = true := by decide


def cell_C06 : CellCert := {
  T_lo := ⟨103, 39⟩
  T_hi := ⟨59, 19⟩
  y0_lo := ⟨2, 4⟩
  y0_hi := ⟨1, 1⟩
  s1 := ⟨3, 3⟩
  secants := [(⟨9, 19⟩, ⟨2703, 2559⟩, ⟨-102303, 511999⟩, ⟨255879, 16383999⟩), (⟨1, 1⟩, ⟨111, 99⟩, ⟨-97, 399⟩, ⟨9, 399⟩), (⟨11, 19⟩, ⟨31533, 27039⟩, ⟨-1566103, 5407999⟩, ⟨5402529, 173055999⟩), (⟨3, 4⟩, ⟨661, 539⟩, ⟨-128, 374⟩, ⟨21, 499⟩), (⟨13, 19⟩, ⟨40251, 31359⟩, ⟨-2496299, 6271999⟩, ⟨11053107, 200703999⟩)]
  branch := 2
  lam := [(5, ⟨779, 999⟩), (32, ⟨97, 999⟩), (34, ⟨47, 499⟩), (40, ⟨1, 999⟩), (50, ⟨29, 999⟩)]
  qw := [[⟨129, 249⟩, ⟨287, 999⟩, ⟨197, 999⟩], [⟨103, 199⟩, ⟨37, 99⟩, ⟨23, 199⟩], [⟨11, 499⟩, ⟨143, 249⟩, ⟨203, 499⟩], [⟨0, 0⟩, ⟨897, 999⟩, ⟨103, 999⟩], [⟨19, 99⟩, ⟨149, 499⟩, ⟨64, 124⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(24, -1, ⟨9, 999⟩), (0, 24, ⟨17, 999⟩), (1, 24, ⟨31, 999⟩), (2, 21, ⟨17, 249⟩), (2, 22, ⟨23, 199⟩), (2, 24, ⟨2, 24⟩), (3, 22, ⟨19, 499⟩), (3, 24, ⟨9, 199⟩), (4, 21, ⟨31, 249⟩), (4, 24, ⟨77, 999⟩), (5, 24, ⟨19, 999⟩), (6, 24, ⟨31, 999⟩), (7, 21, ⟨129, 999⟩), (7, 24, ⟨13, 249⟩), (8, 24, ⟨3, 99⟩), (9, 24, ⟨3, 99⟩), (10, 11, ⟨1607, 999⟩), (10, 16, ⟨299, 999⟩), (10, 24, ⟨23, 249⟩), (11, 21, ⟨227, 999⟩), (11, 22, ⟨33, 999⟩), (11, 24, ⟨339, 499⟩), (12, 16, ⟨31, 999⟩), (12, 21, ⟨173, 999⟩), (12, 24, ⟨9, 249⟩), (13, 24, ⟨23, 999⟩), (14, 24, ⟨27, 999⟩), (15, 16, ⟨63, 199⟩), (15, 24, ⟨11, 499⟩), (16, 17, ⟨43, 999⟩), (16, 22, ⟨7, 499⟩), (16, 24, ⟨123, 999⟩), (17, 20, ⟨1, 3⟩), (17, 21, ⟨197, 999⟩), (17, 22, ⟨129, 999⟩), (17, 24, ⟨19, 499⟩), (18, 24, ⟨13, 499⟩), (19, 24, ⟨39, 999⟩), (20, 22, ⟨16, 124⟩), (20, 24, ⟨39, 999⟩), (21, 22, ⟨21, 499⟩), (21, 24, ⟨27, 999⟩), (22, 24, ⟨4, 124⟩), (23, 24, ⟨28, 124⟩), (24, 24, ⟨11, 499⟩)]
  D_G := 46508800000
  D_cell := 122077786521600000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([15444634317, -14242698680, -2778279480, -3789845880, -7518688920, -4954891320, -2550386360, -3446843480, -3011986200, -2457368760, -3309642520] : List ℤ),
    ([-14242698680, 27054499200, 3195484800, 3979104000, 10885660800, 11799612800, -1379040000, -2744019200, -5162476800, -209289600, -6255433600] : List ℤ),
    ([-2778279480, 3195484800, 14590140800, 1614185600, 7025430400, 118873600, 883667200, -10378492800, -1255737600, -6046144000, -930176000] : List ℤ),
    ([-3789845880, 3979104000, 1614185600, 9613699200, 6172048000, 1421120000, -1883606400, 1720825600, -6076428800, -2023132800, 1999878400] : List ℤ),
    ([-7518688920, 10885660800, 7025430400, 6172048000, 9381155200, 2149036800, -837158400, -3302124800, -3743958400, -4006787200, 813904000] : List ℤ),
    ([-4954891320, 11799612800, 118873600, 1421120000, 2149036800, 12125174400, -651123200, -1581299200, -4953187200, 3464905600, -9122755200] : List ℤ),
    ([-2550386360, -1379040000, 883667200, -1883606400, -837158400, -651123200, 2358326400, 1211830400, 4334950400, 1753712000, 2165260800] : List ℤ),
    ([-3446843480, -2744019200, -10378492800, 1720825600, -3302124800, -1581299200, 1211830400, 12218192000, 4025612800, 5916249600, 6334828800] : List ℤ),
    ([-3011986200, -5162476800, -1255737600, -6076428800, -3743958400, -4953187200, 4334950400, 4025612800, 11008963200, 3258217600, 6544118400] : List ℤ),
    ([-2457368760, -209289600, -6046144000, -2023132800, -4006787200, 3464905600, 1753712000, 5916249600, 3258217600, 6358083200, -532249600] : List ℤ),
    ([-3309642520, -6255433600, -930176000, 1999878400, 813904000, -9122755200, 2165260800, 6334828800, 6544118400, -532249600, 12078665600] : List ℤ)
  ]
  L_int := [
    ([124033, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-114830, 117508, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-22400, 5305, 118321, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-30555, 4004, 7679, 92437, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-60619, 33401, 46403, 41432, 25703, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-39948, 61378, -9310, 284, -74015, 33712, 0, 0, 0, 0, 0] : List ℤ),
    ([-20562, -31829, 5003, -26211, -6484, 1636, 10253, 0, 0, 0, 0] : List ℤ),
    ([-27790, -50508, -90712, 19153, 4515, -3177, 2249, 14260, 0, 0, 0] : List ℤ),
    ([-24284, -67664, -12177, -69821, 19524, -12419, 5820, 1767, 13591, 0, 0] : List ℤ),
    ([-19812, -21142, -53903, -23042, -40685, 13778, 5143, 4592, 645, 11339, 0] : List ℤ),
    ([-26684, -79310, -9357, 17027, 61244, -26097, 2450, 3337, 4756, -2596, 12657] : List ℤ)
  ]
}

theorem cert_C06_dd : checkIntMatrixDD 11 cell_C06.scale cell_C06.H_int cell_C06.L_int = true := by decide
theorem cert_C06_meta : checkCellMeta cell_C06 = true := by decide
theorem cert_C06_eq : checkCellMatEq cell_C06 = true := by decide


def cell_C07 : CellCert := {
  T_lo := ⟨59, 19⟩
  T_hi := ⟨790, 212⟩
  y0_lo := ⟨13, 24⟩
  y0_hi := ⟨1, 0⟩
  s1 := ⟨7, 7⟩
  secants := [(⟨9, 19⟩, ⟨129743, 112359⟩, ⟨-10779561, 44943999⟩, ⟨3536379, 179775999⟩), (⟨1, 1⟩, ⟨1167, 967⟩, ⟨-281, 967⟩, ⟨441, 15487⟩), (⟨11, 19⟩, ⟨163567, 129959⟩, ⟨-17961119, 51983999⟩, ⟨16500407, 415871999⟩), (⟨3, 4⟩, ⟨182891, 139239⟩, ⟨-706149, 1740499⟩, ⟨186543, 3480999⟩), (⟨13, 19⟩, ⟨203919, 148839⟩, ⟨-28049437, 59535999⟩, ⟨4198467, 59535999⟩)]
  branch := 0
  lam := [(7, ⟨347, 999⟩), (13, ⟨11, 499⟩), (14, ⟨1, 24⟩), (15, ⟨3, 199⟩), (32, ⟨261, 999⟩), (34, ⟨153, 999⟩), (36, ⟨19, 249⟩), (50, ⟨43, 499⟩)]
  qw := [[⟨19, 49⟩, ⟨283, 999⟩, ⟨337, 999⟩], [⟨19, 49⟩, ⟨351, 999⟩, ⟨269, 999⟩], [⟨0, 0⟩, ⟨161, 199⟩, ⟨39, 199⟩], [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], [⟨9, 249⟩, ⟨351, 499⟩, ⟨131, 499⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(1, 12, ⟨14, 124⟩), (1, 17, ⟨1, 124⟩), (2, 10, ⟨103, 199⟩), (2, 21, ⟨21, 124⟩), (3, 10, ⟨57, 99⟩), (4, 10, ⟨547, 999⟩), (4, 21, ⟨121, 499⟩), (5, 16, ⟨19, 999⟩), (6, 17, ⟨197, 999⟩), (7, 10, ⟨71, 999⟩), (7, 21, ⟨27, 249⟩), (9, 20, ⟨217, 999⟩), (9, 21, ⟨81, 999⟩), (10, 11, ⟨113, 249⟩), (10, 19, ⟨39, 124⟩), (10, 23, ⟨59, 499⟩), (12, 21, ⟨123, 999⟩), (16, 18, ⟨53, 999⟩), (16, 19, ⟨23, 124⟩), (17, 21, ⟨1, 7⟩), (19, 21, ⟨7, 199⟩), (22, 23, ⟨28, 124⟩)]
  D_G := 16702266859200000
  D_cell := 56316070369146931928956800000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([7752748887248003, -3746237794215676, -268386713499196, -2291031230148316, -1818357078032956, -749077953706972, -3491243675524416, -2472405397113216, -2615042756090784, -1422166857006720, -2472405397113216] : List ℤ),
    ([-3746237794215676, 2410344279636800, -320476351842400, 2425761756737600, 747183937388000, 840331194872000, 1518621494428800, 1453097216750400, 217129469169600, 643037274079200, 726548608375200] : List ℤ),
    ([-268386713499196, -320476351842400, 5984629387505600, -370583152420000, 2935180895943200, -1657942490336800, 926975810685600, -4586057042608800, 1812195954223200, -3290346571262400, 701495208086400] : List ℤ),
    ([-2291031230148316, 2425761756737600, -370583152420000, 4865577507939200, 656606259420800, 2242036821286400, 810059942671200, 450961205198400, -2373006683764800, -141969268303200, -1444746083320800] : List ℤ),
    ([-1818357078032956, 747183937388000, 2935180895943200, 656606259420800, 2059596675593600, 38622385630400, 1377937015884000, -1937462955667200, 1210914347292000, -1295710471346400, 250534002888000] : List ℤ),
    ([-749077953706972, 840331194872000, -1657942490336800, 2242036821286400, 38622385630400, 6101545255520000, 1494852883898400, -233831736028800, -1686928952779200, 1428043816461600, -4903400112933600] : List ℤ),
    ([-3491243675524416, 1518621494428800, 926975810685600, 810059942671200, 1377937015884000, 1494852883898400, 2303583746443200, 30790663833600, 1543630604349600, 449632125072000, 30790663833600] : List ℤ),
    ([-2472405397113216, 1453097216750400, -4586057042608800, 450961205198400, -1937462955667200, -233831736028800, 30790663833600, 5276587247380800, -27667270173600, 3030132354818400, 1986240676118400] : List ℤ),
    ([-2615042756090784, 217129469169600, 1812195954223200, -2373006683764800, 1210914347292000, -1686928952779200, 1543630604349600, -27667270173600, 3790085496912000, 122653131559200, 2662682483916000] : List ℤ),
    ([-1422166857006720, 643037274079200, -3290346571262400, -141969268303200, -1295710471346400, 1428043816461600, 449632125072000, 3030132354818400, 122653131559200, 2570820016190400, -77774070751200] : List ℤ),
    ([-2472405397113216, 726548608375200, 701495208086400, -1444746083320800, 250534002888000, -4903400112933600, 30790663833600, 1986240676118400, 2662682483916000, -77774070751200, 5610632584564800] : List ℤ)
  ]
  L_int := [
    ([87761872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-42686393, 23186491, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-3058124, -19451700, 74473525, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-26105086, 56560080, 8724898, 29297316, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-20719215, -5919163, 37015586, 4353999, 12472396, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-8535346, 20528680, -17250787, 34427333, 37838821, 51400938, 0, 0, 0, 0, 0] : List ℤ),
    ([-39780871, -7740732, 8791723, 4528961, 13048022, 15879840, 9503595, 0, 0, 0, 0] : List ℤ),
    ([-28171749, 10805726, -59914178, -12727867, -14754429, -14264422, -298423, 11941947, 0, 0, 0] : List ℤ),
    ([-29797026, -45491925, 11227852, -23066807, 729338, -917241, 1782897, 150481, 10926476, 0, 0] : List ℤ),
    ([-16204837, -2099877, -45395316, -1712075, 3519540, 9250797, 291230, 3237610, 1773795, 8824255, 0] : List ℤ),
    ([-28171749, -20529271, 2900538, -35646328, -32619207, -43012834, -444506, 3311429, 1752607, -878578, 11693348] : List ℤ)
  ]
}

theorem cert_C07_dd : checkIntMatrixDD 11 cell_C07.scale cell_C07.H_int cell_C07.L_int = true := by decide
theorem cert_C07_meta : checkCellMeta cell_C07 = true := by decide
theorem cert_C07_eq : checkCellMatEq cell_C07 = true := by decide


def cell_C08 : CellCert := {
  T_lo := ⟨333, 99⟩
  T_hi := ⟨790, 212⟩
  y0_lo := ⟨0, 0⟩
  y0_hi := ⟨13, 24⟩
  s1 := ⟨3, 3⟩
  secants := [(⟨9, 19⟩, ⟨2703, 2559⟩, ⟨-102303, 511999⟩, ⟨255879, 16383999⟩), (⟨1, 1⟩, ⟨111, 99⟩, ⟨-97, 399⟩, ⟨9, 399⟩), (⟨11, 19⟩, ⟨31533, 27039⟩, ⟨-1566103, 5407999⟩, ⟨5402529, 173055999⟩), (⟨3, 4⟩, ⟨661, 539⟩, ⟨-128, 374⟩, ⟨21, 499⟩), (⟨13, 19⟩, ⟨40251, 31359⟩, ⟨-2496299, 6271999⟩, ⟨11053107, 200703999⟩)]
  branch := 0
  lam := [(7, ⟨727, 999⟩), (14, ⟨11, 499⟩), (32, ⟨153, 999⟩), (34, ⟨31, 999⟩), (50, ⟨67, 999⟩)]
  qw := [[⟨197, 999⟩, ⟨203, 499⟩, ⟨397, 999⟩], [⟨109, 999⟩, ⟨483, 999⟩, ⟨51, 124⟩], [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], [⟨0, 0⟩, ⟨19, 19⟩, ⟨1, 19⟩], [⟨69, 249⟩, ⟨181, 249⟩, ⟨0, 0⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(21, -1, ⟨1, 999⟩), (0, 21, ⟨1, 499⟩), (1, 16, ⟨151, 999⟩), (1, 21, ⟨1, 499⟩), (2, 20, ⟨7, 49⟩), (2, 21, ⟨3, 999⟩), (3, 21, ⟨3, 999⟩), (4, 19, ⟨33, 99⟩), (4, 21, ⟨1, 499⟩), (5, 21, ⟨3, 999⟩), (6, 16, ⟨83, 499⟩), (6, 21, ⟨1, 499⟩), (7, 20, ⟨47, 499⟩), (7, 21, ⟨1, 499⟩), (8, 21, ⟨3, 999⟩), (9, 19, ⟨219, 999⟩), (9, 21, ⟨3, 999⟩), (10, 14, ⟨173, 499⟩), (10, 16, ⟨19, 39⟩), (10, 17, ⟨47, 499⟩), (10, 20, ⟨99, 199⟩), (10, 21, ⟨19, 249⟩), (11, 18, ⟨21, 499⟩), (11, 20, ⟨171, 999⟩), (11, 21, ⟨33, 499⟩), (12, 21, ⟨1, 249⟩), (13, 15, ⟨31, 999⟩), (13, 20, ⟨109, 499⟩), (13, 21, ⟨1, 249⟩), (14, 21, ⟨9, 999⟩), (15, 17, ⟨167, 499⟩), (15, 18, ⟨1, 199⟩), (15, 21, ⟨1, 199⟩), (16, 18, ⟨31, 124⟩), (16, 19, ⟨101, 999⟩), (16, 20, ⟨157, 999⟩), (16, 21, ⟨13, 499⟩), (17, 21, ⟨7, 999⟩), (18, 20, ⟨41, 249⟩), (18, 21, ⟨1, 199⟩), (19, 21, ⟨1, 249⟩), (20, 21, ⟨8, 124⟩), (21, 21, ⟨1, 499⟩), (21, 22, ⟨6, 24⟩)]
  D_G := 103671360000000
  D_cell := 216688071075840000000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([12522850733043, -4762194627600, -6321411882000, -4333513554000, -8924081374800, 1572643825200, -1167011164800, -454788921600, -3801818779200, 5453441884800, -9288107150400] : List ℤ),
    ([-4762194627600, 25161775200000, -4695576480000, 1859643360000, 4710605760000, -8116731360000, -15734122560000, 7879023360000, -2902798080000, -14825004480000, 15706211040000] : List ℤ),
    ([-6321411882000, -4695576480000, 32729784480000, 2250404640000, 20157638400000, -5293680480000, 4198690080000, -27345314880000, 11922206400000, -12596070240000, 3680333280000] : List ℤ),
    ([-4333513554000, 1859643360000, 2250404640000, 36254610720000, -3451520160000, 6265676160000, 3110140800000, 0, -25479230400000, 9071244000000, -9434093760000] : List ℤ),
    ([-8924081374800, 4710605760000, 20157638400000, -3451520160000, 31071042720000, 4116489120000, -1140384960000, -21045286080000, 8812065600000, -15371272800000, 881206560000] : List ℤ),
    ([1572643825200, -8116731360000, -5293680480000, 6265676160000, 4116489120000, 22362648480000, 7308830880000, -3576661920000, -12440563200000, 14047469280000, -23716817280000] : List ℤ),
    ([-1167011164800, -15734122560000, 4198690080000, 3110140800000, -1140384960000, 7308830880000, 14729012480000, -3959743840000, 888885920000, 11152350560000, -9713504320000] : List ℤ),
    ([-454788921600, 7879023360000, -27345314880000, 0, -21045286080000, -3576661920000, -3959743840000, 34219228160000, -6188678080000, 7834867040000, 10582158080000] : List ℤ),
    ([-3801818779200, -2902798080000, 11922206400000, -25479230400000, 8812065600000, -12440563200000, 888885920000, -6188678080000, 31420101440000, -13601180320000, 18150167360000] : List ℤ),
    ([5453441884800, -14825004480000, -12596070240000, 9071244000000, -15371272800000, 14047469280000, 11152350560000, 7834867040000, -13601180320000, 25096148480000, -20339818720000] : List ℤ),
    ([-9288107150400, 15706211040000, 3680333280000, -9434093760000, 881206560000, -23716817280000, -9713504320000, 10582158080000, 18150167360000, -20339818720000, 37329368960000] : List ℤ)
  ]
  L_int := [
    ([3417179, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-1393604, 4730106, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-1849892, -1537723, 5108557, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-1268155, 19521, -12827, 5813786, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-2611535, 226456, 3068344, -1157321, 3549617, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([460217, -1580381, -1345295, 1180452, 3146885, 2387746, 0, 0, 0, 0, 0] : List ℤ),
    ([-341513, -3426996, -333332, 471237, 87884, 321968, 1256096, 0, 0, 0, 0] : List ℤ),
    ([-133089, 1626507, -4911445, -45328, -1899822, -636678, 258747, 1582488, 0, 0, 0] : List ℤ),
    ([-1112561, -941473, 1647503, -4618439, -1205861, -818135, 300488, 118347, 1475874, 0, 0] : List ℤ),
    ([1595890, -2663992, -2689669, 1911420, -38122, 1402208, 256730, 6726, -34849, 1297703, 0] : List ℤ),
    ([-2718063, 2519670, 494614, -2222968, -3064566, -2324590, 177795, 696695, 463244, -463734, 1348655] : List ℤ)
  ]
}

theorem cert_C08_dd : checkIntMatrixDD 11 cell_C08.scale cell_C08.H_int cell_C08.L_int = true := by decide
theorem cert_C08_meta : checkCellMeta cell_C08 = true := by decide
theorem cert_C08_eq : checkCellMatEq cell_C08 = true := by decide


def cell_C09 : CellCert := {
  T_lo := ⟨59, 19⟩
  T_hi := ⟨333, 99⟩
  y0_lo := ⟨21, 49⟩
  y0_hi := ⟨13, 24⟩
  s1 := ⟨3, 3⟩
  secants := [(⟨9, 19⟩, ⟨2703, 2559⟩, ⟨-102303, 511999⟩, ⟨255879, 16383999⟩), (⟨1, 1⟩, ⟨111, 99⟩, ⟨-97, 399⟩, ⟨9, 399⟩), (⟨11, 19⟩, ⟨31533, 27039⟩, ⟨-1566103, 5407999⟩, ⟨5402529, 173055999⟩), (⟨3, 4⟩, ⟨661, 539⟩, ⟨-128, 374⟩, ⟨21, 499⟩), (⟨13, 19⟩, ⟨40251, 31359⟩, ⟨-2496299, 6271999⟩, ⟨11053107, 200703999⟩)]
  branch := 1
  lam := [(5, ⟨7, 49⟩), (7, ⟨66, 124⟩), (32, ⟨251, 999⟩), (34, ⟨2, 124⟩), (48, ⟨7, 499⟩), (50, ⟨51, 999⟩)]
  qw := [[⟨81, 124⟩, ⟨24, 124⟩, ⟨4, 24⟩], [⟨523, 999⟩, ⟨37, 124⟩, ⟨181, 999⟩], [⟨0, 0⟩, ⟨531, 999⟩, ⟨469, 999⟩], [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], [⟨0, 0⟩, ⟨413, 999⟩, ⟨587, 999⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(2, 21, ⟨99, 499⟩), (4, 10, ⟨12, 124⟩), (4, 21, ⟨17, 124⟩), (5, 22, ⟨37, 499⟩), (6, 17, ⟨13, 99⟩), (7, 21, ⟨23, 249⟩), (9, 22, ⟨161, 999⟩), (10, 11, ⟨1031, 499⟩), (10, 16, ⟨511, 499⟩), (10, 23, ⟨17, 999⟩), (11, 21, ⟨307, 999⟩), (11, 22, ⟨63, 99⟩), (12, 21, ⟨91, 499⟩), (12, 23, ⟨69, 999⟩), (13, 22, ⟨11, 999⟩), (14, 22, ⟨19, 199⟩), (15, 23, ⟨53, 499⟩), (16, 21, ⟨89, 999⟩), (17, 20, ⟨93, 199⟩), (17, 21, ⟨51, 249⟩), (18, 22, ⟨173, 999⟩), (19, 22, ⟨117, 499⟩), (21, 23, ⟨29, 999⟩), (22, 23, ⟨33, 999⟩), (23, 24, ⟨209, 999⟩)]
  D_G := 1162720000000
  D_cell := 3051944663040000000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([275249120021, -317001198200, -82858458200, 22937434600, -180788550200, -194712122200, -135820354200, 73027412200, -20083205400, 35477369800, 89305492200] : List ℤ),
    ([-317001198200, 579856720000, -2666000000, 66424320000, 178045440000, 143255360000, 42929120000, 4650880000, -62786880000, -174408000000, 11627200000] : List ℤ),
    ([-82858458200, -2666000000, 354289040000, -59057920000, 48402160000, -98100560000, 181965680000, -326815840000, 205220080000, -128480560000, 61042800000] : List ℤ),
    ([22937434600, 66424320000, -59057920000, 398472400000, 6635760000, -10315200000, 48834240000, 48834240000, -266354400000, -226149040000, 32556160000] : List ℤ),
    ([-180788550200, 178045440000, 48402160000, 6635760000, 172904720000, 97909280000, 68019120000, -19184880000, -1744080000, -41368080000, -15696720000] : List ℤ),
    ([-194712122200, 143255360000, -98100560000, -10315200000, 97909280000, 449632080000, 183709760000, 49996960000, -110458400000, 206382800000, -370999200000] : List ℤ),
    ([-135820354200, 42929120000, 181965680000, 48834240000, 68019120000, 183709760000, 258946000000, -199838560000, 18262960000, -9642320000, -178909600000] : List ℤ),
    ([73027412200, 4650880000, -326815840000, 48834240000, -19184880000, 49996960000, -199838560000, 324058320000, -178909600000, 100234720000, -3828720000] : List ℤ),
    ([-20083205400, -62786880000, 205220080000, -266354400000, -1744080000, -110458400000, 18262960000, -178909600000, 275224080000, 48402160000, 70004000000] : List ℤ),
    ([35477369800, -174408000000, -128480560000, -226149040000, -41368080000, 206382800000, -9642320000, 100234720000, 48402160000, 334522800000, -225999760000] : List ℤ),
    ([89305492200, 11627200000, 61042800000, 32556160000, -15696720000, -370999200000, -178909600000, -3828720000, 70004000000, -225999760000, 360102640000] : List ℤ)
  ]
  L_int := [
    ([523660, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-605357, 460837, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-158230, -213636, 531585, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([43802, 201677, -17009, 595451, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-345240, -67157, -38700, 58181, 208067, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-371829, -177577, -366586, 59702, -288595, 239948, 0, 0, 0, 0, 0] : List ℤ),
    ([-259367, -247552, 165618, 189667, -205585, 139067, 65997, 0, 0, 0, 0] : List ℤ),
    ([139456, 193282, -495608, -7867, 111594, -53490, -28282, 66481, 0, 0, 0] : List ℤ),
    ([-38352, -186624, 299636, -372727, 27701, -74055, -12439, 10158, 51759, 0, 0] : List ℤ),
    ([67749, -289464, -337859, -296389, -159799, 116255, -8733, 11458, 10683, 61209, 0] : List ℤ),
    ([170541, 249254, 265766, -34701, 347119, -265269, -32656, 27158, 10675, -4895, 56789] : List ℤ)
  ]
}

theorem cert_C09_dd : checkIntMatrixDD 11 cell_C09.scale cell_C09.H_int cell_C09.L_int = true := by decide
theorem cert_C09_meta : checkCellMeta cell_C09 = true := by decide
theorem cert_C09_eq : checkCellMatEq cell_C09 = true := by decide


def cell_C10 : CellCert := {
  T_lo := ⟨59, 19⟩
  T_hi := ⟨333, 99⟩
  y0_lo := ⟨21, 49⟩
  y0_hi := ⟨13, 24⟩
  s1 := ⟨3, 3⟩
  secants := [(⟨9, 19⟩, ⟨2703, 2559⟩, ⟨-102303, 511999⟩, ⟨255879, 16383999⟩), (⟨1, 1⟩, ⟨111, 99⟩, ⟨-97, 399⟩, ⟨9, 399⟩), (⟨11, 19⟩, ⟨31533, 27039⟩, ⟨-1566103, 5407999⟩, ⟨5402529, 173055999⟩), (⟨3, 4⟩, ⟨661, 539⟩, ⟨-128, 374⟩, ⟨21, 499⟩), (⟨13, 19⟩, ⟨40251, 31359⟩, ⟨-2496299, 6271999⟩, ⟨11053107, 200703999⟩)]
  branch := 2
  lam := [(5, ⟨71, 624⟩), (7, ⟨2567, 4999⟩), (32, ⟨793, 9999⟩), (34, ⟨146, 624⟩), (50, ⟨601, 9999⟩)]
  qw := [[⟨3729, 4999⟩, ⟨1453, 9999⟩, ⟨1089, 9999⟩], [⟨39, 49⟩, ⟨457, 2499⟩, ⟨93, 2499⟩], [⟨0, 0⟩, ⟨437, 2499⟩, ⟨2063, 2499⟩], [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], [⟨31, 9999⟩, ⟨723, 9999⟩, ⟨4623, 4999⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(2, 21, ⟨1137, 4999⟩), (2, 22, ⟨3039, 9999⟩), (3, 22, ⟨393, 1999⟩), (4, 21, ⟨1757, 9999⟩), (7, 10, ⟨229, 4999⟩), (7, 21, ⟨529, 9999⟩), (7, 22, ⟨337, 1999⟩), (8, 22, ⟨1707, 9999⟩), (10, 11, ⟨23807, 9999⟩), (10, 16, ⟨5059, 9999⟩), (10, 23, ⟨237, 1999⟩), (11, 21, ⟨3733, 9999⟩), (12, 16, ⟨843, 4999⟩), (12, 21, ⟨573, 1999⟩), (12, 22, ⟨89, 4999⟩), (12, 23, ⟨913, 9999⟩), (15, 16, ⟨1289, 4999⟩), (15, 23, ⟨199, 1999⟩), (16, 21, ⟨163, 4999⟩), (17, 19, ⟨49, 2499⟩), (17, 20, ⟨6673, 9999⟩), (17, 21, ⟨403, 1999⟩), (17, 22, ⟨257, 1999⟩), (20, 22, ⟨51, 399⟩), (21, 23, ⟨471, 9999⟩), (22, 23, ⟨3, 1249⟩), (23, 24, ⟨87, 399⟩)]
  D_G := 5813600000000
  D_cell := 15259723315200000000
  D_lam := 10000
  D_qw := 10000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([1624015610593, -1965633225000, -1052435843800, -39831716200, -381153985800, -1242447546200, -797253685400, 829036965000, -333313871400, -269532865800, 829036965000] : List ℤ),
    ([-1965633225000, 3351000320000, 816270720000, 85784080000, 228507960000, 1426698720000, 430489280000, -839483840000, 289226600000, 449972640000, -1185393040000] : List ℤ),
    ([-1052435843800, 816270720000, 2555118480000, 384029560000, -269717560000, -702540080000, 732804280000, -1892625280000, 1040053040000, -359571160000, 651704560000] : List ℤ),
    ([-39831716200, 85784080000, 384029560000, 2317923600000, 951436920000, -453136640000, -115109280000, -182837720000, -1196446680000, -1193822760000, 300853800000] : List ℤ),
    ([-381153985800, 228507960000, -269717560000, 951436920000, 1604594880000, 507568560000, 228765160000, 260449280000, -791230960000, -1016515760000, -130806000000] : List ℤ),
    ([-1242447546200, 1426698720000, -702540080000, -453136640000, 507568560000, 2595813680000, 731350880000, 566535320000, -414800360000, 1049936160000, -1865882720000] : List ℤ),
    ([-797253685400, 430489280000, 732804280000, -115109280000, 228765160000, 731350880000, 708137760000, -470286760000, 267466880000, 183751040000, -373781000000] : List ℤ),
    ([829036965000, -839483840000, -1892625280000, -182837720000, 260449280000, 566535320000, -470286760000, 1455185360000, -866192920000, 244212480000, -487429080000] : List ℤ),
    ([-333313871400, 289226600000, 1040053040000, -1196446680000, -791230960000, -414800360000, 267466880000, -866192920000, 1303450400000, 422391520000, 362228560000] : List ℤ),
    ([-269532865800, 449972640000, -359571160000, -1193822760000, -1016515760000, 1049936160000, 183751040000, 244212480000, 422391520000, 1454604000000, -933340000000] : List ℤ),
    ([829036965000, -1185393040000, 651704560000, 300853800000, -130806000000, -1865882720000, -373781000000, -487429080000, 362228560000, -933340000000, 1449371760000] : List ℤ)
  ]
  L_int := [
    ([1273638, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-1543321, 983513, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-826322, -466705, 1285549, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-31274, 38147, 292475, 1492678, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-299264, -237264, -488304, 732874, 825431, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-975510, -80149, -1202624, -86321, -396600, 157672, 0, 0, 0, 0, 0] : List ℤ),
    ([-625966, -544554, -30019, -70432, -61553, 66444, 61961, 0, 0, 0, 0] : List ℤ),
    ([650920, 167863, -992893, 81405, -59871, 26468, -15153, 66861, 0, 0, 0] : List ℤ),
    ([-261702, -116586, 598493, -921316, 85100, -34595, 12518, -12495, 61168, 0, 0] : List ℤ),
    ([-211624, 125436, -370192, -734890, -838677, 77950, -1394, 13061, 6095, 73850, 0] : List ℤ),
    ([650920, -183845, 858601, 51655, 486743, -98706, -8227, -5111, 1133, -10274, 57354] : List ℤ)
  ]
}

theorem cert_C10_dd : checkIntMatrixDD 11 cell_C10.scale cell_C10.H_int cell_C10.L_int = true := by decide
theorem cert_C10_meta : checkCellMeta cell_C10 = true := by decide
theorem cert_C10_eq : checkCellMatEq cell_C10 = true := by decide


def cell_C11 : CellCert := {
  T_lo := ⟨78, 24⟩
  T_hi := ⟨333, 99⟩
  y0_lo := ⟨0, 0⟩
  y0_hi := ⟨21, 49⟩
  s1 := ⟨2, 2⟩
  secants := [(⟨9, 19⟩, ⟨534809, 538679⟩, ⟨-12517281, 71823999⟩, ⟨234009, 17955999⟩), (⟨1, 1⟩, ⟨617, 587⟩, ⟨-499, 2351⟩, ⟨11, 587⟩), (⟨11, 19⟩, ⟨708371, 639479⟩, ⟨-65032297, 255791999⟩, ⟨1654433, 63947999⟩), (⟨3, 4⟩, ⟨12647, 10829⟩, ⟨-27147, 90249⟩, ⟨1566, 45124⟩)]
  branch := 0
  lam := [(7, ⟨399, 499⟩), (32, ⟨133, 999⟩), (34, ⟨29, 999⟩), (40, ⟨1, 999⟩), (50, ⟨39, 999⟩)]
  qw := [[⟨39, 124⟩, ⟨131, 499⟩, ⟨213, 499⟩], [⟨289, 999⟩, ⟨373, 999⟩, ⟨169, 499⟩], [⟨0, 0⟩, ⟨987, 999⟩, ⟨13, 999⟩], [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], [⟨43, 199⟩, ⟨757, 999⟩, ⟨7, 249⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(15, -1, ⟨1, 499⟩), (21, -1, ⟨1, 124⟩), (0, 15, ⟨3, 499⟩), (0, 21, ⟨9, 499⟩), (1, 15, ⟨13, 999⟩), (1, 21, ⟨11, 499⟩), (2, 15, ⟨7, 999⟩), (2, 20, ⟨41, 999⟩), (2, 21, ⟨3, 99⟩), (3, 15, ⟨3, 499⟩), (3, 21, ⟨1, 39⟩), (4, 15, ⟨11, 999⟩), (4, 21, ⟨21, 999⟩), (5, 15, ⟨7, 999⟩), (5, 21, ⟨21, 999⟩), (6, 15, ⟨3, 249⟩), (6, 21, ⟨21, 999⟩), (7, 15, ⟨3, 499⟩), (7, 21, ⟨13, 499⟩), (8, 15, ⟨3, 499⟩), (8, 21, ⟨1, 39⟩), (9, 15, ⟨1, 124⟩), (9, 21, ⟨21, 999⟩), (10, 14, ⟨247, 499⟩), (10, 15, ⟨103, 499⟩), (10, 16, ⟨213, 199⟩), (10, 17, ⟨9, 499⟩), (10, 19, ⟨207, 199⟩), (10, 20, ⟨623, 499⟩), (10, 21, ⟨541, 999⟩), (11, 15, ⟨1, 99⟩), (11, 18, ⟨51, 999⟩), (11, 20, ⟨81, 249⟩), (11, 21, ⟨29, 249⟩), (12, 15, ⟨31, 999⟩), (12, 21, ⟨9, 199⟩), (13, 15, ⟨87, 999⟩), (13, 20, ⟨61, 199⟩), (13, 21, ⟨17, 249⟩), (14, 15, ⟨3, 249⟩), (14, 21, ⟨71, 499⟩), (15, 15, ⟨39, 999⟩), (15, 16, ⟨11, 999⟩), (15, 17, ⟨207, 499⟩), (15, 18, ⟨3, 9⟩), (15, 19, ⟨2, 124⟩), (15, 20, ⟨3, 19⟩), (15, 21, ⟨27, 199⟩), (15, 22, ⟨3, 249⟩), (16, 18, ⟨471, 999⟩), (16, 19, ⟨559, 999⟩), (16, 20, ⟨337, 999⟩), (16, 21, ⟨121, 999⟩), (17, 19, ⟨411, 999⟩), (17, 21, ⟨61, 999⟩), (18, 20, ⟨233, 999⟩), (18, 21, ⟨33, 499⟩), (19, 21, ⟨13, 99⟩), (20, 21, ⟨73, 499⟩), (21, 21, ⟨17, 499⟩), (21, 22, ⟨309, 999⟩)]
  D_G := 2078310000000
  D_cell := 219985149524788830000000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([1388890083592, -224856140425, -557261041825, -355581839425, -587271838225, -562623081625, -611421800425, -257589522925, -493623189625, -383348061025, -299862348325] : List ℤ),
    ([-224856140425, 493352600000, -86495890000, -201122680000, -130460140000, -103122370000, -184250175000, 261867060000, 310707345000, 54036060000, 233809875000] : List ℤ),
    ([-557261041825, -86495890000, 952659110000, 121335110000, 449388350000, -108637885000, 339803685000, -450273855000, 368900025000, -104954655000, 358508475000] : List ℤ),
    ([-355581839425, -201122680000, 121335110000, 807177410000, 88082150000, 191677910000, 276415230000, 141325080000, -452352165000, 315903120000, 65466765000] : List ℤ),
    ([-587271838225, -130460140000, 449388350000, 88082150000, 807177410000, 240837935000, 369939180000, -107032965000, 322138050000, -231012150000, 135090150000] : List ℤ),
    ([-562623081625, -103122370000, -108637885000, 191677910000, 240837935000, 942267560000, 446836650000, 215105085000, -2078310000, 497755245000, -457547940000] : List ℤ),
    ([-611421800425, -184250175000, 339803685000, 276415230000, 369939180000, 446836650000, 532840490000, -24466330000, 101591165000, 234603005000, -46288585000] : List ℤ),
    ([-257589522925, 261867060000, -450273855000, 141325080000, -107032965000, 215105085000, -24466330000, 595189790000, -53562670000, 242916245000, 23654540000] : List ℤ),
    ([-493623189625, 310707345000, 368900025000, -452352165000, 322138050000, -2078310000, 101591165000, -53562670000, 763532900000, -158517325000, 261621035000] : List ℤ),
    ([-383348061025, 54036060000, -104954655000, 315903120000, -231012150000, 497755245000, 234603005000, 242916245000, -158517325000, 653382470000, -212553385000] : List ℤ),
    ([-299862348325, 233809875000, 358508475000, 65466765000, 135090150000, -457547940000, -46288585000, 23654540000, 261621035000, -212553385000, 613894580000] : List ℤ)
  ]
  L_int := [
    ([1171524, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-191935, 663395, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-475672, -268006, 798842, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-303521, -390987, -160017, 721218, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-501289, -341689, 149423, -240919, 585104, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-480249, -294393, -520726, -211470, -125849, 526144, 0, 0, 0, 0, 0] : List ℤ),
    ([-521903, -428736, -29235, -75291, -88787, 52566, 207492, 0, 0, 0, 0] : List ℤ),
    ([-219876, 331123, -583494, 153469, 34263, -114197, 30293, 204036, 0, 0, 0] : List ℤ),
    ([-421351, 346453, 327132, -544129, 84305, -69466, 47984, 5809, 179402, 0, 0] : List ℤ),
    ([-327222, -13219, -330663, 219774, -507953, 279545, 25271, -13532, -16441, 186604, 0] : List ℤ),
    ([-255959, 278390, 389772, 220453, 165396, -433564, 23860, 63173, 23397, -33999, 179830] : List ℤ)
  ]
}

theorem cert_C11_dd : checkIntMatrixDD 11 cell_C11.scale cell_C11.H_int cell_C11.L_int = true := by decide
theorem cert_C11_meta : checkCellMeta cell_C11 = true := by decide
theorem cert_C11_eq : checkCellMatEq cell_C11 = true := by decide


def cell_C12 : CellCert := {
  T_lo := ⟨59, 19⟩
  T_hi := ⟨78, 24⟩
  y0_lo := ⟨0, 0⟩
  y0_hi := ⟨9, 24⟩
  s1 := ⟨3, 4⟩
  secants := [(⟨9, 19⟩, ⟨1851, 1959⟩, ⟨-121257, 783999⟩, ⟨216513, 19599999⟩), (⟨1, 1⟩, ⟨2427, 2419⟩, ⟨-1829, 9679⟩, ⟨153, 9679⟩), (⟨11, 19⟩, ⟨22497, 21159⟩, ⟨-1923779, 8463999⟩, ⟨922383, 42319999⟩)]
  branch := 0
  lam := [(5, ⟨409, 999⟩), (7, ⟨1, 1⟩), (32, ⟨71, 999⟩), (34, ⟨1, 249⟩), (40, ⟨1, 199⟩), (50, ⟨11, 999⟩)]
  qw := [[⟨44, 124⟩, ⟨28, 124⟩, ⟨53, 124⟩], [⟨3, 19⟩, ⟨79, 199⟩, ⟨91, 199⟩], [⟨0, 0⟩, ⟨181, 199⟩, ⟨19, 199⟩], [⟨0, 0⟩, ⟨241, 249⟩, ⟨9, 249⟩], [⟨71, 499⟩, ⟨429, 499⟩, ⟨0, 0⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  wr := [(15, -1, ⟨1, 499⟩), (0, 15, ⟨3, 499⟩), (1, 15, ⟨7, 999⟩), (2, 15, ⟨3, 499⟩), (3, 15, ⟨3, 499⟩), (4, 15, ⟨11, 999⟩), (5, 15, ⟨3, 499⟩), (6, 15, ⟨3, 499⟩), (7, 15, ⟨3, 499⟩), (8, 15, ⟨3, 499⟩), (9, 15, ⟨11, 999⟩), (10, 15, ⟨129, 249⟩), (10, 16, ⟨601, 499⟩), (10, 19, ⟨239, 199⟩), (10, 20, ⟨627, 499⟩), (10, 21, ⟨81, 999⟩), (11, 15, ⟨27, 999⟩), (11, 20, ⟨71, 249⟩), (12, 15, ⟨83, 999⟩), (13, 15, ⟨33, 249⟩), (13, 20, ⟨287, 999⟩), (14, 15, ⟨11, 999⟩), (15, 15, ⟨61, 999⟩), (15, 16, ⟨47, 999⟩), (15, 17, ⟨503, 999⟩), (15, 18, ⟨77, 999⟩), (15, 19, ⟨3, 249⟩), (15, 20, ⟨23, 999⟩), (15, 21, ⟨63, 999⟩), (15, 22, ⟨7, 499⟩), (16, 18, ⟨231, 999⟩), (16, 19, ⟨469, 999⟩), (16, 20, ⟨147, 499⟩), (16, 21, ⟨71, 499⟩), (17, 19, ⟨117, 499⟩), (18, 20, ⟨233, 999⟩), (19, 21, ⟨16, 124⟩), (20, 21, ⟨137, 999⟩), (21, 22, ⟨207, 999⟩)]
  D_G := 118284400000
  D_cell := 326108316534000000
  D_lam := 1000
  D_qw := 1000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([4207485560, -14450697237, 3035877037, 1532482313, -4061186963, 822775913, 2023362573, -1274997921, 231353913, 3627299037, 1018536595] : List ℤ),
    ([-14450697237, 106922613200, 1294644000, -12231145400, 6990069600, 584937600, -24881091800, -14075843600, 354853200, -22710604800, -11059591400] : List ℤ),
    ([3035877037, 1294644000, 31812019200, -2372172400, 9296615400, -12645140800, -5618509000, -27246779800, 5559366800, -18156655400, 10704738200] : List ℤ),
    ([1532482313, -12231145400, -2372172400, 30629175200, -2549599000, 11484876800, 6209931000, -3311963200, -28725334800, 10704738200, -10586453800] : List ℤ),
    ([-4061186963, 6990069600, 9296615400, -2549599000, 32166872400, -2549599000, -59142200, -11355302400, 1892550400, -21983124000, -1123701800] : List ℤ),
    ([822775913, 584937600, -12645140800, 11484876800, -2549599000, 30629175200, 7215348400, 236568800, -16323247200, 8575619000, -28666192600] : List ℤ),
    ([2023362573, -24881091800, -5618509000, 6209931000, -59142200, 7215348400, 13714506000, 4624381600, -5329282400, 6380873200, -5193223600] : List ℤ),
    ([-1274997921, -14075843600, -27246779800, -3311963200, -11355302400, 236568800, 4624381600, 31220597200, 3264111000, 18445882000, 2654914600] : List ℤ),
    ([231353913, 354853200, 5559366800, -28725334800, 1892550400, -16323247200, -5329282400, 3264111000, 30629175200, -9628888600, 16257620600] : List ℤ),
    ([3627299037, -22710604800, -18156655400, 10704738200, -21983124000, 8575619000, 6380873200, 18445882000, -9628888600, 25779514800, -4187806200] : List ℤ),
    ([1018536595, -11059591400, 10704738200, -10586453800, -1123701800, -28666192600, -5193223600, 2654914600, 16257620600, -4187806200, 29564615600] : List ℤ)
  ]
  L_int := [
    ([62862, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-229881, 231995, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([48295, 53435, 162384, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([24379, -28565, -12459, 169729, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-64605, -33886, 87616, -5014, 137431, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([13089, 15491, -86862, 62017, 49060, 127138, 0, 0, 0, 0, 0] : List ℤ),
    ([32188, -75354, -19377, 17860, 9125, 37148, 67725, 0, 0, 0, 0] : List ℤ),
    ([-20283, -80771, -135181, -40117, -27358, -48442, -9788, 30906, 0, 0, 0] : List ℤ),
    ([3680, 5176, 31438, -166593, -9343, -23053, -7849, -4065, 29911, 0, 0] : List ℤ),
    ([57703, -40716, -115576, 39445, -67749, -5590, -9784, 2143, -8546, 28772, 0] : List ℤ),
    ([16203, -31617, 71508, -64772, -56306, -121112, -8001, 397, -1878, -6164, 28173] : List ℤ)
  ]
}

theorem cert_C12_dd : checkIntMatrixDD 11 cell_C12.scale cell_C12.H_int cell_C12.L_int = true := by decide
theorem cert_C12_meta : checkCellMeta cell_C12 = true := by decide
theorem cert_C12_eq : checkCellMatEq cell_C12 = true := by decide


def cell_C13 : CellCert := {
  T_lo := ⟨59, 19⟩
  T_hi := ⟨78, 24⟩
  y0_lo := ⟨9, 24⟩
  y0_hi := ⟨21, 49⟩
  s1 := ⟨2, 2⟩
  secants := [(⟨9, 19⟩, ⟨534809, 538679⟩, ⟨-12517281, 71823999⟩, ⟨234009, 17955999⟩), (⟨1, 1⟩, ⟨617, 587⟩, ⟨-499, 2351⟩, ⟨11, 587⟩), (⟨11, 19⟩, ⟨708371, 639479⟩, ⟨-65032297, 255791999⟩, ⟨1654433, 63947999⟩), (⟨3, 4⟩, ⟨12647, 10829⟩, ⟨-27147, 90249⟩, ⟨1566, 45124⟩)]
  branch := 1
  lam := [(5, ⟨371, 1249⟩), (7, ⟨2463, 4999⟩), (32, ⟨1661, 9999⟩), (48, ⟨67, 4999⟩), (50, ⟨311, 9999⟩)]
  qw := [[⟨2049, 4999⟩, ⟨657, 2499⟩, ⟨1637, 4999⟩], [⟨1807, 4999⟩, ⟨3387, 9999⟩, ⟨2999, 9999⟩], [⟨0, 0⟩, ⟨747, 999⟩, ⟨253, 999⟩], [⟨0, 0⟩, ⟨2437, 2499⟩, ⟨63, 2499⟩], [⟨3, 399⟩, ⟨5033, 9999⟩, ⟨1223, 2499⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(2, 21, ⟨41, 399⟩), (4, 22, ⟨249, 2499⟩), (7, 21, ⟨127, 999⟩), (9, 22, ⟨133, 1249⟩), (10, 11, ⟨33549, 9999⟩), (10, 16, ⟨11037, 9999⟩), (11, 21, ⟨1933, 4999⟩), (11, 22, ⟨1819, 2499⟩), (12, 21, ⟨309, 1999⟩), (12, 22, ⟨71, 4999⟩), (12, 23, ⟨299, 9999⟩), (14, 21, ⟨83, 1249⟩), (14, 22, ⟨453, 4999⟩), (15, 23, ⟨1323, 9999⟩), (16, 21, ⟨1029, 4999⟩), (17, 19, ⟨159, 9999⟩), (17, 20, ⟨2681, 4999⟩), (17, 21, ⟨2729, 9999⟩), (17, 23, ⟨453, 4999⟩), (18, 22, ⟨26, 624⟩), (19, 21, ⟨3, 4999⟩), (19, 22, ⟨563, 1999⟩), (21, 23, ⟨427, 9999⟩), (22, 23, ⟨53, 2499⟩), (23, 24, ⟨1997, 9999⟩)]
  D_G := 446836650000000
  D_cell := 2199851495247888300000000
  D_lam := 10000
  D_qw := 10000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([139464006207272, -262950457113050, -15835044053600, 14118874197475, -50463767336975, -86974566590150, -28484095941800, -13322481570650, 6209865492475, 3871569303025, 52378145262100] : List ℤ),
    ([-262950457113050, 695895187000000, -17546550222500, 43437739750000, 22347049870000, 102317381140000, -33946156320000, 57597244185000, -54536413132500, -93522910845000, -18968215792500] : List ℤ),
    ([-15835044053600, -17546550222500, 109824236860000, -5839429992500, 41650393150000, -17175651822500, 56033315910000, -100547159002500, 31948820475000, -49710577312500, 714938640000] : List ℤ),
    ([14118874197475, 43437739750000, -5839429992500, 114516021685000, 7163516522500, -1111874255000, -18141567990000, -4222606342500, -105372994822500, -47833863382500, -8936733000000] : List ℤ),
    ([-50463767336975, 22347049870000, 41650393150000, 7163516522500, 91235832220000, 37369674062500, 46716771757500, -26229311355000, -5942927445000, -25970122117500, -37467253102500] : List ℤ),
    ([-86974566590150, 102317381140000, -17175651822500, -1111874255000, 37369674062500, 127831753855000, 42337772587500, 38919472215000, -51542607577500, 86038396957500, -109640284830000] : List ℤ),
    ([-28484095941800, -33946156320000, 56033315910000, -18141567990000, 46716771757500, 42337772587500, 59108277085000, -42935784695000, 8638077467500, 23182610425000, -50219222090000] : List ℤ),
    ([-13322481570650, 57597244185000, -100547159002500, -4222606342500, -26229311355000, 38919472215000, -42935784695000, 99591677575000, -27653971265000, 54863328910000, -16675218755000] : List ℤ),
    ([6209865492475, -54536413132500, 31948820475000, -105372994822500, -5942927445000, -51542607577500, 8638077467500, -27653971265000, 125463519610000, -9869872595000, 54617568752500] : List ℤ),
    ([3871569303025, -93522910845000, -49710577312500, -47833863382500, -25970122117500, 86038396957500, 23182610425000, 54863328910000, -9869872595000, 147135097135000, -83798996337500] : List ℤ),
    ([52378145262100, -18968215792500, 714938640000, -8936733000000, -37467253102500, -109640284830000, -50219222090000, -16675218755000, 54617568752500, -83798996337500, 106651696645000] : List ℤ)
  ]
  L_int := [
    ([11803752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-22276854, 14124500, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-1341526, -3358104, 9829152, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([1196134, 4961864, 1264369, 9312954, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-4275231, -5160654, 1890809, 3811149, 5300039, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-7368383, -4377289, -4248579, 3735978, -4325753, 1876825, 0, 0, 0, 0, 0] : List ℤ),
    ([-2413139, -6209304, 3249979, 1228979, -1221299, 698113, 736509, 0, 0, 0, 0] : List ℤ),
    ([-1128665, 2297719, -9598520, -229516, -32678, 318017, -240368, 747383, 0, 0, 0] : List ℤ),
    ([526093, -3031380, 2286555, -10077579, 2782254, -818307, 10808, -142630, 803166, 0, 0] : List ℤ),
    ([327995, -6104019, -7098119, -962555, -7354469, 1791153, 124462, 169198, -81576, 987923, 0] : List ℤ),
    ([4437415, 5655665, 2610618, -4897254, 4607256, -1529140, -223847, -193857, 13282, -233800, 577080] : List ℤ)
  ]
}

theorem cert_C13_dd : checkIntMatrixDD 11 cell_C13.scale cell_C13.H_int cell_C13.L_int = true := by decide
theorem cert_C13_meta : checkCellMeta cell_C13 = true := by decide
theorem cert_C13_eq : checkCellMatEq cell_C13 = true := by decide


def cell_C14 : CellCert := {
  T_lo := ⟨59, 19⟩
  T_hi := ⟨78, 24⟩
  y0_lo := ⟨9, 24⟩
  y0_hi := ⟨21, 49⟩
  s1 := ⟨2, 2⟩
  secants := [(⟨9, 19⟩, ⟨534809, 538679⟩, ⟨-12517281, 71823999⟩, ⟨234009, 17955999⟩), (⟨1, 1⟩, ⟨617, 587⟩, ⟨-499, 2351⟩, ⟨11, 587⟩), (⟨11, 19⟩, ⟨708371, 639479⟩, ⟨-65032297, 255791999⟩, ⟨1654433, 63947999⟩), (⟨3, 4⟩, ⟨12647, 10829⟩, ⟨-27147, 90249⟩, ⟨1566, 45124⟩)]
  branch := 2
  lam := [(5, ⟨151, 499⟩), (7, ⟨2431, 4999⟩), (32, ⟨109, 1999⟩), (34, ⟨1149, 9999⟩), (40, ⟨13, 2499⟩), (48, ⟨7, 4999⟩), (50, ⟨179, 4999⟩)]
  qw := [[⟨5703, 9999⟩, ⟨157, 624⟩, ⟨357, 1999⟩], [⟨1101, 2499⟩, ⟨3091, 9999⟩, ⟨501, 1999⟩], [⟨0, 0⟩, ⟨1501, 4999⟩, ⟨3499, 4999⟩], [⟨0, 0⟩, ⟨583, 624⟩, ⟨42, 624⟩], [⟨0, 0⟩, ⟨1619, 4999⟩, ⟨3381, 4999⟩]]
  etaA := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  etaB := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  wr := [(2, 21, ⟨1179, 9999⟩), (7, 21, ⟨417, 4999⟩), (10, 11, ⟨5967, 2499⟩), (10, 16, ⟨2131, 1999⟩), (10, 23, ⟨81, 1999⟩), (11, 12, ⟨81, 9999⟩), (11, 17, ⟨167, 1999⟩), (11, 21, ⟨1347, 2499⟩), (11, 22, ⟨524, 624⟩), (12, 16, ⟨1247, 4999⟩), (12, 21, ⟨1147, 4999⟩), (12, 22, ⟨23, 124⟩), (12, 23, ⟨589, 4999⟩), (15, 16, ⟨187, 2499⟩), (15, 22, ⟨29, 124⟩), (15, 23, ⟨357, 4999⟩), (16, 21, ⟨373, 2499⟩), (16, 22, ⟨621, 4999⟩), (17, 19, ⟨103, 1999⟩), (17, 20, ⟨1427, 2499⟩), (17, 21, ⟨2297, 9999⟩), (17, 22, ⟨2479, 9999⟩), (19, 21, ⟨91, 4999⟩), (20, 22, ⟨2727, 9999⟩), (21, 22, ⟨263, 4999⟩), (21, 23, ⟨661, 9999⟩), (22, 23, ⟨1643, 9999⟩), (23, 24, ⟨17, 79⟩)]
  D_G := 34372050000000
  D_cell := 2199851495247888300000000
  D_lam := 10000
  D_qw := 10000
  D_etaA := 1
  D_etaB := 1
  scale := 1
  H_int := [
    ([8900116091678, -10442611501025, -8703127980650, -78029171975, -3383915754950, -4749706347725, -4751321834075, 4983702027175, -1260427691975, -2610544629950, 4429109000425] : List ℤ),
    ([-10442611501025, 12393929560000, 10484562182500, 1051832507500, 4284523810000, 5466242882500, 5455523782500, -6056355210000, 840396622500, 2679301297500, -5100812220000] : List ℤ),
    ([-8703127980650, 10484562182500, 15050889025000, 2233551580000, 1185883502500, -1632624597500, 3526572330000, -10180321762500, 4717563862500, -426213420000, 1447063305000] : List ℤ),
    ([-78029171975, 1051832507500, 2233551580000, 10582522525000, 4151511970000, -917685957500, -1355977372500, -1732351320000, -7282757947500, -4736468490000, 955542990000] : List ℤ),
    ([-3383915754950, 4284523810000, 1185883502500, 4151511970000, 9441370465000, 3417668702500, 1376600602500, -207950902500, -4236355162500, -5596808895000, -2490255022500] : List ℤ),
    ([-4749706347725, 5466242882500, -1632624597500, -917685957500, 3417668702500, 8984222200000, 3579849007500, 2474787600000, -3794674320000, 4995977467500, -8405005380000] : List ℤ),
    ([-4751321834075, 5455523782500, 3526572330000, -1355977372500, 1376600602500, 3579849007500, 2879746120000, -1746052362500, 910227655000, 2647734782500, -3373568930000] : List ℤ),
    ([4983702027175, -6056355210000, -10180321762500, -1732351320000, -207950902500, 2474787600000, -1746052362500, 7131568705000, -3605580267500, 1020218215000, -2252000945000] : List ℤ),
    ([-1260427691975, 840396622500, 4717563862500, -7282757947500, -4236355162500, -3794674320000, 910227655000, -3605580267500, 9396686800000, 1347432137500, 3474382585000] : List ℤ),
    ([-2610544629950, 2679301297500, -426213420000, -4736468490000, -5596808895000, 4995977467500, 2647734782500, 1020218215000, 1347432137500, 10066941775000, -5374022240000] : List ℤ),
    ([4429109000425, -5100812220000, 1447063305000, 955542990000, -2490255022500, -8405005380000, -3373568930000, -2252000945000, 3474382585000, -5374022240000, 7983995545000] : List ℤ)
  ]
  L_int := [
    ([2982115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-3501747, 352968, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-2918442, 750539, 2441960, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-26166, 2720380, 47272, 1781018, 0, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-1134737, 880991, -1141296, 998947, 2251674, 0, 0, 0, 0, 0, 0] : List ℤ),
    ([-1592731, -314756, -2475340, 7810, -419804, 194024, 0, 0, 0, 0, 0] : List ℤ),
    ([-1593273, -350499, -352274, -240045, -126491, 44574, 107539, 0, 0, 0, 0] : List ℤ),
    ([1671197, -578648, -1993780, -11358, -29287, 35732, 31850, 135233, 0, 0, 0] : List ℤ),
    ([-422662, -1812234, 1983735, -1379900, 232303, -100795, 28665, 7953, 149683, 0, 0] : List ℤ),
    ([-875401, -1093953, -884521, -977864, -2513268, 105340, 5849, -15022, -35778, 170366, 0] : List ℤ),
    ([1485224, 283505, 2280473, 64773, 658758, -150595, 10277, 13230, 85677, -50170, 138166] : List ℤ)
  ]
}

theorem cert_C14_dd : checkIntMatrixDD 11 cell_C14.scale cell_C14.H_int cell_C14.L_int = true := by decide
theorem cert_C14_meta : checkCellMeta cell_C14 = true := by decide
theorem cert_C14_eq : checkCellMatEq cell_C14 = true := by decide

/-! #### 7. Region 2 Master Theorem: Covering `[11/12, 790/213] × [0, 1]` by the 14 Cells -/

theorem f20_region2_certified {y : Fin 10 → ℝ} {perVal : ℝ}
    (hy_nn : ∀ i : Fin 10, 0 ≤ y i)
    (hy_le1 : ∀ i : Fin 10, y i ≤ 1)
    (hy0_max : ∀ i : Fin 10, y i ≤ y 0)
    (hs2_s4 : y 4 + y 7 + y 2 ≤ y 8 + y 1 + y 3)
    (hT_lo : (11 / 12 : ℝ) ≤ ∑ i : Fin 10, y i)
    (hT_hi : ∑ i : Fin 10, y i ≤ (790 / 213 : ℝ))
    (hB : ∀ m : Fin 51, evalQuad11Z (boundMatZ m) y ≤ (D_BOUND : ℝ) * perVal) :
    F20_mod y ≤ perVal := by
  let T := ∑ i : Fin 10, y i
  by_cases hT1 : T ≤ 11 / 5
  · exact cell_cert_sound cell_C01 cert_C01_dd cert_C01_meta cert_C01_eq hy_nn hy_le1 hy0_max hs2_s4
      (by norm_num [cell_C01, QInt.toReal, QInt.den]; exact hT_lo)
      (by norm_num [cell_C01, QInt.toReal, QInt.den]; exact hT1)
      (by norm_num [cell_C01, QInt.toReal, QInt.den]; exact hy_nn 0)
      (by norm_num [cell_C01, QInt.toReal, QInt.den]; exact hy_le1 0)
      (by simp [cell_C01]) hB
  · by_cases hT2 : T ≤ 59 / 20
    · by_cases hy1 : (1 / 2 : ℝ) ≤ y 0
      · exact cell_cert_sound cell_C02 cert_C02_dd cert_C02_meta cert_C02_eq hy_nn hy_le1 hy0_max hs2_s4
          (by norm_num [cell_C02, QInt.toReal, QInt.den]; linarith)
          (by norm_num [cell_C02, QInt.toReal, QInt.den]; exact hT2)
          (by norm_num [cell_C02, QInt.toReal, QInt.den]; exact hy1)
          (by norm_num [cell_C02, QInt.toReal, QInt.den]; exact hy_le1 0)
          (by simp [cell_C02]) hB
      · by_cases hT2a : T ≤ 103 / 40
        · exact cell_cert_sound cell_C03 cert_C03_dd cert_C03_meta cert_C03_eq hy_nn hy_le1 hy0_max hs2_s4
            (by norm_num [cell_C03, QInt.toReal, QInt.den]; linarith)
            (by norm_num [cell_C03, QInt.toReal, QInt.den]; exact hT2a)
            (by norm_num [cell_C03, QInt.toReal, QInt.den]; exact hy_nn 0)
            (by norm_num [cell_C03, QInt.toReal, QInt.den]; linarith)
            (by simp [cell_C03]) hB
        · by_cases hy2 : y 0 ≤ 2 / 5
          · exact cell_cert_sound cell_C04 cert_C04_dd cert_C04_meta cert_C04_eq hy_nn hy_le1 hy0_max hs2_s4
              (by norm_num [cell_C04, QInt.toReal, QInt.den]; linarith)
              (by norm_num [cell_C04, QInt.toReal, QInt.den]; exact hT2)
              (by norm_num [cell_C04, QInt.toReal, QInt.den]; exact hy_nn 0)
              (by norm_num [cell_C04, QInt.toReal, QInt.den]; exact hy2)
              (by simp [cell_C04]) hB
          · by_cases hbr : y 6 + y 9 + y 5 ≤ y 8 + y 1 + y 3
            · exact cell_cert_sound cell_C05 cert_C05_dd cert_C05_meta cert_C05_eq hy_nn hy_le1 hy0_max hs2_s4
                (by norm_num [cell_C05, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C05, QInt.toReal, QInt.den]; exact hT2)
                (by norm_num [cell_C05, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C05, QInt.toReal, QInt.den]; linarith)
                ⟨fun _ => hbr, fun h => by simp [cell_C05] at h⟩ hB
            · exact cell_cert_sound cell_C06 cert_C06_dd cert_C06_meta cert_C06_eq hy_nn hy_le1 hy0_max hs2_s4
                (by norm_num [cell_C06, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C06, QInt.toReal, QInt.den]; exact hT2)
                (by norm_num [cell_C06, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C06, QInt.toReal, QInt.den]; linarith)
                ⟨fun h => by simp [cell_C06] at h, fun _ => by linarith⟩ hB
    · by_cases hy3 : (13 / 25 : ℝ) ≤ y 0
      · exact cell_cert_sound cell_C07 cert_C07_dd cert_C07_meta cert_C07_eq hy_nn hy_le1 hy0_max hs2_s4
          (by norm_num [cell_C07, QInt.toReal, QInt.den]; linarith)
          (by norm_num [cell_C07, QInt.toReal, QInt.den]; exact hT_hi)
          (by norm_num [cell_C07, QInt.toReal, QInt.den]; exact hy3)
          (by norm_num [cell_C07, QInt.toReal, QInt.den]; exact hy_le1 0)
          (by simp [cell_C07]) hB
      · by_cases hT3 : (333 / 100 : ℝ) ≤ T
        · exact cell_cert_sound cell_C08 cert_C08_dd cert_C08_meta cert_C08_eq hy_nn hy_le1 hy0_max hs2_s4
            (by norm_num [cell_C08, QInt.toReal, QInt.den]; exact hT3)
            (by norm_num [cell_C08, QInt.toReal, QInt.den]; exact hT_hi)
            (by norm_num [cell_C08, QInt.toReal, QInt.den]; exact hy_nn 0)
            (by norm_num [cell_C08, QInt.toReal, QInt.den]; linarith)
            (by simp [cell_C08]) hB
        · by_cases hy4 : (21 / 50 : ℝ) ≤ y 0
          · by_cases hbr : y 6 + y 9 + y 5 ≤ y 8 + y 1 + y 3
            · exact cell_cert_sound cell_C09 cert_C09_dd cert_C09_meta cert_C09_eq hy_nn hy_le1 hy0_max hs2_s4
                (by norm_num [cell_C09, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C09, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C09, QInt.toReal, QInt.den]; exact hy4)
                (by norm_num [cell_C09, QInt.toReal, QInt.den]; linarith)
                ⟨fun _ => hbr, fun h => by simp [cell_C09] at h⟩ hB
            · exact cell_cert_sound cell_C10 cert_C10_dd cert_C10_meta cert_C10_eq hy_nn hy_le1 hy0_max hs2_s4
                (by norm_num [cell_C10, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C10, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C10, QInt.toReal, QInt.den]; exact hy4)
                (by norm_num [cell_C10, QInt.toReal, QInt.den]; linarith)
                ⟨fun h => by simp [cell_C10] at h, fun _ => by linarith⟩ hB
          · by_cases hT4 : (78 / 25 : ℝ) ≤ T
            · exact cell_cert_sound cell_C11 cert_C11_dd cert_C11_meta cert_C11_eq hy_nn hy_le1 hy0_max hs2_s4
                (by norm_num [cell_C11, QInt.toReal, QInt.den]; exact hT4)
                (by norm_num [cell_C11, QInt.toReal, QInt.den]; linarith)
                (by norm_num [cell_C11, QInt.toReal, QInt.den]; exact hy_nn 0)
                (by norm_num [cell_C11, QInt.toReal, QInt.den]; linarith)
                (by simp [cell_C11]) hB
            · by_cases hy5 : y 0 ≤ 9 / 25
              · exact cell_cert_sound cell_C12 cert_C12_dd cert_C12_meta cert_C12_eq hy_nn hy_le1 hy0_max hs2_s4
                  (by norm_num [cell_C12, QInt.toReal, QInt.den]; linarith)
                  (by norm_num [cell_C12, QInt.toReal, QInt.den]; linarith)
                  (by norm_num [cell_C12, QInt.toReal, QInt.den]; exact hy_nn 0)
                  (by norm_num [cell_C12, QInt.toReal, QInt.den]; exact hy5)
                  (by simp [cell_C12]) hB
              · by_cases hbr : y 6 + y 9 + y 5 ≤ y 8 + y 1 + y 3
                · exact cell_cert_sound cell_C13 cert_C13_dd cert_C13_meta cert_C13_eq hy_nn hy_le1 hy0_max hs2_s4
                    (by norm_num [cell_C13, QInt.toReal, QInt.den]; linarith)
                    (by norm_num [cell_C13, QInt.toReal, QInt.den]; linarith)
                    (by norm_num [cell_C13, QInt.toReal, QInt.den]; linarith)
                    (by norm_num [cell_C13, QInt.toReal, QInt.den]; linarith)
                    ⟨fun _ => hbr, fun h => by simp [cell_C13] at h⟩ hB
                · exact cell_cert_sound cell_C14 cert_C14_dd cert_C14_meta cert_C14_eq hy_nn hy_le1 hy0_max hs2_s4
                    (by norm_num [cell_C14, QInt.toReal, QInt.den]; linarith)
                    (by norm_num [cell_C14, QInt.toReal, QInt.den]; linarith)
                    (by norm_num [cell_C14, QInt.toReal, QInt.den]; linarith)
                    (by norm_num [cell_C14, QInt.toReal, QInt.den]; linarith)
                    ⟨fun h => by simp [cell_C14] at h, fun _ => by linarith⟩ hB

end LiebSubgroup.CertF20
