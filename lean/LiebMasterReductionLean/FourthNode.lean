module
public import LiebMasterReductionLean.FourthCover
@[expose] public section
noncomputable section
open Real Lieb.Balance Lieb.Panels Lieb.Fixed
namespace Lieb.Reduction.Fourth

def Bulk (x d a : ℝ) := ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c ≤ radius x →
  (c*d)^2 ≤ 4*a*coefficient x^2

structure Node (x d a : ℝ) : Prop where
  nn : 0 ≤ x
  pos : 0 < d
  one : d ≤ 1
  paid : 0 ≤ a
  price : a * load x ≤ surplus x d
  bulk : Bulk x d a
  kind : (x ≤ 0.16 ∧ 0.5*radius x ≤ a*coefficient x^2) ∨
    (0.16 ≤ x ∧ ∃ b ∈ mesh, Fits b x ∧ d = val b.d ∧ a = val b.a) ∨
    4*d^2 ≤ a*coefficient x^2

theorem mesh_bulk {b : Band} (hb : b ∈ mesh) {x : ℝ} (hf : Fits b x) (hx : 0 ≤ x) :
    Bulk x (val b.d) (val b.a) := by
  have h : mesh.all (fun z => decide ((min 1 (Q z.h / Q z.u^2)*Q z.d)^2 ≤
      4*Q z.a*Q z.u^2)) = true := by decide +kernel
  have ht := Rat.cast_le (K:=ℝ) |>.mpr (of_decide_eq_true (List.all_eq_true.mp h b hb))
  push_cast at ht
  simp only [castQ] at ht
  obtain ⟨ha,hu,hd,_,hu',hh,_⟩ := hf
  intro c hc hc1 hr
  have hm : c ≤ min 1 (val b.h / val b.u^2) := le_min hc1
    ((le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul hr (pow_le_pow_left₀ hu.le hu' _) (sq_nonneg _) (radius_nonneg hx)).trans hh))
  exact (pow_le_pow_left₀ (mul_nonneg hc hd.le)
    (mul_le_mul_of_nonneg_right hm hd.le) 2).trans
    (ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hu' _) (by positivity)))

theorem small_node {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 0.16) : ∃ d a, Node x d a := by
  let r := radius x
  have hr : 0 ≤ r := radius_nonneg hx
  have hu : r ≤ 0.16 := (radius_le hx).trans hs
  have hg : 0.5 * r^2 ≤ surplus x 1 := by
    have hl := gain_low hx
    change 3/16 * (2*r^2/(2+r^2)) ≤ _ at hl
    simp only [surplus,Real.log_one,mul_zero,add_zero,one_pow,add_sub_cancel_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2.88))
    field_simp
    nlinarith only [sq_nonneg r,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr hu 2) (sq_nonneg r)]
  let a := 0.5*r / coefficient x^2
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a*coefficient x^2 = 0.5*r := by
    rcases hx.eq_or_lt with h|h
    · simp [a,r,← h,radius]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (coefficient_pos h).ne')
  refine ⟨1,a,hx,one_pos,le_rfl,ha,?_,?_,Or.inl ⟨hs,he.ge⟩⟩
  · refine le_trans (le_of_eq ?_) hg
    change a*(r*coefficient x^2) = _
    rw [mul_left_comm,he]
    ring
  intro c hc _ hh
  change c ≤ r at hh
  rw [mul_assoc,he,mul_one]
  nlinarith only [pow_le_pow_left₀ hc hh 2,mul_le_mul_of_nonneg_left hu hr,hr]

theorem big_node {x : ℝ} (hx : 32 ≤ x) : ∃ d a, Node x d a := by
  have hp : 0 < x := by linarith
  have hr := radius_nonneg hp.le
  have hc : 0 ≤ correction (1/(1+x)) := by
    let w := 1/(1+x)
    have hw : 0 ≤ w := by unfold w; positivity
    have hh : w ≤ 1 := by unfold w; rw [div_le_iff₀ (by positivity)]; linarith
    unfold correction
    linarith only [pow_le_pow_of_le_one hw hh (by decide : 2 ≤ 5),sq_nonneg w,pow_nonneg hw 3]
  have hlog : 3.46 ≤ log x := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2^5) (show (2:ℝ)^5 ≤ x by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith only [h,Real.log_two_gt_d9]
  have hg : log x - 1.578 ≤ gain x := by
    have h := gain_high hp.le (log_le_log hp (show x ≤ 1+x by linarith))
    have hm : (x-log x)/(1+radius x) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [radius_nonneg hp.le,hlog,
        show x ≤ 1+radius x by unfold radius; field_simp; linarith]
    linarith only [h,hc,hm]
  have hu : 0.9 ≤ coefficient x := by
    rw [coefficient_formula hp.le]
    have hh : 1/(1+x+x^2) ≤ 0.1 := (div_le_iff₀ (by positivity)).mpr
      (by linarith [sq_nonneg x])
    linarith
  have hd : 2/x ≤ 0.1 := (div_le_iff₀ hp).mpr (by linarith)
  have ha : 4*(2/x)^2 ≤ 0.7/x*coefficient x^2 := by
    field_simp
    nlinarith only [mul_le_mul hx (pow_le_pow_left₀ (by norm_num) hu 2) (by norm_num) hp.le]
  refine ⟨2/x,0.7/x,hp.le,by positivity,by linarith,by positivity,?_,?_,Or.inr (Or.inr ha)⟩
  · have hh : load x ≤ x := (mul_le_of_le_one_right hr
      (pow_le_one₀ (coefficient_nonneg hp.le) (coefficient_le hp.le))).trans (radius_le hp.le)
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 0.7/x)).trans ?_
    rw [div_mul_cancel₀ _ hp.ne',surplus,log_div (by norm_num) hp.ne']
    linarith only [hlog,hg,Real.log_two_gt_d9,pow_le_pow_left₀ (by positivity) hd 2]
  intro c hc h1 _
  rw [mul_pow]
  nlinarith only [ha,sq_nonneg (2/x),mul_le_of_le_one_left (sq_nonneg (2/x))
    (pow_le_one₀ hc h1 (n:=2))]

theorem node {x : ℝ} (hx : 0 ≤ x) : ∃ d a, Node x d a := by
  rcases le_total x 0.16 with h|h
  · exact small_node hx h
  rcases lt_or_ge x 32 with h'|h'
  · obtain ⟨b,hb,hf⟩ := covered h h'
    have ⟨ha,_,hd,hd',_,_,he⟩ := hf
    exact ⟨_,_,hx,hd,hd',ha,he,mesh_bulk hb hf hx,Or.inr (Or.inl ⟨h,b,hb,hf,rfl,rfl⟩)⟩
  exact big_node h'

end Lieb.Reduction.Fourth
