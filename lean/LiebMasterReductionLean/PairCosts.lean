module

public import LiebMasterReductionLean.PairPanels
public import LiebMasterReductionLean.RowCost

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real

def price (r : ℝ) := log (1+r^2)/2

variable {x r s : ℝ}

theorem price_mono (hr : 0 ≤ r) (hs : r ≤ s) : price r ≤ price s :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (add_le_add le_rfl (pow_le_pow_left₀ hr hs 2))) (by norm_num)

theorem price_lipschitz (hs : r ≤ s) : price s ≤ price r + (s-r)/2 := by
  let f u := log (1+u^2) - u
  have hd (u : ℝ) : HasDerivAt f (2*u/(1+u^2)-1) u := by
    have h := hasDerivAt_id' u
    convert ((((h.pow 2).const_add 1).log (by change 1+u^2 ≠ 0; positivity)).sub h) using 1
    norm_num
  have hm : AntitoneOn f (Set.Icc r s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
    intro u _
    rw [(hd u).deriv,sub_nonpos,div_le_one (by positivity)]
    linarith only [sq_nonneg (u-1)]
  have hh := hm (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
  unfold price
  unfold f at hh
  linarith

theorem low_price (hs : 0.8 ≤ s) (ht : s ≤ 1) :
    price (s^2) ≤ 0.175 + 0.925*(s-0.8) := by
  rw [price,div_le_iff₀ (by norm_num),Real.log_le_iff_le_exp (by positivity)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ (0.175+0.925*(s-0.8))*2) 4)
  norm_num [Finset.sum_range_succ,Nat.factorial]
  have ha := sub_nonneg.mpr hs
  have hb : s-0.8 ≤ 0.2 := by linarith
  linarith only [ha,mul_le_mul_of_nonneg_left hb ha,
    mul_le_mul_of_nonneg_left hb (sq_nonneg (s-0.8)),
    mul_le_mul_of_nonneg_left hb (pow_nonneg ha 3)]

theorem log_chord {a b y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u)
    (hv : 0 < v) (hy : 0 < y) (hw : a+b=1) (he : a*u+b*v=y) :
    a*log u+b*log v ≤ log y := by
  have h₁ := mul_le_mul_of_nonneg_left (Reveal.log_tangent hu hy) ha
  have h₂ := mul_le_mul_of_nonneg_left (Reveal.log_tangent hv hy) hb
  have hx : a*(u/y)+b*(v/y) = 1 := by rw [← mul_div_assoc, ← mul_div_assoc,← add_div,he,div_self hy.ne']
  linarith only [h₁,h₂,hx,hw,congrArg (· * log y) hw]

theorem low_gain (hl : 0.59 ≤ x) (hu : x ≤ 1) (hs : 0.8 ≤ s) (ht : s ≤ 1) :
    0.175 + 0.925*(s-0.8) ≤ gain x s := by
  have hx : 0 < x := by linarith
  have hp : 0 < s := by linarith
  let a := 5*(1-s)
  let b := 5*s-4
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hw : a+b = 1 := by unfold a b; ring
  have he := log_chord ha hb (by positivity : 0 < (x+1.2*(1+0.8))/4)
    (by positivity : 0 < (x+1.2*(1+1))/4)
    (by positivity : 0 < (x+1.2*(1+s))/4) hw (by unfold a b; ring)
  have hh := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1-beta x from sub_nonneg.mpr ((beta_range hx hu).2.trans (by norm_num)))
  have hi := mul_le_mul_of_nonneg_left (first hl hu) ha
  have hj := mul_le_mul_of_nonneg_left (second hl hu) hb
  unfold gain at hi hj ⊢
  dsimp only [a,b] at hi hj hh
  linarith only [hi,hj,hh]

end Discount
end Lieb
