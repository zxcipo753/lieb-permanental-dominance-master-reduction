module
public import LiebMasterReductionLean.FourthNode
@[expose] public section
noncomputable section
open Real Lieb.Balance Lieb.Fixed
namespace Lieb.Reduction.Fourth

variable {x y d e a b c : ℝ}

structure Edge (x y c : ℝ) : Prop where
  xl : 0 < x
  yl : 0 < y
  pos : 0 < c
  one : c ≤ 1
  first : c*(coefficient x*coefficient y) ≤ load x
  second : c*(coefficient x*coefficient y) ≤ load y

def Paid (x y c d e a b : ℝ) : Prop :=
  2*c*d*e/(coefficient x*coefficient y) ≤ a+b+
    0.77616*c/(load x+load y-c*(coefficient x*coefficient y))

theorem Edge.swap (h : Edge x y c) : Edge y x c :=
  ⟨h.yl,h.xl,h.pos,h.one,by rw [mul_comm (coefficient y)]; exact h.second,
    by rw [mul_comm (coefficient y)]; exact h.first⟩

theorem Paid.swap (h : Paid y x c e d b a) : Paid x y c d e a b := by
  unfold Paid at *
  rw [mul_right_comm (2*c),mul_comm (coefficient x),add_comm a,add_comm (load x)]
  exact h

theorem Edge.den (h : Edge x y c) : 0 < load x+load y-c*(coefficient x*coefficient y) := by
  have hh := mul_pos h.pos (mul_pos (coefficient_pos h.xl) (coefficient_pos h.yl))
  linarith only [hh,h.first,h.second]

theorem Edge.cap (h : Edge x y c) : c ≤ radius x := by
  have hu := coefficient_pos h.xl
  have hv := coefficient_pos h.yl
  rcases le_total x y with hl|hl
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (coefficient_mono h.xl.le hl) hu.le) h.pos.le).trans (by simpa [load,sq] using h.first)
  refine le_trans ?_ (rad_mono h.yl.le hl)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (coefficient_mono h.yl.le hl) hv.le) h.pos.le).trans (by simpa [load,sq] using h.second)

theorem Edge.direct (h : Edge x y c)
    (hh : 2*c*d*e ≤ (a+b)*(coefficient x*coefficient y)) : Paid x y c d e a b :=
  ((div_le_iff₀ (mul_pos (coefficient_pos h.xl) (coefficient_pos h.yl))).mpr hh).trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) h.pos.le) h.den.le))

theorem Edge.big (h : Edge x y c) (p : Node x d a) (q : Node y e b)
    (ha : 4*d^2 ≤ a*coefficient x^2) : Paid x y c d e a b := by
  have hu := coefficient_pos h.xl
  have hv := coefficient_pos h.yl
  have hb := q.bulk c h.pos.le h.one h.swap.cap
  apply h.direct
  have h0 := mul_le_mul ha hb (sq_nonneg _) (mul_nonneg p.paid (sq_nonneg _))
  have hh := mul_nonneg (sq_nonneg (a-b)) (sq_nonneg (coefficient x*coefficient y))
  apply le_of_sq_le_sq _ (mul_nonneg (add_nonneg p.paid q.paid) (mul_pos hu hv).le)
  linarith only [h0,hh]

theorem Edge.small (h : Edge x y c) (p : Node x d a) (q : Node y e b)
    (hxy : x ≤ y) (hs : x ≤ 0.16) (ha : 0.5*radius x ≤ a*coefficient x^2) : Paid x y c d e a b := by
  have hu := coefficient_pos h.xl
  have hv := coefficient_pos h.yl
  have hc := h.pos
  have hp := p.pos
  have hq := q.pos
  have hd : 2*c*d*e ≤ 2*c := (mul_le_of_le_one_right (by positivity) q.one).trans
    (mul_le_of_le_one_right (by positivity) p.one)
  rcases le_total (2*coefficient x) (coefficient y) with ht|ht
  · apply h.direct
    refine hd.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right q.paid)
      (mul_pos hu hv).le))
    apply le_of_mul_le_mul_right _ (mul_pos hu hv)
    have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg (coefficient x))
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
      (mul_nonneg p.paid (sq_nonneg (coefficient x)))
    have h3 := h.first
    unfold load at h3
    linarith only [h1,h2,h3]
  have hus : coefficient x ≤ 0.16 :=
    (coefficient_mono h.xl.le hs).trans (by norm_num [coefficient,radius])
  have hys : y ≤ 0.4 := by
    by_contra! hn
    have he := coefficient_mono (by norm_num : (0:ℝ) ≤ 0.4) hn.le
    rw [show coefficient 0.4 = 14/39 by norm_num [coefficient,radius]] at he
    linarith only [he,ht,hus]
  have hl : load x + load y ≤ 0.36*(coefficient x*coefficient y) := by
    have hx : radius x * coefficient x ≤ 0.06 * coefficient y := by
      exact mul_le_mul ((rad_mono h.xl.le hs).trans (by norm_num [radius]))
        (coefficient_mono h.xl.le hxy) hu.le (by norm_num)
    have hy : radius y * coefficient y ≤ 0.3 * coefficient x := by
      have hz : radius y ≤ 0.15 := (rad_mono h.yl.le hys).trans (by norm_num [radius])
      linarith only [mul_le_mul hz ht hv.le (by norm_num)]
    unfold load
    linarith only [mul_le_mul_of_nonneg_left hx hu.le,mul_le_mul_of_nonneg_left hy hv.le]
  unfold Paid
  refine le_trans (div_le_div_of_nonneg_right hd (mul_pos hu hv).le)
    (le_trans ?_ (le_add_of_nonneg_left (add_nonneg p.paid q.paid)))
  rw [div_le_div_iff₀ (mul_pos hu hv) h.den]
  linarith only [mul_le_mul_of_nonneg_left hl hc.le,
    mul_nonneg (sq_nonneg c) (mul_pos hu hv).le,mul_pos hc (mul_pos hu hv)]

end Lieb.Reduction.Fourth
