module
public import LiebMasterReductionLean.FourthEdge
@[expose] public section
noncomputable section
open Real Lieb.Balance Lieb.Fixed
namespace Lieb.Reduction.Fourth

variable {x y d e a b c : ℝ}

theorem Edge.middle (h : Edge x y c) {p q : Band} (hp : p ∈ mesh) (hq : q ∈ mesh)
    (hf : Fits p x) (hg : Fits q y) : Paid x y c (val p.d) (val q.d) (val p.a) (val q.a) := by
  obtain ⟨_,hu,hd,_,hu',hh,_⟩ := hf
  obtain ⟨_,hv,he,_,hv',hk,_⟩ := hg
  let U := val p.u*val q.u
  let H := val p.h+val q.h
  have hc := h.pos
  have hu0 : 0 < U := mul_pos hu hv
  have hu1 : U ≤ coefficient x*coefficient y := mul_le_mul hu' hv' hv.le (hu.trans_le hu').le
  have hw := mul_le_mul_of_nonneg_left hu1 hc.le
  have hle : load x+load y-c*(coefficient x*coefficient y) ≤ H-c*U :=
    sub_le_sub (add_le_add hh hk) hw
  have ht := h.den.trans_le hle
  have hz := tested (mesh_pairs _ _ hp hq) (mul_pos hc hu0).le
    (hw.trans (h.first.trans hh)) (hw.trans (h.second.trans hk)) (mul_le_of_le_one_left hu0.le h.one)
  change 0 ≤ ((val p.a+val q.a)*U^2-2*val p.d*val q.d*(c*U)) * (H-c*U) +
    0.77616*U*(c*U) at hz
  unfold Paid
  refine (div_le_div_of_nonneg_left (by positivity) hu0 hu1).trans (le_trans ?_
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) h.den hle)))
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu0)
  field_simp
  apply le_of_mul_le_mul_right _ hu0
  linarith only [hz]

theorem Edge.ordered (h : Edge x y c) (p : Node x d a) (q : Node y e b)
    (hxy : x ≤ y) : Paid x y c d e a b := by
  rcases p.kind with ⟨hs,ha⟩|⟨hl,p',hp,hf,rfl,rfl⟩|ha
  · exact h.small p q hxy hs ha
  · rcases q.kind with ⟨hs,hb⟩|⟨_,q',hq,hg,rfl,rfl⟩|hb
    · exact (h.swap.small q p (hs.trans hl) hs hb).swap
    · exact h.middle hp hq hf hg
    exact (h.swap.big q p hb).swap
  exact h.big p q ha

theorem Edge.paid (h : Edge x y c) (p : Node x d a) (q : Node y e b) :
    Paid x y c d e a b := by
  rcases le_total x y with hl|hl
  · exact h.ordered p q hl
  exact (h.swap.ordered q p hl).swap

end Lieb.Reduction.Fourth
