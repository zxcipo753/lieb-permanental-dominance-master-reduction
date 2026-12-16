module

public import LiebMasterReductionLean.CosetRowCert
public import LiebMasterReductionLean.RefRowCert
public import LiebMasterReductionLean.CosetWords

/-!
# Scalar inequalities for coset rows

The analytic estimates include the endpoint zero. The interval certificates
start at the same rational boundary where those estimates end.
-/

@[expose] public section
namespace Lieb.CosetCert

theorem r11_cubic {s p m b x : ℝ} (hc : CubicDiagCond s p m b)
    (hx : 0 ≤ x) (hb : b ≤ Balance.radius x) : R11CubicGoal p m b x := by
  rcases le_total s (1 / 256) with h | h
  · exact r11_cubic_origin h hc hx hb
  refine r11_cubic_box_cover ?_ ?_ ?_ ?_ hc hx hb
  all_goals norm_num [Fixed.val, Fixed.unit]; linarith [hc.hs1, hc.hp1, hc.hp6]

theorem r11_quartic {s p d V m b x : ℝ} (hc : QuarticDiagCond s p d V m b)
    (hx : 0 ≤ x) (hb : b ≤ Balance.radius x) : R11QuarticGoal p m b x := by
  rcases le_total s (1 / 256) with h | h
  · exact r11_quartic_origin h hc hx hb
  refine r11_quartic_box_cover ?_ ?_ ?_ ?_ hc hx hb
  all_goals norm_num [Fixed.val, Fixed.unit]; linarith [hc.hs1, hc.hp1, hc.hp24]

theorem r13 {s p d V b x : ℝ} (hc : RefDiagCond s p d V b)
    (hx : 0 ≤ x) (hb : b ≤ Balance.radius x) : R13Goal s p d b x := by
  rcases le_total s (1 / 256) with h | h
  · exact r13_origin refTinySegs_cert h hc hx hb
  refine r13_box_cover ?_ ?_ ?_ ?_ hc hx hb
  all_goals norm_num [Fixed.val, Fixed.unit]; linarith [hc.hs1, hc.hp1, hc.hp24]

end Lieb.CosetCert
