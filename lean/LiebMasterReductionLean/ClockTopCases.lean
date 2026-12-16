module

public import LiebMasterReductionLean.ClockConstant

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def atlas (a : ℤ) : List (ℤ × ℤ × ℤ) → Bool
  | [] => decide (4000000000000 ≤ a)
  | (b,q,r)::s => baseCheck a b q r && atlas b s

theorem atlas_covers {x u : ℝ} (hx : validShape x) (hu : 0 ≤ u) (hh : u < 4)
    {s : List (ℤ × ℤ × ℤ)} {a : ℤ} (he : atlas a s = true) (ha : val a ≤ u) :
    Toll.A u ≤ plan.J x 0 0 (max (√u) u) := by
  induction s generalizing a with
  | nil =>
    rw [atlas,decide_eq_true_eq] at he
    have hc := val_le.mpr he
    rw [show val 4000000000000 = 4 by norm_num [val,unit]] at hc
    exact (not_lt.mpr (hc.trans ha) hh).elim
  | cons w s ih =>
    obtain ⟨b,q,r⟩ := w
    rw [atlas,Bool.and_eq_true] at he
    rcases le_total u (val b) with hb|hb
    · exact base_correct he.1 hx hu ha hb
    exact ih he.2 hb

def chart : List (ℤ × ℤ × ℤ) :=
  [(784972402845,831000000000,1015115170194),
   (863595290123,885986683221,1017565333801),
   (924686233880,929298278338,1019497285668),
   (970033725329,961606070009,1020940791338),
   (1002661489964,984902901472,1021982144869),
   (1027506485462,1002661489964,1022775817658),
   (1062295965733,1027506485462,1023887233004),
   (1111133309163,1062295965733,1025445534545),
   (1180039025845,1111133309163,1027635452274),
   (1278185306081,1180039025845,1030725437439),
   (1420758960984,1278185306081,1035127213351),
   (1635084200047,1420758960984,1041498749027),
   (1972413596079,1635084200047,1050853208768),
   (2561955775658,1972413596079,1065271476275),
   (3796987625605,2561955775658,1089243801685),
   (4000000000000,3796987625605,1092575679019)]

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 9000 in
theorem atlas_verified : atlas 690561000000 chart = true := by decide +kernel

end Clock
end Lieb
