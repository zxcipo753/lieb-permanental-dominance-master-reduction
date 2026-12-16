module

public import LiebMasterReductionLean.WeakLocal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
def base (s d : ℝ) := k s*H s d
def signal (s L d r : ℝ) := (L+k s+base s d)^2+1.82*(L+k s)*r
def extra (s L d r : ℝ) := (L+k s)*(L+k s+2*(base s d+r))
def test (s L d r : ℝ) :=
  P (2*coeff s*(L+k s+base s d+r)) (coeff s^2*max (signal s L d r) (extra s L d r))

def radialOK (s L d r : ℝ) : Prop :=
  ∃ x, 2*L ≤ x ∧ x^2 ≤ signal s L d r ∧ B s ≤ Transition.radial L (k s) x

structure Data (s L c d r u v : ℝ) : Prop extends Params s d where
  hl : 1 ≤ L
  hh : L ≤ 1.415
  hc : 0.5 ≤ c
  hunit : c^2+d^2 = 1
  total : c+d = L
  branch : (1+2*coeff s*L)*d < coeff s
  upper : 0.74 ≤ s → L < 1.24
  hu : 0 ≤ u
  hv : 0 ≤ v
  hr : 0 ≤ r
  ht : u+v = base s d+r
  minor : v ≤ k s*d+r/beta s d

def Success (s L c d r u v : ℝ) : Prop :=
  radialOK s L d r ∨ B s+penalty s c d u v ≤ test s L d r

theorem signal_pos {s L c d r u v : ℝ} (h : Data s L c d r u v) :
    0 < signal s L d r := by
  have hl := zero_lt_one.trans_le h.hl
  have hk := k_pos h.pos
  have hh := h.H_pos
  have hr := h.hr
  unfold signal base
  positivity

/-- A scalar criterion for Theorem 1.4. In the loss term the two
Laplace transforms have been compared before integration. -/
theorem unsigned (h : ∀ s L c d r u v : ℝ, Data s L c d r u v → Success s L c d r u v) :
    UnsignedTwoPair := by
  apply Duo.unsigned_of_corrected
  intro b hb A hp hu s hs n Z Q he x hx ht hf hg
  obtain ⟨R⟩ := Z.receiver_exists hp hu hx ht hf
  let u := R.U (Z.others s x)
  let v := R.V (Z.others s x)
  let r := u+v-base (s x) R.d
  have hu' := Z.incoming_bounds R hp hu hs hx
  have hh := Duo.Axes.L_range hp hu x
  have hd : Data (s x) (Duo.Axes.L A x) R.c R.d r u v :=
    ⟨R.params,hh.1,hh.2,R.major,R.unit,R.total,R.fails,hg,hu'.1,hu'.2.1,hu'.2.2.1,
      by unfold r; ring,(le_min_iff.mp hu'.2.2.2.1).2⟩
  have hw : signal (s x) (Duo.Axes.L A x) R.d r ≤ Z.signalSq (Z.total s) x :=
    hu'.2.2.2.2
  have hw' : extra (s x) (Duo.Axes.L A x) R.d r ≤ Z.signalSq (Z.total s) x := by
    have hn (i : Fin 2) : 0 ≤ Z.received s x i :=
      Finset.sum_nonneg fun _ _ => Z.load_nn hp hu hs _ _ _
    have ht : base (s x) R.d + r = Z.avg s x := by rw [Z.avg_load R]; unfold r u v; ring
    rw [extra,ht,Z.signal_eq hp hu hx,Duo.Axes.avg]
    linarith only [mul_nonneg (hn 0) (hn 1)]
  rcases h _ _ _ _ _ _ _ hd with ⟨t,hh₁,hh₂,hh₃⟩|h₁
  · exact Z.radial_bound hp hu hs Q he hx hh₁ (hh₂.trans hw) hh₃
  refine Z.corrected_site R hp hu hs hx Q he (h₁.trans ?_)
  have hl := zero_lt_one.trans_le hd.hl
  have hb' : 0 < base (s x) R.d := mul_pos (k_pos hd.pos) hd.H_pos
  have hk := k_pos hd.pos
  have ha := R.ap
  have hr := hd.hr
  have ht' := signal_pos hd
  rw [Z.avg_load R]
  unfold test
  refine P_mono (by positivity) (by positivity) ?_ (mul_le_mul_of_nonneg_left (max_le hw hw') (sq_nonneg _))
  change _ ≤ 2*coeff (s x)*(Duo.Axes.L A x + k (s x)+(u+v))
  rw [hd.ht,add_assoc (Duo.Axes.L A x + k (s x))]

end WeakAxis
end Lieb
