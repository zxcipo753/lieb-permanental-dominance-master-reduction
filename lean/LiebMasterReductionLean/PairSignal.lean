module

public import LiebMasterReductionLean.SenderBounds

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Duo.Axes
open Real Tilt _root_.Lieb.Affine Fock PairAxes PairCov PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d)

open Trial
variable {x : Index b}

theorem cs_sum {I : Type} (t : Finset I) {u a c : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i ∈ t, 0 ≤ u i ∧ u i ^ 2 ≤ a i * c i) :
    (∑ i ∈ t, u i)^2 ≤ (∑ i ∈ t, a i)*(∑ i ∈ t, c i) := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq t (fun i => √(a i)) (fun i => √(c i))
  simp_rw [Real.sq_sqrt (ha _),Real.sq_sqrt (hc _)] at he
  refine (pow_le_pow_left₀ (Finset.sum_nonneg (fun i hi => (h i hi).1))
    (Finset.sum_le_sum fun i hi => ?_) 2).trans he
  rw [← sqrt_mul (ha _)]
  exact Real.le_sqrt_of_sq_le (h i hi).2

def received (s : Index b → ℝ) (x : Index b) (i : Fin 2) :=
  ∑ y ∈ Finset.univ.erase x, Z.load s x y i

def smallPart (A : Pack 4 b) (s : Index b → ℝ) (x : Index b) (H : ℝ) :=
  ∑ y ∈ Finset.univ.erase x, masked A s x y H

theorem all_senders (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s) (hx : 0 < s x) {H : ℝ} (hh : 0 < H)
    (hb : ∀ y, psi A x y * H ≤ w A x y * phi (s x)) :
    let z := smallPart A s x H
    let a := Z.received s x 0
    let c := Z.received s x 1
    0 ≤ z ∧ k (s x)*H + (85/6 * phi (s x) / H - 1)*z ≤ (a+c)/2 ∧
    (k (s x)*H-z)^2 ≤ a*c := by
  have hs (y) (hy : y ∈ Finset.univ.erase x) :=
    Z.sender_bounds hp hu h hx (Ne.symm (Finset.mem_erase.mp hy).1) hh (hb y)
  have he := Finset.sum_le_sum fun i hi => (hs i hi).1
  rw [Finset.sum_add_distrib,share_sum h hx,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_add_distrib] at he
  have hc := cs_sum (Finset.univ.erase x) (a:=fun y => Z.load s x y 0)
    (c:=fun y => Z.load s x y 1) (u:=fun y => share A s x y H - masked A s x y H)
    (fun _ => Z.load_nn hp hu h _ _ _) (fun _ => Z.load_nn hp hu h _ _ _)
    (fun i hi => (hs i hi).2)
  rw [Finset.sum_sub_distrib,share_sum h hx] at hc
  exact ⟨Finset.sum_nonneg fun i _ => masked_nn h x i hh.le,he,hc⟩

theorem eval_sum {I : Type} (S : Finset I) (M : I → Square d)
    (X : Axis.Columns d) (i : Fin 2) :
    eval (∑ j ∈ S, M j) X i = ∑ j ∈ S, eval (M j) X i := by
  simp only [eval,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Complex.re_sum]

theorem received_eq (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hx : 0.1 < s x) (i : Fin 2) :
    L A x * (1 + eval (Z.total s) (Z.cols x) i) =
      L A x + k (s x) + Z.received s x i := by
  rw [total,eval_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    mul_add,mul_one,mul_add,Z.own hp hu hx,Finset.mul_sum,← add_assoc]
  rfl

def signalSq (M : Square d) (x : Index b) :=
  ∏ i : Fin 2, L A x * (1 + eval M (Z.cols x) i)

theorem signal_eq (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (hx : 0.1 < s x) :
    Z.signalSq (Z.total s) x =
      (L A x + k (s x) + Z.received s x 0)*(L A x + k (s x) + Z.received s x 1) := by
  rw [signalSq,Fin.prod_univ_two,Z.received_eq hp hu hx,Z.received_eq hp hu hx]

theorem signal_mid (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (hx : 0.1 < s x) (ht : s x ≤ 14) :
    (L A x+k (s x)+k (s x)*s x)^2 ≤ Z.signalSq (Z.total s) x := by
  have h₀ : 0 < s x := by linarith
  obtain ⟨hz,he,hg⟩ := Z.all_senders hp hu h h₀ h₀ (budget_transfer hp hu h x)
  rw [Z.signal_eq hp hu hx]
  exact geom_lower hx.le ht (L_range hp hu x).1 he hz hg

theorem signal_tail (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (hx : 14 ≤ s x) :
    9.6*(L A x+k (s x))*(k (s x)*s x) ≤ Z.signalSq (Z.total s) x := by
  have h₀ : 0 < s x := by linarith
  obtain ⟨hz,he,hg⟩ := Z.all_senders hp hu h h₀ h₀ (budget_transfer hp hu h x)
  rw [Z.signal_eq hp hu (by linarith : 0.1 < s x)]
  exact geom_tail hx (L_range hp hu x).1 (L_range hp hu x).2 he hz hg

end Duo.Axes
end Lieb
