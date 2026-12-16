module

public import LiebMasterReductionLean.LowEnergy

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
namespace Jet
variable {v : Fin d → ℂ}

def base (f : Field d) : Weight d := fun z => (f z).val

theorem ker_axis (v z : Fin d → ℂ) :
    ker (axis v) z = ‖proj v z‖^2 - square v := by rw [ker,axis_value,axis_trace]

theorem source_mean (Y : Matrix (Fin d) (Fin n) ℂ) (v : Fin d → ℂ) :
    Mean (fun z => (source Y v z).cost) (price (axis v) (base (source Y v))) := by
  have he : base (source Y v) = roots Y := source_val _ _
  rw [he]
  have hk := kernel_mean (axis_psd v) (Cone.atom Y)
  cases n with
  | zero =>
    have hz : roots Y = 1 := by ext; simp [roots]
    rw [hz] at hk ⊢
    rw [mul_one] at hk
    have h : Mean (ker (axis v)) 0 := ((Mean.one_proj v).sub (Mean.const (square v))).change
      (fun z => (ker_axis v z).symm) (sub_self _)
    have hv : price (axis v) 1 = 0 := by rw [← hk.value,h.value]
    rw [hv]
    exact (Mean.const 0).change (fun z => by simp [source,simple,grad]) rfl
  | succ n =>
    have he' := (proj_integral v Y).sub ((roots_mean Y).mul (square v))
    have hh : Mean (ker (axis v) * roots Y) (quad (Marginal.density Y) v) :=
      he'.change (fun z => by rw [Pi.mul_apply,ker_axis,sub_mul]) (by rw [add_sub_cancel_left];rfl)
    rw [← hk.value,hh.value]
    exact grad_mean Y v

theorem From.mean {f : Field d} (hf : From v f) :
    Mean (fun z => (f z).cost) (price (axis v) (base f)) := by
  induction hf with
  | atom Y => exact source_mean _ _
  | @add f g hf hg hi hj =>
    have he : base (fun z => (f z).plus (g z)) = base f + base g := rfl
    refine (hi.add hj).change (fun _ => rfl) ?_
    unfold price
    rw [he,mul_add]
    exact ((kernel_mean (axis_psd v) hf.cone).add
      (kernel_mean (axis_psd v) hg.cone)).value.symm
  | @scale f t ht hf hi =>
    have he : base (fun z => (f z).times t) = t • base f := rfl
    refine (hi.mul _).change (fun _ => rfl) ?_
    unfold price
    rw [he,mul_smul_comm]
    exact ((kernel_mean (axis_psd v) hf.cone).mul t).value.symm

end Jet

end Low
end Lieb
