module

public import LiebMasterReductionLean.Wick

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

structure Mean (f : (I → ℂ) → ℝ) (m : ℝ) : Prop where
  integrable : Integrable (fun z => f z * gaussian z)
  value : (∫ z, f z * gaussian z) = m

namespace Mean
variable {f g : (I → ℂ) → ℝ} {m n : ℝ}

theorem const (c : ℝ) : Mean (I:=I) (fun _ => c) c :=
  ⟨gaussian_integrable.const_mul c, by rw [integral_const_mul,gaussian_total,mul_one]⟩

theorem add (hf : Mean f m) (hg : Mean g n) : Mean (fun z => f z + g z) (m+n) := by
  constructor
  · simp_rw [add_mul]
    exact hf.integrable.add hg.integrable
  simp_rw [add_mul]
  rw [integral_add hf.integrable hg.integrable,hf.value,hg.value]

theorem sub (hf : Mean f m) (hg : Mean g n) : Mean (fun z => f z - g z) (m-n) := by
  constructor
  · simp_rw [sub_mul]
    exact hf.integrable.sub hg.integrable
  simp_rw [sub_mul]
  rw [integral_sub hf.integrable hg.integrable,hf.value,hg.value]

theorem mul (hf : Mean f m) (c : ℝ) : Mean (fun z => c * f z) (c*m) := by
  constructor
  · simp_rw [mul_assoc]
    exact hf.integrable.const_mul c
  simp_rw [mul_assoc]
  rw [integral_const_mul,hf.value]

theorem sum {J : Type} [Fintype J] {F : J → (I → ℂ) → ℝ} {v : J → ℝ}
    (hf : ∀ i, Mean (F i) (v i)) : Mean (fun z => ∑ i, F i z) (∑ i, v i) := by
  constructor
  · simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _ => (hf i).integrable)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => (hf i).integrable)]
  exact Finset.sum_congr rfl fun i _ => (hf i).value

theorem change (hf : Mean f m) (he : ∀ z, f z = g z) (hv : m = n) : Mean g n := by
  rwa [← funext he,← hv]

theorem le (hf : Mean f m) (hg : Mean g n) (he : ∀ z, f z ≤ g z) : m ≤ n := by
  rw [← hf.value,← hg.value]
  exact integral_mono hf.integrable hg.integrable fun z =>
    mul_le_mul_of_nonneg_right (he z) (gaussian_pos z).le

theorem coord (i : I) : Mean (fun z => ‖z i‖^2) 1 :=
  ⟨(coordinate_square i).1,(coordinate_square i).2⟩

end Mean
end Affine
end Lieb
