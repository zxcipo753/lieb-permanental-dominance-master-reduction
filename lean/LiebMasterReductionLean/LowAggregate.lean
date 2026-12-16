module

public import LiebMasterReductionLean.LowCombine

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}
variable {I : Type} [DecidableEq I] {S : Finset I} {F : I → Weight d}

variable {B : I → Square d}

def Coherent (F : I → Weight d) (B : I → Square d) (S : Finset I) :=
  ∀ i ∈ S, Cone d (F i) ∧ (B i = 0 ∨ Capped (B i) ∧ F i = site (B i))

def partition (F : I → Weight d) (S : Finset I) := expected (∏ i ∈ S, F i)

theorem split (F : I → Weight d) {i : I} (hi : i ∈ S) :
    F i * omitOne F S i = ∏ j ∈ S, F j := Finset.mul_prod_erase _ _ hi

theorem adjusted_zero (d : ℕ) : adjusted (0 : Square d) = 0 := by simp [adjusted]

theorem direction (hc : Coherent F B S) (hu : 0 < partition F S) (v : Fin d → ℂ) :
    ∑ i ∈ S, quad (adjusted (B i)) v * partition F (S.erase i) ^ 2 / partition F S ≤
      price (axis v) (∏ i ∈ S, F i) := by
  have he (i) (hi : i ∈ S) : ∃ R : Weight d, ∃ m : ℝ, Allows v (F i) R ∧
      Mean (R * omitOne F S i) m ∧
      quad (adjusted (B i)) v * partition F (S.erase i)^2 / partition F S ≤ m := by
    obtain ⟨hf,hb⟩ := hc i hi
    rcases hb with h|⟨h,hg⟩
    · rw [h,adjusted_zero]
      refine ⟨0,0,allows_zero hf _,?_,?_⟩
      · rw [zero_mul];exact Mean.const _
      simp [quad]
    have hx : Cone d (omitOne F S i) :=
      Cone.prod _ _ fun j hj => (hc j (Finset.mem_of_mem_erase hj)).1
    have ht : expected (site (B i)*omitOne F S i) = partition F S := by
      rw [← hg,split F hi];rfl
    obtain ⟨m,hm,hv⟩ := claim_bound h hx (ht.symm ▸ hu) v
    rw [ht] at hm hv
    exact ⟨_,m,⟨_,beam_from h.psd (sub_nonneg.mpr h.trace) v,hg.symm,
        fun z => claim_valid h v z _⟩,hm,hv⟩
  choose! R m ha hm hl using he
  obtain ⟨f,hf,hb,hr⟩ := allows_all ha
  rw [← hb]
  exact (Finset.sum_le_sum hl).trans ((sum_means hm).le hf.mean fun z => (hr z).2.1)

end Low
end Lieb
