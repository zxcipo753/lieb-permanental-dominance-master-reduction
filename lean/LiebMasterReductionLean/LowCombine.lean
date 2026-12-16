module

public import LiebMasterReductionLean.LowClaim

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

def Allows (v : Fin d → ℂ) (H R : Weight d) :=
  ∃ f : Jet.Field d, Jet.From v f ∧ Jet.base f = H ∧ ∀ z, (f z).Valid (R z)

theorem allows_zero (h : Cone d H) (v) : Allows v H 0 := by
  obtain ⟨f,hf,he⟩ := Jet.realize v h
  exact ⟨f,hf,he,hf.valid⟩

theorem allows_product {A B : Weight d} (h : Allows v H A) (k : Allows v X B) :
    Allows v (H*X) (A*X+H*B) := by
  obtain ⟨f,hf,rfl,h₁⟩ := h
  obtain ⟨g,hg,rfl,h₂⟩ := k
  exact ⟨_,hf.product hg,rfl,fun z => (h₁ z).product (h₂ z)⟩

def omitOne (F : I → Weight d) (S : Finset I) (i : I) := ∏ j ∈ S.erase i, F j

theorem allows_all {R : I → Weight d} (h : ∀ i ∈ S, Allows v (F i) (R i)) :
    Allows v (∏ i ∈ S, F i) (∑ i ∈ S, R i * omitOne F S i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact allows_zero Cone.one _
  | insert i S hi ih =>
    have he := allows_product (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      show omitOne F (insert i S) i = _ from
        congrArg (fun t : Finset I => ∏ j ∈ t, F j) (Finset.erase_insert hi)]
    have ht : ∑ j ∈ S, R j * omitOne F (insert i S) j =
        F i * ∑ j ∈ S, R j * omitOne F S j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [omitOne,Finset.erase_insert_of_ne (by rintro rfl; contradiction),
        Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h)),mul_left_comm]
      rfl
    rw [ht]
    exact he

theorem sum_means {R : I → Weight d} {u : I → ℝ} (h : ∀ i ∈ S, Mean (R i) (u i)) :
    Mean (∑ i ∈ S, R i) (∑ i ∈ S, u i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact Mean.const 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Low
end Lieb
