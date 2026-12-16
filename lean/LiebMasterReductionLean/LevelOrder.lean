module

public import LiebMasterReductionLean.LevelLaw

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
namespace Net
variable {ι : Type} [Fintype ι] [LinearOrder ι] (G : Net ι) {i j k : ι}
def stamp (i : ι) := toLex (G.level i,i)
def cut (n : ℕ) := Finset.univ.filter fun i => G.level i ≤ n
def T := G.cut 0
def after (i : ι) := Finset.univ.filter fun j => G.stamp i < G.stamp j

omit [LinearOrder ι] in
theorem mem_cut {n : ℕ} : i ∈ G.cut n ↔ G.level i ≤ n := by simp [cut]
omit [LinearOrder ι] in
theorem mem_T : i ∈ G.T ↔ G.level i = 0 := by simp [T,mem_cut]
omit [LinearOrder ι] in
theorem nonempty (n : ℕ) : (G.cut n).Nonempty := by
  obtain ⟨i,hi⟩ := G.top
  exact ⟨i,G.mem_cut.mpr (by rw [hi]; omega)⟩
omit [LinearOrder ι] in
theorem T_sub (n : ℕ) : G.T ⊆ G.cut n := fun i hi =>
  G.mem_cut.mpr (by rw [G.mem_T.mp hi]; omega)

omit [LinearOrder ι] in
theorem stamp_inj : Function.Injective G.stamp := by
  intro i j he
  exact congrArg (fun p : ℕ ×ₗ ι => (ofLex p).2) he

theorem mem_after : j ∈ G.after i ↔ G.stamp i < G.stamp j := by simp [after]
theorem later : G.stamp i < G.stamp j ↔
    G.level i < G.level j ∨ (G.level i = G.level j ∧ i < j) :=
  Prod.Lex.lt_iff
theorem levels (hl : G.stamp i < G.stamp j) : G.level i ≤ G.level j :=
  (G.later.mp hl).elim (fun h => h.le) (fun h => h.1.le)
theorem after_not_top (hi : i ∉ G.T) (hj : j ∈ G.after i) : j ∉ G.T := by
  rw [mem_T] at hi ⊢
  have he := G.levels (G.mem_after.mp hj)
  omega

theorem p_after (hj : j ∉ G.after i) : G.share i (G.after i) ≤ 1 - G.p i j := by
  have hl : G.p i j ≤ G.share i (G.after i)ᶜ :=
    Finset.single_le_sum (f:=G.p i) (fun k _ => G.p_nonneg i k) (Finset.mem_compl.mpr hj)
  rw [share_compl] at hl
  linarith

end Net

end Levels
end Lieb
