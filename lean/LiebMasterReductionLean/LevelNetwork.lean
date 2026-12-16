module

public import LiebMasterReductionLean.LevelGrid

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {v : ι → ℝ}

theorem positive (h : Maximal N (ρ^4) 0.7 v) (hc : Linked N) (i : ι) : 0 < v i := by
  by_contra! he
  let H := Finset.univ.filter (fun j => v j = 0)
  have hi : i ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm he (h.nonneg i)⟩
  obtain ⟨k,hk⟩ := h.live
  have hk' : k ∈ Hᶜ := Finset.mem_compl.mpr fun a => hk.ne' (Finset.mem_filter.mp a).2
  obtain ⟨j,hj,l,hl,hn⟩ := hc H ⟨i,hi⟩ ⟨k,hk'⟩
  have hz := (Finset.mem_filter.mp hj).2
  have hp : 0 < v l := (h.nonneg _).lt_of_ne fun e =>
    hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩)
  have hp' : 0 < N j l := (h.nn _ _).lt_of_ne hn.symm
  have ht : N j l*v l ≤ (N *ᵥ v) j := Finset.single_le_sum (f:=fun r => N j r*v r)
    (fun r _ => mul_nonneg (h.nn _ _) (h.nonneg _)) (Finset.mem_univ l)
  have hu := ht.trans (h.upper (by norm_num) (by rw [hz]; norm_num))
  rw [hz,mul_zero] at hu
  exact (mul_pos hp' hp).not_ge hu

theorem network (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j) (hd : ∀ i, N i i = 0)
    (hb : ∀ i j, N i j ≤ 1) (hc : Linked N) (he : 0.7 < ‖N‖) :
    ∃ G : Net ι, G.N = N := by
  obtain ⟨v,h⟩ := solution hs hn (by norm_num : (0:ℝ) < 0.7) he (pow_pos rho_pos 4) rho_cap
  have hg (i) : ∃ n, v i = weight n := by
    obtain ⟨n,hn'⟩ := (h.valid i).1.resolve_left (positive h hc i).ne'
    exact ⟨n,hn'.trans (weight_alt n).symm⟩
  choose l hl using hg
  have hw : weight ∘ l = v := funext fun i => (hl i).symm
  refine ⟨⟨N,hs,hn,hd,hb,l,?_,?_,?_⟩,rfl⟩
  · obtain ⟨i,hi⟩ := h.top
    exact ⟨i,weight_one.mp ((hl i).symm.trans hi)⟩
  · intro i
    rw [hw,← hl i]
    exact h.lower i
  intro i hi
  rw [hw,← hl i]
  exact h.upper (by norm_num) ((h.cap i).lt_of_ne fun e => hi (weight_one.mp ((hl i).symm.trans e)))

end Levels
end Lieb
