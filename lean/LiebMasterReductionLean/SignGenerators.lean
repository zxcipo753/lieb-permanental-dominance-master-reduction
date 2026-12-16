module

public import LiebMasterReductionLean.EvenWords

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SignCode
variable {b : ℕ}

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {t : G →* Perm (Fin b)} {s : N →* Bits b} {ρ : Representation ℂ N V}

def Movers (t : G →* Perm (Fin b)) : Prop :=
  ∀ i j, i ≠ j → ∃ (k : Fin b) (g : G), t g i = j ∧ t g k = k

def Compatible (t : G →* Perm (Fin b)) (s : N →* Bits b) : Prop :=
  ∀ (g : G) (n : N) (i : Fin b), s (MulAut.conjNormal g n) (t g i) = s n i

omit [N.Normal] in
theorem factors (hk : ∀ n : N, s n = 1 → ρ n = 1)
    {m n : N} (h : s m = s n) : ρ m = ρ n := by
  have he := hk (m*n⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])
  conv_lhs => rw [← inv_mul_cancel_right m n,map_mul,he,one_mul]

theorem pair_kernel (hm : Movers t) (hc : Compatible t s)
    (hp : ∀ i j, ∃ n, s n = pair i j)
    (hv : ∀ (g : G) n, ρ (MulAut.conjNormal g n) = ρ n) (i j : Fin b) :
    pair i j ∈ (ρ.ker.map s) := by
  by_cases hij : i = j
  · rw [hij,pair_self]; exact Subgroup.one_mem _
  obtain ⟨k,g,hi,hk⟩ := hm i j hij
  obtain ⟨n,hn⟩ := hp i k
  have h₁ : s (MulAut.conjNormal g n) = pair j k := by
    funext p
    obtain ⟨l,rfl⟩ := (t g).surjective p
    rw [hc g n l,hn,← permute (t g) i k l,hi,hk]
  refine Subgroup.mem_map.mpr ⟨n⁻¹*MulAut.conjNormal g n,?_,?_⟩
  · rw [MonoidHom.mem_ker,map_mul,hv,← map_mul,inv_mul_cancel,map_one]
  rw [map_mul,map_inv,hn,h₁,show (pair i k)⁻¹ = pair i k by
    exact inv_eq_of_mul_eq_one_right (pair_self i ▸ chain i i k),chain]

theorem even_kernel [NeZero b] (hm : Movers t) (hc : Compatible t s)
    (hp : ∀ i j, ∃ n, s n = pair i j)
    (hv : ∀ (g : G) n, ρ (MulAut.conjNormal g n) = ρ n)
    (hk : ∀ n : N, s n = 1 → ρ n = 1) (n : N) (h : ∏ i, s n i = 1) :
    ρ n = 1 := by
  have h₁ := generate (ρ.ker.map s) 0 (fun i => pair_kernel hm hc hp hv i _) h
  obtain ⟨m,hm',he⟩ := Subgroup.mem_map.mp h₁
  exact (factors hk he.symm).trans hm'

end SignCode
end Lieb
