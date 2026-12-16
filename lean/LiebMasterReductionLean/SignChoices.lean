module

public import LiebMasterReductionLean.SignGenerators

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

omit [N.Normal] in
theorem choices {ξ : N →* ℂ} (h : ∀ n, (∏ i, s n i) = 1 → ξ n = 1) :
    (∀ n, ξ n = 1) ∨ (∀ n, ξ n = signCast (∏ i, s n i)) := by
  by_cases ht : ∀ n, ξ n = 1
  · exact Or.inl ht
  push Not at ht
  obtain ⟨n,hn⟩ := ht
  have ho : (∏ i, s n i) = -1 := (Int.units_eq_one_or _).resolve_left (fun e => hn (h n e))
  have h₁ : ξ n = -1 :=
    (sq_eq_one_iff.mp (show ξ n ^ 2 = 1 by
      rw [sq,← map_mul]; apply h; simp [map_mul])).resolve_left hn
  right
  intro m
  rcases Int.units_eq_one_or (∏ i, s m i) with hm|hm
  · rw [h m hm,hm,map_one]
  have he := h (m*n) (by simp [map_mul,Finset.prod_mul_distrib,hm,ho])
  rw [map_mul,h₁,mul_neg_one,neg_eq_iff_eq_neg] at he
  rw [he,hm]
  simp [signCast]

end SignCode

open Module
namespace Inertia
open Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {N : Subgroup H} [N.Normal]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ H V} {σ : Representation ℂ N W}

open SignCode
theorem sign_restriction {b : ℕ} [NeZero b] [Nonempty I] (hm : Minimal H) (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    {t : H →* Perm (Fin b)} {s : N →* Bits b}
    (hmv : Movers t) (hc : Compatible t s)
    (hl : ∀ i j, ∃ n, s n = pair i j)
    (hk : ∀ n : N, s n = 1 → ρ n.val = 1) :
    (∀ n : N, ρ n.val = 1) ∨
      (∀ n : N, ρ n.val = signCast (∏ i, s n i) • (1 : End ℂ V)) := by
  have : Nontrivial V := irreducible_nontrivial hi
  have hc' (n m : N) : ρ (↑(n*m : N)) = ρ (↑(m*n : N)) :=
    SignCode.factors (m:=n*m) (n:=m*n) (ρ:=restricted ρ N) (s:=s) hk (by rw [map_mul,map_mul,mul_comm])
  obtain ⟨ξ,hξ,hg⟩ := commuting_scalar hm hi hp hf hc'
  have hv (g : H) (n : N) : ρ (MulAut.conjNormal g n).val = ρ n.val := by rw [hξ,hg,hξ]
  have hh (n : N) (ho : ∏ i, s n i = 1) : ξ n = 1 := by
    apply scalar_injective (V:=V)
    rw [← hξ,one_smul]
    exact even_kernel (ρ:=restricted ρ N) hmv hc hl hv hk n ho
  rcases choices hh with h|h
  · exact Or.inl fun n => by rw [hξ,h,one_smul]
  exact Or.inr fun n => by rw [hξ,h]

end Inertia
end Lieb
