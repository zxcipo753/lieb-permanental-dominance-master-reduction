module

public import LiebMasterReductionLean.SixMotion

/-! A faithful pair action would give a two-letter base or force
an index-three subgroup in the simple alternating group. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {u : I ≃ Fin 6 × Fin 2} {p : H →* Perm (Fin 6)}

theorem Minimal.six_kernel (h : Minimal H) (ht : ∀ x y, ∃ g : H, g.val x = y)
    (hp : ∀ g j, (u (g.val j)).1 = p g (u j).1)
    (hpr : IsPreprimitive p.range (Fin 6)) (ha : ¬ alternatingGroup (Fin 6) ≤ p.range)
    (hk : Nat.card p.ker ≤ 2) : Nat.card p.ker = 2 := by
  by_contra hn
  have hk1 : Nat.card p.ker = 1 := by have := Nat.card_pos (α:=p.ker); omega
  have hi := p.ker_eq_bot_iff.mp (Subgroup.card_eq_one.mp hk1)
  have hc : Fintype.card I = 12 := by
    rw [Fintype.card_congr u,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have ho := six_top_order (Fintype.card_fin _) hpr ha
  have hh : Nat.card H = Nat.card p.range := by
    rw [← Subgroup.card_ker_mul_card_range p,hk1,one_mul]
  let a (i : Fin 6) := u.symm (i,0)
  have fix (g : H) (i : Fin 6) (hg : g.val (a i) = a i) : p g i = i := by
    have hx := hp g (a i)
    rw [hg,show u (a i) = (i,0) from u.apply_symm_apply _] at hx
    exact hx.symm
  let : IsPretransitive H I := ⟨ht⟩
  have : Nonempty I := ⟨a 0⟩
  let S := stabilizer H (a 0)
  have hs : Nat.card S * 12 = Nat.card p.range := by
    simpa only [S,index_stabilizer_of_transitive,Nat.card_eq_fintype_card (α:=I),hc,hh] using
      (stabilizer H (a 0)).card_mul_index
  have power (g : H) (hg : g.val (a 0) = a 0) : p g ^ Nat.card S = 1 := by
    let x : S := ⟨g,mem_stabilizer_iff.mpr hg⟩
    have hx : g ^ Nat.card S = 1 := congrArg Subtype.val (show x ^ Nat.card S = 1 from pow_card_eq_one')
    rw [← map_pow,hx,map_one]
  rcases ho with h60|h120
  · have he : Nat.card S = 5 := by omega
    let b (i : Fin 2) := a (i.castLE (by decide))
    have hb : Determines H b := by
      intro x y heq
      let g := y⁻¹ * x
      have hf (i : Fin 2) : g.val (b i) = b i := by
        change y.val⁻¹ (x.val (b i)) = b i
        rw [show x.val (b i) = y.val (b i) from congrFun heq i]
        exact y.val.symm_apply_apply _
      have h0 := fix g 0 (hf 0)
      have h1 := fix g 1 (hf 1)
      suffices p g = 1 by
        have hg : y⁻¹ * x = 1 := hi (this.trans (map_one p).symm)
        exact (inv_mul_eq_one.mp hg).symm
      by_contra hne
      have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      have hw : orderOf (p g) = 5 := orderOf_eq_prime (by rw [← he]; exact power g (hf 0)) hne
      have hcy := Perm.isCycle_of_prime_order' (σ:=p g) (by rw [hw]; decide)
        (by rw [Fintype.card_fin]; omega)
      have hsub : (p g).supportFinset ⊆ ({2,3,4,5} : Finset (Fin 6)) := by
        intro i hm
        rw [Perm.mem_supportFinset_iff] at hm
        fin_cases i
        · exact (hm h0).elim
        · exact (hm h1).elim
        all_goals decide
      have hh := Finset.card_le_card hsub
      rw [← hcy.orderOf,hw] at hh
      exact (by decide : ¬5 ≤ ({2,3,4,5} : Finset (Fin 6)).card) hh
    have := h.large_base ht hb
    omega
  have he : Nat.card S = 10 := by omega
  let f := Perm.sign.comp p
  have heven : f.ker = ⊤ := by
    apply h.normal_over_stabilizer (a 0)
    intro g hg
    have hfix : g.val (a 0) = a 0 := mem_stabilizer_iff.mp hg
    exact MonoidHom.mem_ker.mpr (six_even_at_fixed hpr ha ⟨g,rfl⟩
      (by rw [← he]; exact power g hfix) (fix g 0 hfix))
  apply six_even_order (T:=p.range) _ h120
  rintro _ ⟨g,rfl⟩
  exact MonoidHom.mem_ker.mp (show g ∈ f.ker from heven.symm ▸ Subgroup.mem_top g)

end Lieb.Reduction
