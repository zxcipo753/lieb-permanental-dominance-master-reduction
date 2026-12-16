module

public import LiebMasterReductionLean.ProductTriple

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs

variable {b : ℕ} {A : Pack 4 b}

theorem price_adjoint (M : Square 4) : pairAbs Mᴴ = pairAbs M := by
  rw [pairAbs,pairAbs,← Equiv.sum_comp (Equiv.inv D8) (fun g : D8 => ‖term M g.val‖)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change ‖term Mᴴ g.val‖ = ‖term M g.val⁻¹‖
  rw [term,term,norm_prod,norm_prod,← Equiv.prod_comp g.val (fun k => ‖M k (g.val⁻¹ k)‖)]
  simp

theorem price_symmetric (hp : A.PosSemidef) : (prices A pairAbs).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [prices,of_apply,of_apply,block_adjoint hp i j,price_adjoint]

theorem envelope_cross (hp : A.PosSemidef) (i j : Fin b) :
    pairAbs (block A i j) ^ 2 ≤ envelope (block A i i) * envelope (block A j j) := by
  have he := psd_edge (envelope_psd hp) i j
  simp only [prices,of_apply,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  exact (pow_le_pow_left₀ (nonnegative _) (envelope_ge _) 2).trans he

theorem row_squared (M : Square 4) : pairAbs M^2 ≤ ∏ k, rowEnergy M k := by
  have he := pow_le_pow_left₀ (nonnegative _) (rows M) 2
  rw [← Finset.prod_pow] at he
  exact he.trans_eq (Finset.prod_congr rfl fun _ _ => Real.sq_sqrt (energy_nonneg _ _))

theorem unit_three {B : Pack 4 3} (hp : B.PosSemidef) (hu : ∀ r, B r r = 1) :
    ((prices B pairAbs).permanent : ℂ) ≤ B.permanent := by
  obtain ⟨d,X,rfl⟩ := Quartet.gram_lists hp
  let q i := envelope (block (Xᴴ * X) i i)
  exact Triple.product_three hu (price_symmetric hp)
    (fun i j => nonnegative (block _ i j))
    (fun i => Complex.re_le_re (pair_diag_upper (block_psd hp i)))
    (fun i j _ => reciprocal_quartet X i j) (q:=q)
    (fun i => envelope_one (block_psd hp i) (fun r => hu (i,r)))
    (fun i => envelope_le (block_psd hp i) (fun r => hu (i,r)))
    (envelope_cross hp)
    (fun i => envelope_rows (block_psd hp i) (fun r => hu (i,r)))
    (fun i j _ => row_squared _)

end Pairs

theorem pair_three {A : Pack 4 3} (hp : A.PosSemidef) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hp
  refine ⟨h₁,h₂,h₃,?_⟩
  obtain ⟨B,w,hB,hu,hw,he⟩ := normalize_all hp
  have ht := Complex.re_le_re (Pairs.unit_three hB hu)
  refine (cast_mono (packet_price_transfer he ?_ ht)).trans (real_cast (permanent_nonneg hp)).le
  intro i j
  simp only [prices,of_apply,Pairs.scale_price he hw]
  ring

theorem initial_unsigned {b : ℕ} (hl : 1 ≤ b) (hh : b ≤ 3)
    {A : Pack 4 b} (hp : A.PosSemidef) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  interval_cases b
  · exact pair_single hp
  · exact pair_two hp
  · exact pair_three hp

end Lieb
