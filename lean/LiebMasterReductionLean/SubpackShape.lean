module

public import LiebMasterReductionLean.SubpackIndex

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Subpack
open Real Barrier Nested Route
open scoped Matrix.Norms.L2Operator
variable {b d : ℕ} {A : Pack 4 b} {X : Lists d 4 b} {L : Matrix (Fin b) (Fin b) ℝ}
variable {S : Finset (Fin b)}
theorem inherited (h : Shape A L) (S : Finset (Fin b)) :
    Shape (sub A S) (price L S) :=
  ⟨fun i => h.lower (put S i),fun i => h.lo (put S i),fun i => h.hi (put S i),
    fun i => h.diag (put S i),fun i j hij =>
      h.row (put S i) (put S j) ((injective S).ne hij)⟩

theorem sub_edges (L : Matrix (Fin b) (Fin b) ℝ) (S : Finset (Fin b)) :
    edges (price L S) = price (edges L) S := by
  ext i j
  simp only [edges,price,submatrix_apply,of_apply,(injective S).eq_iff]

theorem price_Z (L : Matrix (Fin b) (Fin b) ℝ) (S : Finset (Fin b)) :
    (1+edges (price L S)).permanent = Z (edges L) S := by
  rw [sub_edges,Z,← price_sub]
  simp only [price,submatrix_add,Pi.add_apply,submatrix_one _ (injective S)]

theorem scaled (h : Shape A L) (S : Finset (Fin b)) :
    part L S = (∏ i ∈ S, L i i)*Z (edges L) S := by
  rw [← price_sub,Route.scaled_perm (inherited h S),price_Z,
    Finset.prod_subtype S (p:=fun i => i ∈ S) (fun _ => Iff.rfl),
    ← Equiv.prod_comp (idx S) (fun i => L i.val i.val)]
  rfl

theorem price_bound (ih : NestedAt S.card) (hu : ∀ r, (Xᴴ*X) r r = 1)
    (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ*X) i) (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (h : Shape (Xᴴ*X) L) (he : ∀ i j, i ≠ j → L i j ≤ √(L i i * L j j)) :
    part L S ≤ packetValue (Xᴴ*X) S := by
  have hx := ih d (slice X S)
  dsimp only at hx
  rw [gram] at hx
  have ht := inherited h S
  have hb := hx (sub_unit hu S) (price L S) (hs.submatrix _) (fun _ _ => hn _ _)
    (fun i => hd (put S i))
    (fun i j hij => hw (put S i) (put S j) ((injective S).ne hij))
    (Or.inl ⟨fun i => ⟨ht.lower i,ht.lo i,ht.hi i,ht.diag i⟩,
      fun i j hij => ⟨he (put S i) (put S j) ((injective S).ne hij),ht.row i j hij⟩⟩)
  rw [← price_sub,← value_sub]
  exact Complex.re_le_re hb

end Subpack
end Lieb
