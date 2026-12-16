module

public import LiebMasterReductionLean.PairSparse

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Route
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}

def face {b : ℕ} (M : Matrix (Fin (b+1)) (Fin (b+1)) ℝ) (z : Fin (b+1)) :=
  M.submatrix z.succAbove z.succAbove

theorem face_apply {b : ℕ} (M : Matrix (Fin (b+1)) (Fin (b+1)) ℝ) (z : Fin (b+1))
    (i j : Fin b) : face M z i j = M (z.succAbove i) (z.succAbove j) := rfl

set_option maxHeartbeats 900000 in
theorem rearrange (hs : M.IsSymm) (z : Fin 4) :
    let a := face M z 0 1
    let b := face M z 0 2
    let c := face M z 1 2
    let A := M z (z.succAbove 2)
    let B := M z (z.succAbove 1)
    let C := M z (z.succAbove 0)
    excess M = 6*(a*b*c+a*B*C+b*A*C+c*A*B) - (a^2+b^2+c^2+A^2+B^2+C^2) := by
  fin_cases z <;> norm_num [excess,face_apply,Fin.succAbove,hs.apply 0 1,hs.apply 0 2,
    hs.apply 0 3,hs.apply 1 2,hs.apply 1 3,hs.apply 2 3] <;> ring

theorem heavy_triangle (hs : M.IsSymm) (hd : ∀ i, M i i = 0) (hn : ∀ i j, 0 ≤ M i j)
    (he : 0 < excess M) {z : Fin 4} (hz : signal M z ≤ 0.8) :
    0.766*(face M z 0 1^2+face M z 0 2^2+face M z 1 2^2) <
      6*face M z 0 1*face M z 0 2*face M z 1 2 := by
  rw [signal,Fin.sum_univ_succAbove _ z,hd,sqrt_zero,zero_add,Fin.sum_univ_three] at hz
  have hm := Pairs.exterior_triangles (a:=face M z 0 1) (b:=face M z 0 2) (c:=face M z 1 2)
    (hn z (z.succAbove 2)) (hn z (z.succAbove 1)) (hn z (z.succAbove 0)) (by linarith only [hz])
  have ht := rearrange hs z
  dsimp only at ht
  linarith only [he,ht,hm]

theorem face_dense (hs : M.IsSymm) (hd : ∀ i, M i i = 0) (hn : ∀ i j, 0 ≤ M i j)
    (he : 0 < excess M) {z : Fin 4} (hz : signal M z ≤ 0.8) (i : Fin 3) :
    1.2 ≤ signal (face M z) i := by
  have ht := heavy_triangle hs hd hn he hz
  have hh (i j) : 0 ≤ face M z i j := hn _ _
  have hd' (i) : face M z i i = 0 := hd _
  have hs' (i j) : face M z j i = face M z i j := hs.apply _ _
  fin_cases i <;> simp [signal,Fin.sum_univ_three,hd',hs' 0 1,hs' 0 2,hs' 1 2]
  · exact Pairs.face_signal (hh _ _) (hh _ _) ht
  · exact Pairs.face_signal (c:=face M z 0 2) (hh 0 1) (hh 1 2) (by linarith only [ht])
  · exact Pairs.face_signal (c:=face M z 0 1) (hh 0 2) (hh 1 2) (by linarith only [ht])

theorem face_margin {x : ℝ} (hl : 0.59 ≤ x) (hu : x ≤ 1)
    (hd : ∀ i, T i i = 0) (hn : ∀ i j, 0 ≤ T i j) (he : ∀ i j, T i j ≤ 1)
    (i : Fin 3) (hs : 1.2 ≤ signal T i) :
    price (radius T i) + 0.18 ≤ gain x (signal T i) := by
  fin_cases i <;> simp [radius,signal,Fin.sum_univ_three,hd] at hs ⊢ <;>
    exact face_cost hl hu (hn _ _) (hn _ _) (he _ _) (he _ _) hs

end Discount
end Lieb
