module

public import LiebMasterReductionLean.FourFinish

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs
open Real

theorem pair_product_small {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : √A + √B ≤ 0.8) :
    A * B ≤ 0.0256 := by
  have hp := pow_le_pow_left₀ (by positivity) hs 2
  have he : √A * √B ≤ 0.16 := by linarith only [hp,sq_nonneg (√A-√B)]
  have ht := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_sqrt ha,sq_sqrt hb] at ht
  linarith only [ht]

theorem exterior_triangles {a b c A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hs : √A+√B+√C ≤ 0.8) :
    6*(a*B*C+b*A*C+c*A*B) ≤ 0.234*(a^2+b^2+c^2)+(A^2+B^2+C^2) := by
  have h₁ := pair_product_small ha hb (by linarith only [hs,sqrt_nonneg C])
  have h₂ := pair_product_small ha hc (by linarith only [hs,sqrt_nonneg B])
  have h₃ := pair_product_small hb hc (by linarith only [hs,sqrt_nonneg A])
  have hh : (A*B)^2+(A*C)^2+(B*C)^2 ≤ 0.0256*(A^2+B^2+C^2) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg ha hc),
      mul_le_mul_of_nonneg_right h₃ (mul_nonneg hb hc),
      sq_nonneg (A-B),sq_nonneg (A-C),sq_nonneg (B-C)]
  linarith only [hh, sq_nonneg (0.234*a-3*B*C),sq_nonneg (0.234*b-3*A*C),
    sq_nonneg (0.234*c-3*A*B),sq_nonneg A,sq_nonneg B,sq_nonneg C]

theorem face_signal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0.766*(a^2+b^2+c^2) < 6*a*b*c) : 1.2 ≤ √a+√b := by
  by_contra! he
  have hp := pow_le_pow_left₀ (by positivity) he.le 2
  have hu : √a*√b ≤ 0.36 := by linarith only [hp,sq_nonneg (√a-√b)]
  have hh := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,sq_sqrt ha,sq_sqrt hb] at hh
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg ha hb),sq_nonneg (a-b),
    sq_nonneg (3*a*b-0.766*c),ht,mul_nonneg ha hb]

theorem opposite_face {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : √A+√B+√C ≤ 0.8)
    (ht : a^2+b^2+c^2+A^2+B^2+C^2 < 6*(a*b*c+a*B*C+b*A*C+c*A*B)) :
    1.2 ≤ √a + √b := by
  apply face_signal (c:=c) ha hb
  linarith only [ht,exterior_triangles (a:=a) (b:=b) (c:=c) hA hB hC hs]

end Pairs
end Lieb
