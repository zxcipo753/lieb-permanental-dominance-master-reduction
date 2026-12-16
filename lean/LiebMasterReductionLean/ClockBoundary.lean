module

public import LiebMasterReductionLean.ClockSample

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def boundary (n : ℕ) :=
  if n < 92 then 92 else if n < 121 then 121 else if n < 150 then 150
  else if n < 179 then 179 else if n < 208 then 208 else if n < 237 then 237
  else if n < 266 then 266 else if n < 320 then 320 else 360

theorem available (l : ℕ) (hl : l < 360) : l < boundary l ∧ boundary l ≤ 360 := by
  unfold boundary
  split_ifs <;> omega

theorem stable {l n : ℕ} (hn : l ≤ n) (ht : n < boundary l) : table n = table l := by
  unfold boundary at ht
  have h92 : n < 92 ↔ l < 92 := by split_ifs at ht <;> omega
  have h121 : n < 121 ↔ l < 121 := by split_ifs at ht <;> omega
  have h150 : n < 150 ↔ l < 150 := by split_ifs at ht <;> omega
  have h179 : n < 179 ↔ l < 179 := by split_ifs at ht <;> omega
  have h208 : n < 208 ↔ l < 208 := by split_ifs at ht <;> omega
  have h237 : n < 237 ↔ l < 237 := by split_ifs at ht <;> omega
  have h266 : n < 266 ↔ l < 266 := by split_ifs at ht <;> omega
  have h320 : n < 320 ↔ l < 320 := by split_ifs at ht <;> omega
  simp only [table,h92,h121,h150,h179,h208,h237,h266,h320]

def actual (g : ℕ → ℝ) (x t : ℝ) (n : ℕ) :=
  mass n * (table n).eval x (t*g n)

def Entry.Covers (e : Entry) (g : ℕ → ℝ) (l h : ℕ) : Prop :=
  ∀ x, validShape x → ∀ t : ℝ, 1 ≤ t →
    e.eval x (log t) ≤ ∑ n ∈ Finset.Ico l h, actual g x t n

namespace Entry
variable {g : ℕ → ℝ} {l h u : ℕ} {a b : Entry}

theorem empty (g : ℕ → ℝ) (n : ℕ) : zero.Covers g n n := by
  intro x hx t ht
  simp [eval_zero]

theorem joined (hl : l ≤ u) (hu : u ≤ h) (ha : a.Covers g l u) (hb : b.Covers g u h) :
    (a.add b).Covers g l h := by
  intro x hx t ht
  rw [eval_add,← Finset.sum_Ico_consecutive _ hl hu]
  exact add_le_add (ha x hx t ht) (hb x hx t ht)

def block (l h : ℕ) (q : ℤ) := scale (clockSpan l h) ((table l).sample q)

theorem block_bound {q : ℤ} (hl : l ≤ h) (hu : h ≤ boundary l)
    (hs : ∀ n, l ≤ n → n < h → 0 ≤ g n ∧ val q ≤ g n) :
    (block l h q).Covers g l h := by
  intro x hx t ht
  have he := mass_interval hl
  have hp : 0 ≤ survive l - survive h :=
    he ▸ Finset.sum_nonneg fun n _ => (mass_pos n).le
  refine (eval_scale _ hx (Real.log_nonneg ht) (span_bounds l h) hp).trans ?_
  rw [← he,Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hn
  obtain ⟨hc,hd⟩ := hs n ha hb
  rw [actual,stable ha (hb.trans_le hu)]
  exact mul_le_mul_of_nonneg_left (Panel.sample_le (table_ok _) hx ht hc hd) (mass_pos n).le
end Entry

end Clock
end Lieb
