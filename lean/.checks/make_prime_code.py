from pathlib import Path
d=Path('LiebMasterReductionLean')
s=(d/'FivePairCode.lean').read_text()
s=s[:s.index('def parity5')].replace('PairPartner','JointComparisons').replace('public import LiebMasterReductionLean.FiveAction\n','').replace('An invariant binary code on five transitive positions is either\nconstant or contains the even code. Count fixed points of a 5-cycle.', 'The even subcode on a prime number of pairs has order congruent to one modulo the prime.') + '''variable {b : ℕ}
def parityMap (b : ℕ) : Bits b →* ℤˣ where
  toFun w := ∏ i, w i
  map_one' := by simp
  map_mul' := by intro x y; simp [Finset.prod_mul_distrib]

theorem parity_order [NeZero b] : Nat.card (parityMap b).ker = 2^(b-1) := by
  have h := Subgroup.card_ker_mul_card_of_surjective (f:=parityMap b)
    (show Function.Surjective (parityMap b) from fun y => ⟨bit 0 y,total 0 y⟩)
  rw [Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [h,← pow_succ,Nat.sub_add_cancel (NeZero.pos b)]
  unfold Bits
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_units_int,Nat.card_fin]

'''
t=(d/'FivePairCode.lean').read_text()
u=t[t.index('theorem five_transitive'):t.index('  have hd\' : Nat.card L')].replace('five_transitive','prime_transitive').replace('Nat.prime_five','hp').replace('5','b').replace('parityb','(parityMap b)')
u=u.replace('prime_transitive (P','prime_transitive (hp : b.Prime) (P').replace('by omega)\n  obtain','by rw [hc]; exact hp.one_lt)\n  obtain')
u=u.replace('theorem five_code','theorem even_code_mod [NeZero b] (hp : b.Prime) (hb : 5 ≤ b)').replace('Uniform p s ⊤ ∨ (parityMap b).ker ≤ code p s hs ⊤','Nat.card (code p s hs ⊤ ⊓ (parityMap b).ker : Subgroup (Bits b)) ≡ 1 [MOD b]').replace('prime_transitive P hP','prime_transitive hp P hP')
u=u[:u.index('      change v.val.val 0 ^')] + '''      rcases Int.units_eq_one_or (v.val.val 0) with h|h
      · exact h
      rw [h,(hp.odd_of_ne_two (by omega)).neg_one_pow] at he
      contradiction
''' + u[u.index('    exact Subtype.ext (funext fun i => (hv i)'):]
(d/'PrimeCode.lean').write_text(s+u+'''  exact hm

end Lieb.Reduction.PairTransport
''')
