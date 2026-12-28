module

public import Erdos699.EightTripleWindows
public import Erdos699.EightShortLink

/-!
# The contradiction supplied by a short-interval certificate

Take the integer part of the base-n logarithm of m^1000. Its successor
bounds the height from above, while the integer itself suffices for the
product of prime powers from below.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Slots Nine Abs Polynomial

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

theorem exclude_block {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    {P Q : List ℕ} (hx : Profile P (levels n)) (hy : Profile Q (levels m))
    (data : Blocked (residues n 3) (residues m 3) P Q (Nat.log n (m^1000))) : False := by
  obtain ⟨K,a,b,d,hc,⟨A,B,D,hA,hB,hD,h₂,h₃,h₅,h₇⟩,hp⟩ := data
  let f := fun p : ℕ => if p = 2 then K.a else if p = 3 then K.b else if p = 5 then K.c else K.d
  have hz : ∀ p ∈ indices 8, ∀ i < f p,
      jet (form A B D (m % p^3)) (n % p^3) i = 0 := by
    intro p h
    rcases four_cases h with rfl|rfl|rfl|rfl
    · exact h₂
    · exact h₃
    · exact h₅
    · exact h₇
  have hn := large hij hj hbad
  have hn1 : 1 < n := by clear * - hij hj; omega
  have ht := eval_height hn (Nat.lt_pow_succ_log_self hn1 (m^1000)).le
    hc.1 hc.2.1 hc.2.2 (le_refl 2000) hA hB hD
  have heval : 0 < (form A B D m).eval (n:ℤ) := by
    simp only [form, eval_add, eval_mul, eval_pow, eval_C]
    have hm := Int.natCast_nonneg m
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (hA.pos hn) (mul_nonneg hm (hB.pos hn).le))
      (mul_nonneg (sq_nonneg _) (hD.pos hn).le)
  have hl := Nat.pow_log_le_self n (pow_ne_zero 1000 (by clear * - hik hk; omega : m ≠ 0))
  exact ht.not_ge ((Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn1) (hp _ _ hx hy)).trans
    (value_lower hij hj hbad hik hk hbad' (K:=f) hl heval hz))

end Erdos699.Peaks.Eight.ShortSpan.Three
