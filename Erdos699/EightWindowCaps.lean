module

public import Erdos699.WindowCaps
public import Erdos699.EightGrowth
public import Erdos699.EightAbsGap
public import Erdos699.EightOrders74

/-!
# A lower bound at seven from the shorter comparison window

For every exceptional row at index eight, the powers recorded in the
nine-term window occur among its first seven entries. The Padé trees
therefore apply to the same coordinates as the row-count estimates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.WindowCaps
open Slots Nine

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

/-- Change both the scale and the direction of rounding. -/
theorem rescale {n i p : ℕ} (hn : 1 < n) (hp : 0 < p) (d e : ℕ) :
    d * low i e n p ≤ e * levelAt i d n p := by
  apply (Nat.pow_le_pow_iff_right hn).mp
  calc
    _ = (n ^ low i e n p)^d := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (top n i p ^ e)^d := Nat.pow_le_pow_left (low_pow i e n hp) _
    _ = (top n i p ^ d)^e := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (n ^ levelAt i d n p)^e := Nat.pow_le_pow_left (Nat.le_pow_clog hn _) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

private theorem reduce_height {n a b : ℕ} (h : 2^a ≤ n) (hab : b ≤ a) : 2^b ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hab).trans h

/-- No extra placement hypothesis is required after excluding the last offset. -/
theorem caps_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    Window.Caps (Ten.level n 9 2) (Ten.level n 9 3) (Ten.level n 9 5) := by
  have hn : 2^524288 ≤ n :=
    reduce_height (large hij hj hbad) (by decide)
  have ht := CyclicEight.no_last_position (by decide : 7 ≤ 8) hij hj hbad
    (by decide : 3 ≤ 3) (by decide)
  apply Window.shifted (s:=0) hn
  intro p hp
  have hp' : p ∈ indices 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  refine ⟨n % p^3, ?_, by rw [Nat.zero_add]; exact (abs_position hij hj hbad hp').2⟩
  simp only [residues, Quad.LE] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  clear * - ht hp
  rcases hp with rfl | rfl | rfl <;> omega

/-- The three levels in millionths, with the same rounding as the count. -/
theorem triple235_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (levels n).a + (levels n).b + (levels n).c ≤ 2300833 := by
  have hn : 1 < n := by omega
  have hs := (caps_of_failure hij hj hbad).2.2.2.1
  have ha := rescale (i:=9) hn (by decide : 0 < 2) 2400 1000000
  have hb := rescale (i:=9) hn (by decide : 0 < 3) 2400 1000000
  have hc := rescale (i:=9) hn (by decide : 0 < 5) 2400 1000000
  simp only [levels, Quad.pack, levelAt, Ten.level] at ha hb hc hs ⊢
  omega

/-- Subtract the certified upper bound from the four-prime growth bound. -/
theorem seven_floor {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    169751 ≤ (levels n).d := by
  have hu := triple235_of_failure hij hj hbad
  have hl := growth_sum hij hj hbad
  unfold Quad.sum at hl
  omega

/-- The projected two-prime bound for the coordinates at 2 and 5. -/
theorem pair25_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (levels n).a + (levels n).c ≤ 1581666 := by
  have hn : 1 < n := by omega
  have hs := (caps_of_failure hij hj hbad).2.1
  have ha := rescale (i:=9) hn (by decide : 0 < 2) 2400 1000000
  have hc := rescale (i:=9) hn (by decide : 0 < 5) 2400 1000000
  simp only [levels, Quad.pack, levelAt, Ten.level] at ha hc hs ⊢
  omega

/-- The projected two-prime bound for the coordinates at 3 and 5. -/
theorem pair35_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (levels n).b + (levels n).c ≤ 1535833 := by
  have hn : 1 < n := by omega
  have hs := (caps_of_failure hij hj hbad).2.2.1
  have hb := rescale (i:=9) hn (by decide : 0 < 3) 2400 1000000
  have hc := rescale (i:=9) hn (by decide : 0 < 5) 2400 1000000
  simp only [levels, Quad.pack, levelAt, Ten.level] at hb hc hs ⊢
  omega

end Erdos699.Peaks.Eight.WindowCaps
