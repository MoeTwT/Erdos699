module

public import Erdos699.CubicEdgeNonzero
public import Erdos699.CubicEdgeHeightSharp
public import Erdos699.CubicFifths

/-!
# A 14/17 lower bound at the left edge for index three

The two multiplicity tables need not be nonzero separately. At least
one survives after removing j(j−1) and reducing modulo 2^20.
-/

@[expose] public section
namespace Erdos699I3
open EdgePower

set_option exponentiation.threshold 6000

theorem i3_edge_weighted {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    n^14 < 2^1600 * j^17 := by
  obtain ⟨L,s,t,he,hd,hnz⟩ := certified hj hjn hg
  refine height (i3_frontier hj hjn hg).2 hj ?_ hd hnz
  rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact validA
  · exact validB

private theorem edge_intermediate {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hu : n < 2^2048) : n^14 < 2^290 * j^17 := by
  have hj0 : 0 < j := by omega
  have hn0 : 0 < n := by omega
  by_cases he : 2^212 ≤ n
  · have h : n^9 < 2^67*j^11 := by
      simpa [Nat.dist] using i3_slope_nine_elevenths (a:=0) (q:=1) hj hjn hg
        (by decide) (by decide) (by simpa)
    apply (Nat.pow_lt_pow_iff_left (by decide : (11:ℕ) ≠ 0)).mp
    calc
      (n^14)^11 = n * (n^9)^17 := by ring
      _ < 2^2048 * (2^67*j^11)^17 :=
        Nat.mul_lt_mul_of_lt_of_lt hu (Nat.pow_lt_pow_left h (by decide))
      _ ≤ (2^290 * j^17)^11 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
          ← pow_mul, ← pow_mul, show 11*17 = 17*11 by decide]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))
  · have h := i3_edge hj hjn hg
    apply (Nat.pow_lt_pow_iff_left (by decide : (5:ℕ) ≠ 0)).mp
    calc
      (n^14)^5 = n^2 * (n^4)^17 := by ring
      _ < (2^212)^2 * (192*j^5)^17 :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left (lt_of_not_ge he) (by decide))
          (Nat.pow_lt_pow_left h (by decide))
      _ ≤ (2^290 * j^17)^5 := by
        rw [mul_pow, mul_pow, ← mul_assoc, ← pow_mul j, ← pow_mul j,
          show 5*17 = 17*5 by decide]
        exact Nat.mul_le_mul_right _ (by decide +kernel)

/-- The sharper constant applies once the row is at least 2^2048. -/
theorem i3_edge_fourteen_large {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2)
    (hn : 2^2048 ≤ n) : n^14 < 2^66 * j^17 := by
  obtain ⟨L,s,t,he,hd,hnz⟩ := certified hj hjn hg
  refine heightSharp hn hj ?_ hd hnz
  rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

/-- A uniform 14/17 exponent without an assumption on the size of the row. -/
theorem i3_edge_fourteen {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2) :
    n^14 < 2^290 * j^17 := by
  rcases lt_or_ge n (2^2048) with hu|hn
  · exact edge_intermediate hj hjn hg hu
  exact (i3_edge_fourteen_large hj hjn hg hn).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))

/-- A sufficient condition for the prime in the original question at index three. -/
theorem i3_edge_prime {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n/2)
    (h : 2^290 * j^17 ≤ n^14 ∨ (2^2048 ≤ n ∧ 2^66 * j^17 ≤ n^14)) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hb
  have hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2 := by
    intro p hp hd
    have := hp.two_le
    by_contra hne
    exact hb ⟨p,hp,by omega,hd⟩
  rcases h with he|⟨hn,he⟩
  · exact (not_le_of_gt (i3_edge_fourteen hj (by omega) hg)) he
  · exact (not_le_of_gt (i3_edge_fourteen_large hj (by omega) hg hn)) he

end Erdos699I3
