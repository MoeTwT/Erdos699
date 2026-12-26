module

public import Erdos699.SevenPatterns

/-!
# A determinant for comparing two differently labelled rows

The cross products share both prime powers. If m > 4n, the difference
is nonzero even when the offsets in the two rows are unrelated.
-/

@[expose] public section
namespace Erdos699.Seven

private theorem diagonal {n m u v : ℕ} (hu : u ≤ n) (hv : v ≤ m) :
    (n-u)*(m-v) + n*v + m*u = n*m + u*v := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring

private theorem off_diagonal {n m a b c d t : ℕ} (hn : 7 < n) (hm : 4*n < m)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) (hab : a < b)
    (hp : t ∣ (n-a)*(m-d)) (hq : t ∣ (n-b)*(m-c)) : t ≤ 4*m := by
  have h := diagonal (show a ≤ n by omega) (show d ≤ m by omega)
  have k := diagonal (show b ≤ n by omega) (show c ≤ m by omega)
  have hab' := Nat.mul_le_mul_left m (show a+1 ≤ b by omega)
  rw [Nat.mul_add, mul_one] at hab'
  have hnc := Nat.mul_le_mul_left n hc
  have hnd := Nat.mul_le_mul_left n hd
  have hmb := Nat.mul_le_mul_left m hb
  have had := Nat.mul_le_mul ha hd
  have hbc := Nat.mul_le_mul hb hc
  have hh : 0 < (n-a)*(m-d) - (n-b)*(m-c) := by omega
  exact (Nat.le_of_dvd hh (Nat.dvd_sub hp hq)).trans (by omega)

/-- A common divisor on the two diagonals divides a nonzero determinant. -/
theorem determinant_bound {n m a b c d t : ℕ} (hn : 7 < n) (hm : 4*n < m)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) (hab : a ≠ b)
    (hp : t ∣ (n-a)*(m-d)) (hq : t ∣ (n-b)*(m-c)) : t ≤ 4*m := by
  rcases lt_or_gt_of_ne hab with e | e
  · exact off_diagonal hn hm ha hb hc hd e hp hq
  · exact off_diagonal hn hm hb ha hd hc e hq hp

end Erdos699.Seven
