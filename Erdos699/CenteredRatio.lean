module

public import Erdos699.Small
public import Erdos699.PeakDivisor

/-!
# Centering the two descending products before comparing them

Pair the outside terms and recurse on the inside. Doubling the
midpoints avoids division and handles even and odd lengths uniformly.
The gcd argument from columns one and two then works for all indices.
-/

@[expose] public section
namespace Erdos699.CenteredRatio

private theorem square {x k : ℕ} (hk : k ≤ x) :
    (2*x-k)^2 = 4*((x-k)*x)+k^2 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2*(k+z)-k = k+2*z by omega,Nat.add_sub_cancel_left]
  ring

private theorem outer {k j n : ℕ} (h : k ≤ j) (hjn : j ≤ n) :
    ((j-k)*j)*(2*n-k)^2 ≤ ((n-k)*n)*(2*j-k)^2 := by
  rw [square (h.trans hjn),square h]
  have ht := Nat.mul_le_mul_right (k^2) (Nat.mul_le_mul (Nat.sub_le_sub_right hjn k) hjn)
  linarith only [ht]

/-- A midpoint version of the descending factorial ratio inequality. -/
theorem descending : ∀ {i j n : ℕ}, i ≤ j → j ≤ n →
    j.descFactorial i * (2*n+1-i)^i ≤ n.descFactorial i * (2*j+1-i)^i
  | 0, _, _, _, _ => by simp
  | 1, _, _, _, _ => by simp; exact by ring_nf; omega
  | i+2, j+1, n+1, hi, hj => by
    have ht := outer (k:=i+1) (by omega : i+1 ≤ j+1) hj
    have hh := descending (i:=i) (j:=j) (n:=n) (by omega) (by omega)
    rw [show 2*(n+1)-(i+1) = 2*n+1-i by omega,
      show 2*(j+1)-(i+1) = 2*j+1-i by omega] at ht
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ (n+1),
      Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
      show 2*(n+1)+1-(i+2) = 2*n+1-i by omega, show 2*(j+1)+1-(i+2) = 2*j+1-i by omega,
      pow_add, pow_add]
    convert Nat.mul_le_mul ht hh using 1 <;> ring
  | _+2, 0, _, h, _ => by omega
  | _+2, _+1, 0, _, h => by omega

/-- No failure assumption, and it suffices that i ≤ j ≤ n. -/
theorem gcd_lower {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    (2*n+1-i)^i ≤ Nat.gcd (n.choose i) (n.choose j) * (2*j+1-i)^i := by
  have h := descending hij hj
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc,mul_assoc] at h
  have hm := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos i)
  have hg := Nat.gcd_pos_of_pos_left (n.choose j) (Nat.choose_pos (hij.trans hj))
  have hc := Nat.choose_pos hij
  have hd := Nat.le_of_dvd (Nat.mul_pos hg hc) (choose_dvd_gcd_mul hij)
  apply Nat.le_of_mul_le_mul_left _ hc
  exact hm.trans ((Nat.mul_le_mul_right _ hd).trans_eq (by ac_rfl))

/-- In the first half, the usual bound by 2^i is strict from column two. -/
theorem strict {n i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ n/2) :
    2^i < Nat.gcd (n.choose i) (n.choose j) := by
  apply Nat.lt_of_mul_lt_mul_right (a := (2*j+1-i)^i)
  rw [← mul_pow]
  exact (Nat.pow_lt_pow_left (by omega : 2*(2*j+1-i) < 2*n+1-i) (by omega : i ≠ 0)).trans_le
    (gcd_lower hij (by omega))

/-- Combine the centered ratio and the weighted small-prime bound at six. -/
theorem six {n j : ℕ} (hn : 8192 ≤ n) (hij : 6 < j) (hj : j ≤ n/2)
    (bad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j)) :
    294*(2*n-5)^6 ≤ n^3*(2*j-5)^6 := by
  have h := Peaks.PeakDivisor.small_indices (by decide) (by decide) hn bad
  rw [show (Peaks.indices 6).card = 3 by decide +kernel,
    show Peaks.PeakDivisor.factor 6 = 6 by decide +kernel,← mul_assoc] at h
  have h' := gcd_lower hij.le (by omega : j ≤ n)
  rw [show 2*n+1-6 = 2*n-5 by omega, show 2*j+1-6 = 2*j-5 by omega] at h'
  exact (Nat.mul_le_mul_left 294 h').trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h)

end Erdos699.CenteredRatio
