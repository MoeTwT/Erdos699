module

/-!
# Initial segment of a bound for the logarithm of the least common multiple

Successive least common multiples are compared with powers of two.
The division of the exponent rounds down, so no comparison uses reals.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Cheb39

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def test (n a : Nat) : Nat → Bool
  | 0 => true
  | j+1 =>
    let b := Nat.lcm (n+1) a
    Nat.ble b (Nat.shiftLeft 1 (39*(n+1)/25)) && test (n+1) b j

theorem tested : test 0 1 8192 = true := by decide +kernel

theorem checked (f : Nat → Nat) (hnext : ∀ n, f (n+1) = Nat.lcm (n+1) (f n))
    (k n : Nat) (h : test n (f n) k = true) :
    ∀ v : Nat, n < v → v ≤ n+k → f v ≤ 2^(39*v/25) := by
  induction k generalizing n with
  | zero => intro v hv hle; omega
  | succ k ih =>
    simp only [test, ← hnext, Bool.and_eq_true, Nat.ble_eq] at h
    intro v hv hle
    by_cases hh : n + 1 = v
    · subst v
      have hx := h.1
      change f (n+1) ≤ 1 <<< (39*(n+1)/25) at hx
      rw [Nat.shiftLeft_eq, Nat.one_mul] at hx
      exact hx
    exact ih (n+1) h.2 v (by omega) (by omega)

end Erdos699.Seven.Analytic.Cheb39
