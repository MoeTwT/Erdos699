module

public import Erdos699.EightAffineObstruction
import all Erdos699.EightAffineObstruction

/-!
# An upper bound on the product of any two common powers

The determinant of two small residue pairs and (n,m) is divisible by
both powers. Distinct primes give coprime powers. The preceding
obstruction rules out the only case in which their product could
exceed the size bound for this determinant.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Affine
open Slots Nine
set_option maxHeartbeats 3500000

private theorem distinct {n j p q : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (hq : q ∈ indices 8) (hpq : p ≠ q) :
    n % p^3 ≠ n % q^3 := by
  have h : ¬hasCollision (residues n 3) := fun hc =>
    hbad (CyclicEight.repeated_placement hij hj hc)
  simp only [hasCollision,residues] at h
  rcases four_cases hp with rfl|rfl|rfl|rfl <;>
    rcases four_cases hq with rfl|rfl|rfl|rfl <;> omega

theorem product_le {n m j k p q : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (hp : p ∈ indices 8) (hq : q ∈ indices 8) (hpq : p ≠ q) :
    p ^ min (depth n 9 p) (depth m 9 p) * q ^ min (depth n 9 q) (depth m 9 q) ≤ 14*m := by
  let a := n % p^3
  let b := n % q^3
  let c := m % p^3
  let d := m % q^3
  let F := det a b c d
  let w := fun r => r ^ min (depth n 9 r) (depth m 9 r)
  have ha : a ≤ 7 := Nat.le_of_lt_succ (abs_position hij hj hbad hp).1
  have hb : b ≤ 7 := Nat.le_of_lt_succ (abs_position hij hj hbad hq).1
  have hc : c ≤ 7 := Nat.le_of_lt_succ (abs_position hik hk hbad' hp).1
  have hd : d ≤ 7 := Nat.le_of_lt_succ (abs_position hik hk hbad' hq).1
  have hv : F n m ≠ 0 := fun h => lift hij hj hbad hik hk hbad' hlt ha hb hc hd
    (distinct hij hj hbad hp hq hpq) h
  have step (r : ℕ) (hr : r ∈ indices 8)
      (hz : F (n % r^3 : ℕ) (m % r^3 : ℕ) = 0) : w r ∣ (F n m).natAbs := by
    have h₁ : w r ∣ n - n % r^3 :=
      (pow_dvd_pow r (min_le_left _ _)).trans (abs_position hij hj hbad hr).2
    have h₂ : w r ∣ m - m % r^3 :=
      (pow_dvd_pow r (min_le_right _ _)).trans (abs_position hik hk hbad' hr).2
    have h₃ : ((w r):ℤ) ∣ F n m - F (n % r^3 : ℕ) (m % r^3 : ℕ) := by
      apply mod_det
      · rw [← Nat.cast_sub (Nat.mod_le _ _)]
        exact_mod_cast h₁
      · rw [← Nat.cast_sub (Nat.mod_le _ _)]
        exact_mod_cast h₂
    rw [hz, sub_zero] at h₃
    exact Int.natAbs_dvd_natAbs.mpr h₃
  have hcp : Nat.Coprime (w p) (w q) :=
    ((Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq).pow _ _
  have hp' := step p hp (by change det a b c d a c = 0; simp [det])
  have hq' := step q hq (by change det a b c d b d = 0; unfold det; ring)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hv)
    (hcp.mul_dvd_of_dvd_of_dvd hp' hq')).trans (norm ha hb hc hd (by omega) (by omega) hlt.le le_rfl)

end Erdos699.Peaks.Eight.Affine
