module

public import Erdos699.EightCyclicEstimate

/-!
# Both choices of sign give integer upper bounds on the two products
-/

@[expose] public section
namespace Erdos699.CyclicEight
open OAI.NumberTheory.Beal.Cyclic

set_option maxHeartbeats 220000
set_option exponentiation.threshold 1000000000

private theorem outer_two {n : ℕ} (hn : 10 < n) (he : n % 2^3 = 2) :
    (n-1).factorization 2 = 0 ∧ 1 ≤ (n-2).factorization 2 := by
  have ht : 2 ∣ n-2 := by omega
  have hu : ¬2 ∣ n-1 := by omega
  exact ⟨Nat.factorization_eq_zero_of_not_dvd hu,
    Nat.prime_two.factorization_pos_of_dvd (by omega) ht⟩

private theorem outer_seven {n : ℕ} (hn : 10 < n) (he : n % 7^3 = 0) :
    (n-1).factorization 7 = 0 ∧ 1 ≤ n.factorization 7 := by
  have ht : 7 ∣ n := (dvd_pow_self 7 (by decide : 3 ≠ 0)).trans (Nat.dvd_of_mod_eq_zero he)
  have hu : ¬7 ∣ n-1 := by clear he; omega
  exact ⟨Nat.factorization_eq_zero_of_not_dvd hu,
    (by decide : Nat.Prime 7).factorization_pos_of_dvd (by omega) ht⟩

private theorem middle {p n : ℕ} (hp : p.Prime) (hn : 10 < n) (he : n % p^3 = 1) :
    3 ≤ (n-1).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (by omega : n-1 ≠ 0)).mp
  apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mp
  exact (Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by decide : 3 ≠ 0))).trans he.symm

theorem integral_upper (global : Global Shape.Local)
    {n : ℕ} (hn : 2^100000000 ≤ n) (hn' : 10 < n)
    (hn2 : n % 2^3 = 2) (hn3 : n % 3^3 = 1) (hn5 : n % 5^3 = 1) (hn7 : n % 7^3 = 0)
    {a b c d : ℕ} (ha : 2^a ∣ n-2) (hb : 3^b ∣ n-1) (hc : 5^c ∣ n-1) (hd : 7^d ∣ n) :
    (2^a)^40 * (3^b)^100 * (5^c)^100 * (7^d)^100 ≤ n^203 ∧
    (2^a)^100 * (3^b)^100 * (5^c)^100 * (7^d)^40 ≤ n^203 := by
  let A := (n-2).factorization 2
  let B := (n-1).factorization 3
  let C := (n-1).factorization 5
  let D := n.factorization 7
  have hl (a b c d : ℕ) (hh : (40:ℝ)*a*Real.log 2 + 100*b*Real.log 3 + 100*c*Real.log 5 + 100*d*Real.log 7 ≤ 200*Real.log n+1200) := outer_slack hn hh
  have hu (a b c d : ℕ) (hh : (100:ℝ)*a*Real.log 2 + 100*b*Real.log 3 + 100*c*Real.log 5 + 40*d*Real.log 7 ≤ 200*Real.log n+1200) := inner_slack hn hh
  have wh := @weighted_height global n hn hn'
  clear hn
  obtain ⟨H₂,Hₐ⟩ := outer_two hn' hn2
  obtain ⟨H₇,HDp⟩ := outer_seven hn' hn7
  have H₃ := middle Nat.prime_three hn' hn3
  have H₅ := middle (by decide : Nat.Prime 5) hn' hn5
  clear hn2 hn3 hn5 hn7
  have hₐ : 2^a ≤ 2^A := Nat.pow_le_pow_right (by decide)
    ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp ha)
  have hB : 3^b ≤ 3^B := Nat.pow_le_pow_right (by decide)
    ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hb)
  have hC : 5^c ≤ 5^C := Nat.pow_le_pow_right (by decide)
    (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by omega)).mp hc)
  have hD : 7^d ≤ 7^D := Nat.pow_le_pow_right (by decide)
    (((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization (by omega)).mp hd)
  have comp (u v : ℕ) : (2^a)^u * (3^b)^100 * (5^c)^100 * (7^d)^v ≤
      (2^A)^u * (3^B)^100 * (5^C)^100 * (7^D)^v :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hₐ _)
      (Nat.pow_le_pow_left hB _)) (Nat.pow_le_pow_left hC _)) (Nat.pow_le_pow_left hD _)
  have hA' : 2^A ∣ n-2 := Nat.ordProj_dvd _ _
  have hD' : 7^D ∣ n := Nat.ordProj_dvd _ _
  constructor
  · apply (comp 40 100).trans
    apply hl
    have hbound := wh (z:=1-(n:ℤ)) (by omega)
      H₂ H₇ H₃ H₅ false Hₐ HDp
      (by rw [show ((1-(n:ℤ))-Shape.ε false).natAbs = n-2 by unfold Shape.ε; split <;> first | contradiction | omega]; exact hA')
      (by rw [show ((1-(n:ℤ))-Shape.ε (!false)).natAbs = n by simp [Shape.ε]]; exact hD')
    exact hbound
  · apply (comp 100 40).trans
    apply hu
    have hbound := wh (z:=(n:ℤ)-1) (by omega)
      H₂ H₇ H₃ H₅ true Hₐ HDp
      (by rw [show (((n:ℤ)-1)-Shape.ε true).natAbs = n-2 by unfold Shape.ε; split <;> first | contradiction | omega]; exact hA')
      (by rw [show (((n:ℤ)-1)-Shape.ε (!true)).natAbs = n by simp [Shape.ε]]; exact hD')
    exact hbound

end Erdos699.CyclicEight
