module

public import Erdos699.Eight025Height
public import Erdos699.EightEarlyCoincident
import all Erdos699.EightResidualBounds

/-!
# Prime-power congruences for 2015, 5102, 1025 and 0216

The exponents can vary independently. We use a small power comparison
for each prime and raise it to the common scale 100000.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000

private theorem high_power {n p c d L : ℕ} (hn : 2^500000000 ≤ n) (hp : 1 < p)
    (hl : L ≤ low 9 1000000 n p) (hc : p^c ≤ 2^d) (he : d * 200 ≤ L) :
    p^(c*100000) ∣ Slots.top n 9 p := by
  have h : p^(c*100000) ≤ Slots.top n 9 p := by
    apply (Nat.pow_le_pow_iff_left (by decide : 1000000 ≠ 0)).mp
    calc
      _ = ((p^c)^100000)^1000000 := by rw [pow_mul]
      _ ≤ ((2^d)^100000)^1000000 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hc _) _
      _ ≤ (2^500000000)^low 9 1000000 n p := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n^low 9 1000000 n p := Nat.pow_le_pow_left hn _
      _ ≤ _ := low_pow _ _ _ (by omega)
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp).mp h)

/-- Each of the four cube residues persists up to its own exponent bound. -/
theorem high_prime_residues {n j a b c d : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : highPlacement (residues n 3))
    (ha : 3 ≤ a) (ha' : a ≤ 295000000) (hb : 3 ≤ b) (hb' : b ≤ 188900000)
    (hc : 3 ≤ c) (hc' : c ≤ 119000000) (hd : 3 ≤ d) (hd' : d ≤ 92900000) :
    (⟨n % 2^a, n % 3^b, n % 5^c, n % 7^d⟩ : Quad) = residues n 3 := by
  obtain ⟨pos,ht,hpos,hw⟩ := Residual.positions hij hj hbad (rfl : residues n 3 = residues n 3)
  have hn := high_height hij hj hbad hr
  obtain ⟨h₂,h₃,h₅,h₇⟩ := high_levels hij hj hbad hr
  have step {p e k : ℕ} (hp : p ∈ indices 8) (he : p^e ∣ Slots.top n 9 p)
      (hk : 3 ≤ k) (hke : k ≤ e) : n % p^k = pos p := by
    have hpr := (Finset.mem_filter.mp hp).2
    have hdiv := ((pow_dvd_pow p hke).trans he).trans (ninth_dvd hij hj hbad hp (ht p) (hpos p))
    have h : n % p^k = pos p % p^k :=
      ((Nat.modEq_iff_dvd' ((ht p).le.trans (by clear * - hij hj; omega : 8 ≤ n))).mpr hdiv).symm
    exact h.trans (Nat.mod_eq_of_lt ((ht p).trans_le
      ((Nat.pow_le_pow_left hpr.two_le 3).trans (Nat.pow_le_pow_right hpr.pos hk))))
  have h2 := high_power (c:=2950) (d:=2950) hn (by decide : 1 < 2) h₂ le_rfl (by decide)
  have h3 := high_power (c:=1889) (d:=2995) hn (by decide : 1 < 3) h₃ (by decide +kernel) (by decide)
  have h5 := high_power (c:=1190) (d:=2765) hn (by decide : 1 < 5) h₅ (by decide +kernel) (by decide)
  have h7 := high_power (c:=929) (d:=2610) hn (by decide : 1 < 7) h₇ (by decide +kernel) (by decide)
  rw [step (by decide) h2 ha ha', step (by decide) h3 hb hb',
    step (by decide) h5 hc hc', step (by decide) h7 hd hd']
  exact hw

theorem high_residues {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : highPlacement (residues n 3)) (hk : 3 ≤ k) (hu : k ≤ 92900000) :
    residues n k = residues n 3 :=
  high_prime_residues hij hj hbad hr hk (by omega) hk (by omega) hk (by omega) hk hu

end Erdos699.CyclicEight
