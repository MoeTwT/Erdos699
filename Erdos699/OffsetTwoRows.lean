module

public import Erdos699.OffsetOneEight
public import Erdos699.OffsetTwo
public import Erdos699.Small

/-!
# A whole-row criterion using two consecutive offsets

The large power dividing n−2 handles the middle columns through six.
At and above seven it suffices to rule out four powers dividing n−1.
-/

@[expose] public section
namespace Erdos699.Row.Shift

/-- The exponent k in the predecessor test is independent of e. -/
theorem offset_two_row {n p e k : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hd : p^e ∣ n-2) (hlarge : 2*(n-2) ≤ (p^e)^2)
    (hc : Nat.Coprime (n-1) 30) (hk : 3 ≤ k) (hk' : k ≤ 1500000) (h7 : ¬7^k ∣ n-1)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases h2 : i ≤ 2
  · exact of_le_two hi hij hj h2
  by_cases h6 : i ≤ 6
  · exact offset_two_square_six (by omega) h6 hij hj hp (by omega) hd hc hlarge
  by_contra hbad
  have small {r : ℕ} (hr : r.Prime) (h30 : r ∣ 30) (hpow : r^k ∣ n-1) : False :=
    hr.coprime_iff_not_dvd.mp (hc.of_dvd_left ((dvd_pow_self r (by omega : k ≠ 0)).trans hpow)) h30
  rcases CyclicEight.offset_one_power (by omega : 7 ≤ i) hij hj hbad hk hk' with h|h|h|h
  · exact small (by decide) (by decide) h
  · exact small (by decide) (by decide) h
  · exact small (by decide) (by decide) h
  · exact h7 h

/-- A simpler test, avoiding any choice of k. -/
theorem offset_two_coprime_row {n p e : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hd : p^e ∣ n-2) (hlarge : 2*(n-2) ≤ (p^e)^2)
    (hc : Nat.Coprime (n-1) 210)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases h2 : i ≤ 2
  · exact of_le_two hi hij hj h2
  by_cases h6 : i ≤ 6
  · exact offset_two_square (by omega) (by omega) hij hj hp (by omega) hd hc hlarge
  exact CyclicEight.offset_one_coprime (by omega) hij hj hc

/-- For powers of seven the extra predecessor test is automatic. -/
theorem offset_two_seven_row {n e : ℕ}
    (hd : 7^e ∣ n-2) (hlarge : 2*(n-2) ≤ (7^e)^2) (hc : Nat.Coprime (n-1) 30)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have he : e ≠ 0 := by
    rintro rfl
    norm_num at hlarge
    omega
  have h7 : 7 ∣ n-2 := (dvd_pow_self 7 he).trans hd
  exact offset_two_row (by decide : Nat.Prime 7) le_rfl hd hlarge hc (le_refl 3)
    (by decide) (by norm_num; omega) hi hij hj

end Erdos699.Row.Shift
