module

public import Erdos699.SevenJetPositions
public import Erdos699.SevenJet012
public import Erdos699.SevenJetCaps012

/-!
# Excluding the ordered offsets (0,1,2) in column seven

The total level is at least 5019. Given the specified order, the joint
bounds and the bounds from the difference of the endpoint squares imply
a weighted sum at most 405550. The interpolation product of degree 260
forces that same sum to be at least 405568.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset

set_option exponentiation.threshold 1000000

theorem total_level {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    5019 ≤ Ten.level n 7 2 + Ten.level n 7 3 + Ten.level n 7 5 := by
  have hn1 : 1 < n := by omega
  have hM := scaled_growth hn (mass_growth (by omega) hij hj hbad)
  have hl : n^55199 < (top n 7 2 * top n 7 3 * top n 7 5)^26400 := by
    rw [mass, show indices 7 = {2,3,5} by decide +kernel] at hM
    simpa [mul_assoc] using hM
  have hu : (top n 7 2 * top n 7 3 * top n 7 5)^2400 ≤
      n^(Ten.level n 7 2 + Ten.level n 7 3 + Ten.level n 7 5) := by
    rw [mul_pow, mul_pow, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog hn1 _) (Nat.le_pow_clog hn1 _))
      (Nat.le_pow_clog hn1 _)
  have hp := Nat.pow_le_pow_left hu 11
  rw [← pow_mul, ← pow_mul] at hp
  have hz := (Nat.pow_lt_pow_iff_right hn1).mp (hl.trans_le hp)
  omega

theorem exclude012 {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p)
    (e2 : n % 8 = pos 2) (e3 : n % 9 = pos 3) (e5 : n % 25 = pos 5) :
    (pos 2,pos 3,pos 5) ≠ (0,1,2) := by
  simp only [Ne, Prod.mk.injEq]
  rintro ⟨h2,h3,h5⟩
  have hjoint := joint hn hij hj hbad (by rw [e2,e3,e5,h2,h3,h5])
    (by rw [e2]; exact hd 2) (by rw [e3]; exact hd 3) (by rw [e5]; exact hd 5)
  have hu := cap012 hn (by simpa only [h2, Nat.sub_zero] using hd 2)
    (by simpa only [h3] using hd 3) (by simpa only [h5] using hd 5) hjoint
    (total_level hn hij hj hbad) (e3.trans h3)
  obtain ⟨F,hF,hb,hv⟩ := poly012 hij hj hbad
  have hl := weight_bound_budget (m := m012) (M := 429) (C := 6800) (T := 32)
    hn (by decide +kernel) (by decide) hF hb (by decide) (by decide) hv ht hd
  rw [three_terms, h2, h3, h5, show m012 0 = 95 by rfl, show m012 1 = 78 by rfl,
    show m012 2 = 59 by rfl] at hl
  omega

end Erdos699.Seven
