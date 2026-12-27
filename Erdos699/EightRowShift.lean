module

public import Erdos699.Eighth
public import Erdos699.SevenClosure

/-!
# Primes from the preceding row

If 49 divides n then the seventh coefficient in row n-1 is prime to 7.
Applying the seventh-column theorem on either side of the column j
forces a large prime factor of each of j and n-j outside the support of n.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

theorem row_shift_primes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h49 : 49 ∣ n) :
    (∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ j ∧ ¬ p ∣ n) ∧
    (∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ n-j ∧ ¬ q ∣ n) := by
  have hn : n - 1 + 1 = n := by omega
  have shift (k x : ℕ) (hk : 7 < k) (hkn : k ≤ (n-1)/2)
      (he : n * (n-1).choose k = n.choose j * x) :
      ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ x ∧ ¬ p ∣ n := by
    obtain ⟨p,hp,h7,hd⟩ := Seven.column_seven hk hkn
    obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
    have hr := (multiplied_position (by decide : 0 < 7) (by omega : 7 ≤ n-1)
      hp hp.ne_zero ha).1
    have h8 : 8 ≤ p := by
      by_contra! h
      have hp7 : p = 7 := by omega
      subst p
      rw [show 7*7 = 7^2 by rfl, Nat.factorization_pow_self hp] at hr
      change (n-1) % 49 < 7 at hr
      omega
    have hpn : ¬ p ∣ n := by
      intro h
      have hnd : ¬ p ∣ 7 := fun d => (Nat.not_le_of_lt h8) (Nat.le_of_dvd (by decide) d)
      rw [Nat.factorization_mul (by decide : (7 : ℕ) ≠ 0) hp.ne_zero,
        add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, hp.factorization_self,
        zero_add, pow_one] at hr
      have hsub := Nat.dvd_sub h (Nat.dvd_sub_mod (n := p) (n-1))
      have := Nat.le_of_dvd (by omega) hsub
      omega
    have ha8 : p ∣ n.choose 8 := by
      have hm := Nat.add_one_mul_choose_eq (n-1) 7
      rw [hn] at hm
      have hmul : p ∣ n.choose 8 * 8 := hm ▸ dvd_mul_of_dvd_right ha n
      exact (hp.dvd_mul.mp hmul).resolve_right (by
        intro h
        have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow (show p ∣ 2^3 from h))
        omega)
    have hx : p ∣ n.choose j * x := he ▸ dvd_mul_of_dvd_right hb n
    exact ⟨p,hp,h8,(hp.dvd_mul.mp hx).resolve_left
      (fun h => hbad ⟨p,hp,h8,Nat.dvd_gcd ha8 h⟩),hpn⟩
  have hleft := shift (j-1) j (by omega) (by omega) (by
    have he := Nat.add_one_mul_choose_eq (n-1) (j-1)
    rwa [hn, show j-1+1 = j by omega] at he)
  refine ⟨hleft, ?_⟩
  by_cases h : n = 2*j
  · rw [show n-j = j by omega]
    exact hleft
  apply shift j (n-j) (by omega) (by omega)
  have he := Nat.choose_mul_succ_eq (n-1) j
  rwa [hn, Nat.mul_comm ((n-1).choose j)] at he

end Erdos699.Peaks.Eight
