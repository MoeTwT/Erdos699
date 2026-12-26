module

public import Erdos699.RowComparison
public import Erdos699.Middle
public import Erdos699.Third

/-!
# The two prime-power families at index four

The cases n = 2P+t and n = 3P+t are suggested by N. F. Martini,
rolottr/erdos-699-binomial-gcd, UniformGap (v0.6.1). We use the existing
middle and third bands. The two outside offsets also work for any row
divisible by six, via the single divisor n−1.
-/

@[expose] public section
namespace Erdos699

/-- On rows divisible by six the third band extends one step on each side. -/
theorem quartic_third_band {n j : ℕ} (hj : 4 < j) (hj2 : j ≤ n/2)
    (h6 : 6 ∣ n) (hl : n ≤ 3*j + 3) (hr : 3*j ≤ n + 6) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  by_cases hsmall : j ≤ 12 * 4
  · exact E699H1.twelve_mul n 4 j (by decide) hj hj2 hsmall
  by_cases hmid : n ≤ 3*j + 2 ∧ 3*j ≤ n + 5
  · exact near_third (by decide) hj hj2 hmid.1 (by omega)
  by_contra hbad
  have hpr : ∀ q : ℕ, q.Prime → q ∣ n-1 → 4 < q := by
    intro q hq hd
    by_contra! h
    have h23 : q = 2 ∨ q = 3 := by interval_cases q <;> norm_num at hq <;> norm_num
    rcases h23 with rfl|rfl <;> omega
  have h := (transfer_shift_both (t:=1) (by decide : 1 < 4) hj.le hj2
    (dvd_refl (n-1)) hpr hbad).1
  have hd : n-1 ∣ 9 * (j * (j-1)) := by
    apply dvd_mul_of_dvd_right
    have h' : n-1 ∣ j.descFactorial 2 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_right h _
    simpa only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      mul_comm] using h'
  rcases (show n = 3*j + 3 ∨ 3*j = n + 6 by omega) with hn|hn
  · have hv : n-1 ∣ 10 := by
      apply (Nat.dvd_add_left (Nat.dvd_mul_right (n-1) (3*j-5))).mp
      rw [show 10 + (n-1)*(3*j-5) = 9 * (j * (j-1)) by
        zify [show 1 ≤ j by omega, show 5 ≤ 3*j by omega, show 1 ≤ n by omega] at hn ⊢
        linear_combination (3*(j:ℤ)-5) * hn]
      exact hd
    have := Nat.le_of_dvd (by decide : 0 < 10) hv
    omega
  · have hv : n-1 ∣ 28 := by
      apply (Nat.dvd_add_left (Nat.dvd_mul_right (n-1) (3*j+4))).mp
      rw [show 28 + (n-1)*(3*j+4) = 9 * (j * (j-1)) by
        zify [show 1 ≤ j by omega, show 1 ≤ n by omega] at hn ⊢
        linear_combination -(3*(j:ℤ)+4) * hn]
      exact hd
    have := Nat.le_of_dvd (by decide : 0 < 28) hv
    omega

/-- Both multipliers and all four offsets in one statement. -/
theorem quartic_prime_power_rows {n j c p e t : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) (hc : c = 2 ∨ c = 3)
    (ht : t < 4) (hn : n = c * p^e + t) (hj : 4 < j) (hj2 : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) := by
  by_contra hbad
  have hP : 5 ≤ p^e := hp5.trans (Nat.le_self_pow he.ne' p)
  have hpd : p^e ∣ n-t := by rw [hn, Nat.add_sub_cancel]; exact dvd_mul_left _ _
  have hd : p ∣ n.descFactorial 4 := by
    apply Dvd.dvd.trans _ (desc_mono_dvd n (show t+1 ≤ 4 by omega))
    rw [Nat.descFactorial_succ]
    exact dvd_mul_of_dvd_left ((dvd_pow_self p he.ne').trans hpd) _
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hpi := (hp.dvd_mul.mp hd).resolve_left (fun h => by
    have := hp.dvd_factorial.mp h
    omega)
  have hs := Erdos699I3.digit_lemma hp (by omega) (show t < p^e by omega) hpd
    (show j ≤ n by omega) (fun h => hbad ⟨p,hp,by omega,Nat.dvd_gcd hpi h⟩)
  have hle : p^e ≤ j := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at hs
    omega
  have hjp : j < 2*p^e := by rcases hc with rfl|rfl <;> omega
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (show j - p^e < p^e by omega)] at hs
  apply hbad
  rcases hc with rfl|rfl
  · exact near_middle (by decide) hj hj2 (by omega)
  · by_cases ht3 : t = 3
    · have hpo : Odd (p^e) := (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))).pow
      obtain ⟨k,hk⟩ := hpo
      exact quartic_third_band hj hj2 (by omega) (by omega) (by omega)
    · exact near_third (by decide) hj hj2 (by omega) (by omega)

end Erdos699
