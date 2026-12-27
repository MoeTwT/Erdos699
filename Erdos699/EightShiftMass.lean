module

public import Erdos699.Eighth
public import Erdos699.SevenConics

/-!
# Power growth on both sides of an exceptional eighth-column pair

The seventh gcd in row n-1 transfers to either j or n-j, except for
its small primes. Under four residue conditions these small prime
powers already divide the product of just the two numbers n-1 and n-2.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Slots

set_option maxHeartbeats 600000

/-- The large prime factors common to the shifted seventh coefficient
and x, outside the support of n. Multiplicities are included. -/
def shiftMass (n x : ℕ) : ℕ :=
  let d := Nat.gcd ((n-1).choose 7) x
  ∏ p ∈ d.primeFactors.filter (fun p => 8 ≤ p ∧ ¬p ∣ n), p ^ d.factorization p

theorem shiftMass_dvd {n x : ℕ} (hn : 8 ≤ n) :
    shiftMass n x ∣ Nat.gcd ((n-1).choose 7) x := by
  let d := Nat.gcd ((n-1).choose 7) x
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left x (Nat.choose_pos (by omega : 7 ≤ n-1))).ne'
  exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p ^ d.factorization p)
    (filter_subset (fun p => 8 ≤ p ∧ ¬p ∣ n) d.primeFactors))
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hd).symm)

private theorem shiftMass_factor {n x p e : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (h8 : 8 ≤ p) (hpn : ¬ p ∣ n) (he : 0 < e) (ha : p^e ∣ (n-1).choose 7)
    (hx : p^e ∣ x) : p^e ∣ shiftMass n x := by
  let d := Nat.gcd ((n-1).choose 7) x
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left x (Nat.choose_pos (by omega : 7 ≤ n-1))).ne'
  have ht : p^e ∣ d := Nat.dvd_gcd ha hx
  have hm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p he.ne').trans ht, hd⟩
  exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hd).mp ht)).trans
    (dvd_prod_of_mem (fun q => q ^ d.factorization q) (mem_filter.mpr ⟨hm,h8,hpn⟩))

private theorem shifted_slot {n p e : ℕ} (hn : 9 ≤ n) (hp : p.Prime)
    (ha : p^e ∣ (n-1).choose 7) :
    ∃ t < 7, p^e ∣ n-1-t := by
  obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 7) (n-1) p
  have hc := Nat.choose_ne_zero (by omega : 7 ≤ n-1)
  have hle := ((hp.pow_dvd_iff_le_factorization hc).mp ha).trans
    (short_valuation (by omega : 7 < n-1) hp)
  exact ⟨t,ht,(pow_dvd_pow p hle).trans hd⟩

private theorem fixed_shifted_slot {n p e t r a : ℕ} (hn : 9 ≤ n)
    (ht : t < 7) (hd : p^e ∣ n-1-t) (hr : 7 ≤ p^r) (ha : (n-1) % p^r = a) :
    p^e ∣ n-1-a := by
  rcases le_total e r with h | h
  · rw [← ha]
    exact (pow_dvd_pow p h).trans (Nat.dvd_sub_mod _)
  have he : t % p^r = (n-1) % p^r := (Nat.modEq_iff_dvd' (by omega : t ≤ n-1)).mpr
    ((pow_dvd_pow p h).trans hd)
  rw [Nat.mod_eq_of_lt (ht.trans_le hr), ha] at he
  rwa [← he]

theorem shifted_gcd_dvd {n j k x : ℕ} (hn : 9 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h2 : n % 8 = 2) (h3 : n % 9 = 1) (h5 : n % 25 = 1) (h7 : 49 ∣ n)
    (he : n * (n-1).choose k = n.choose j * x) :
    Nat.gcd ((n-1).choose 7) ((n-1).choose k) ∣ (n-1)*(n-2)*shiftMass n x := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  by_cases he0 : e = 0
  · simp [he0]
  obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨t,ht,htd⟩ := shifted_slot hn hp ha
  have hpa := (dvd_pow_self p he0).trans ha
  by_cases h8 : 8 ≤ p
  · clear h2 h3 h5 h7
    have hpn : ¬ p ∣ n := by
      intro h
      have hsub := Nat.dvd_sub h ((dvd_pow_self p he0).trans htd)
      have := Nat.le_of_dvd (by omega) hsub
      omega
    have ha8 : p ∣ n.choose 8 := by
      have hm := Nat.add_one_mul_choose_eq (n-1) 7
      rw [show n-1+1 = n by omega] at hm
      have hmul : p ∣ n.choose 8 * 8 := hm ▸ dvd_mul_of_dvd_right hpa n
      exact (hp.dvd_mul.mp hmul).resolve_right (by
        intro h
        have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow (show p ∣ 2^3 from h))
        omega)
    have hc : p.Coprime (n.choose j) := hp.coprime_iff_not_dvd.mpr
      (fun h => hbad ⟨p,hp,h8,Nat.dvd_gcd ha8 h⟩)
    have hx : p^e ∣ x := (hc.pow_left e).dvd_of_dvd_mul_left
      (show p^e ∣ n.choose j * x from he ▸ dvd_mul_of_dvd_right hb n)
    exact dvd_mul_of_dvd_right (shiftMass_factor (by omega) hp h8 hpn
      (Nat.pos_of_ne_zero he0) ha hx) _
  apply dvd_mul_of_dvd_left
  have hc : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    clear h2 h3 h5 h7
    have := hp.two_le
    have := hp.eq_two_or_odd
    omega
  rcases hc with rfl | rfl | rfl | rfl
  · clear h3 h5 h7
    have h := fixed_shifted_slot (r:=3) (a:=1) hn ht htd (by decide)
      (show (n-1) % 8 = 1 by omega)
    exact dvd_mul_of_dvd_right (by simpa only [Nat.sub_sub] using h) _
  · clear h2 h5 h7
    have h := fixed_shifted_slot (r:=2) (a:=0) hn ht htd (by decide)
      (show (n-1) % 9 = 0 by omega)
    exact dvd_mul_of_dvd_left h _
  · clear h2 h3 h7
    have h := fixed_shifted_slot (r:=2) (a:=0) hn ht htd (by decide)
      (show (n-1) % 25 = 0 by omega)
    exact dvd_mul_of_dvd_left h _
  · clear h2 h3 h5
    have hr := (multiplied_position (by decide : 0 < 7) (by omega : 7 ≤ n-1)
      hp hp.ne_zero hpa).1
    rw [show 7*7 = 7^2 by rfl, Nat.factorization_pow_self hp] at hr
    change (n-1) % 49 < 7 at hr
    omega

private theorem shifted_growth {n k d : ℕ} (hn : 257 ≤ n) (hk : 7 < k) (hkn : k ≤ (n-1)/2)
    (hd : Nat.gcd ((n-1).choose 7) ((n-1).choose k) ∣ (n-1)*(n-2)*d)
    (hd0 : 0 < d) : n < 2^105 * d^11 := by
  have h := Seven.growth (by omega : 256 ≤ n-1) hk hkn
  have hu := h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd0) hd) _))
  have hpair : n * (n-2) ≤ (n-1)^2 := by
    have hn' : n = (n-2)+2 := by omega
    rw [show n-1 = n-2+1 by omega]
    calc
      _ = (n-2+2)*(n-2) := congrArg (fun y => y*(n-2)) hn'
      _ ≤ (n-2+1)^2 := by nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a:=((n-1)*(n-2))^11)
  calc
    _ = (n * (n-2)) * ((n-1)^11 * (n-2)^10) := by ring
    _ ≤ (n-1)^2 * ((n-1)^11 * (n-1)^10) :=
      Nat.mul_le_mul hpair (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = (n-1)^23 := by ring
    _ < _ := hu
    _ = _ := by ring

/-- Both factors grow, even after removing every prime of n and every prime below 8. -/
theorem row_shift_mass {n j : ℕ} (hn : 257 ≤ n) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h2 : n % 8 = 2) (h3 : n % 9 = 1) (h5 : n % 25 = 1) (h7 : 49 ∣ n) :
    n < 2^105 * (shiftMass n j)^11 ∧ n < 2^105 * (shiftMass n (n-j))^11 := by
  have shift (k x : ℕ) (hk : 7 < k) (hkn : k ≤ (n-1)/2)
      (he : n * (n-1).choose k = n.choose j * x) :
      n < 2^105 * (shiftMass n x)^11 := by
    have hd := shifted_gcd_dvd (by clear h2 h3 h5 h7; omega) hbad h2 h3 h5 h7 he
    clear h2 h3 h5 h7
    have hg := Nat.gcd_pos_of_pos_left x (Nat.choose_pos (by omega : 7 ≤ n-1))
    exact shifted_growth hn hk hkn hd
      (Nat.pos_of_dvd_of_pos (shiftMass_dvd (by omega)) hg)
  clear h2 h3 h5 h7
  have hleft := shift (j-1) j (by omega) (by omega) (by
    have he := Nat.add_one_mul_choose_eq (n-1) (j-1)
    rwa [show n-1+1 = n by omega, show j-1+1 = j by omega] at he)
  refine ⟨hleft, ?_⟩
  by_cases h : n = 2*j
  · rw [show n-j = j by omega]
    exact hleft
  apply shift j (n-j) (by omega) (by omega)
  have he := Nat.choose_mul_succ_eq (n-1) j
  rwa [show n-1+1 = n by omega, Nat.mul_comm ((n-1).choose j)] at he

end Erdos699.Peaks.Eight
