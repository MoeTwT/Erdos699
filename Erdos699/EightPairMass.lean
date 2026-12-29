module

public import Erdos699.EightTwelveFactors
import all Erdos699.EightKrawtchoukSize
import all Erdos699.EightUnoccupied

/-!
# Large prime powers over pairs of grid points

Each pair of prime powers divides a nonzero determinant of size at most
14 n, or divides a single row entry. All large powers together exceed
the cost of any five such determinants.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PairMass
open Finset Slots

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

def primes (n : ℕ) : Finset ℕ := (n.choose 8).primeFactors.filter fun p => 8 ≤ p

theorem mem {n p : ℕ} (hp : p ∈ primes n) : p.Prime ∧ 8 ≤ p ∧ p ∣ n.choose 8 :=
  ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2,
    Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩

private theorem scale {a n : ℕ} (ha : 0 < a) (hn : a^100000000 ≤ n) :
    (a^44)^1000000 ≤ n := by
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right ha (by decide : 44*1000000 ≤ 100000000)).trans hn

private theorem gap {n c T : ℕ} (hn : 1 < n) (hc : c^1000000 ≤ n)
    (hu : T^1000000 ≤ n^2928088) (hl : n^8 ≤ c*T*n^5) : False := by
  have hf := Nat.pow_le_pow_left hl 1000000
  rw [mul_pow, mul_pow] at hf
  have hle := hf.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hu))
  rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add] at hle
  exact (Nat.pow_lt_pow_right hn (by decide : 2928088+1+5*1000000 < 8*1000000)).not_ge hle

theorem high {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (16*n)^5 < ∏ p ∈ primes n, top n 8 p := by
  let T := ∏ p ∈ primes n, top n 8 p
  have hT : 0 < T := prod_pos fun p hp => pow_pos (mem hp).1.pos _
  have hc : n.choose 8 ∣ mass n 8 * T := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hd
    have he := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero (by omega : 8 ≤ n))).mp hd
    have htop : p^e ∣ top n 8 p := pow_dvd_pow _ (he.trans (short_valuation (by omega) hp))
    by_cases he0 : e = 0
    · simp [he0]
    rcases lt_or_ge p 8 with h|h
    · exact dvd_mul_of_dvd_left (htop.trans (top_dvd_mass (mem_filter.mpr ⟨mem_range.mpr h,hp⟩))) _
    have hm : p ∈ primes n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,(dvd_pow_self p he0).trans hd,Nat.choose_ne_zero (by omega)⟩,h⟩
    exact dvd_mul_of_dvd_right (htop.trans (dvd_prod_of_mem (top n 8) hm)) _
  have h8 : n^8 ≤ 2^24 * n.choose 8 := calc
    _ ≤ (2*(n+1-8))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2^8 * (8:ℕ).factorial) * n.choose 8 := by
      rw [mul_pow, mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n 8)
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hn14 : 14 ≤ n := by omega
  have hn2 : 1 < n := by omega
  have hn := large hij hj hbad
  have hu := Krawtchouk.peak_total hn hn14
  have hpow := scale (by decide : 0 < 2) hn
  by_contra! h
  have hl : n^8 ≤ 2^44 * mass n 8 * n^5 := by
    apply (h8.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos (mass_pos n 8) hT) hc))).trans
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)).trans_eq
    rw [mul_pow, show (2:ℕ)^44 = 2^24 * 16^5 by decide]
    exact (show ∀ a b c d : ℕ, a*(b*(c*d)) = a*c*b*d by intros; ring) _ _ _ _
  exact gap hn2 hpow hu hl

theorem point {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ primes n) :
    n%p < 8 ∧ j%p + (n-j)%p = n%p ∧ top n 8 p ∣ n-n%p ∧
      top n 8 p ∣ j-j%p ∧ top n 8 p ∣ n-j-(n-j)%p := by
  obtain ⟨hp,h8,hd⟩ := mem hp
  have he : 0 < depth n 8 p :=
    ((hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero (by omega : 8 ≤ n))).mp hd).trans
      (short_valuation (by omega) hp)
  let Q := top n 8 p
  have hpq : p ∣ Q := dvd_pow_self p he.ne'
  obtain ⟨t,ht,hdt⟩ := locate (by decide : 1 ≤ 8) n p
  have hqt : t < Q := lt_of_lt_of_le (by omega) (Nat.le_self_pow he.ne' p)
  have hr : n % Q = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hdt).symm (Nat.mod_eq_of_lt hqt)
  have hjt : j % Q ≤ t := by
    by_contra! h
    exact hbad ⟨p,hp,h8,Nat.dvd_gcd hd (E699B3.dvd_choose_of_digit hp (by omega) he (hr.trans_lt h))⟩
  have hk : t-j%Q ≡ n-j [MOD Q] := by
    apply Nat.ModEq.add_left_cancel (Nat.mod_modEq j Q)
    rw [Nat.add_sub_of_le hjt, Nat.add_sub_of_le (by omega : j ≤ n)]
    exact (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hdt
  have hkp : (n-j)%Q = t-j%Q := Eq.trans hk.symm (Nat.mod_eq_of_lt (by omega))
  have hqp (x : ℕ) (h : x%Q ≤ t) : x%p = x%Q := by
    rw [← Nat.mod_mod_of_dvd x hpq, Nat.mod_eq_of_lt (by omega : x%Q < p)]
  rw [hqp n hr.le, hqp j hjt, hqp (n-j) (by omega)]
  exact ⟨by omega, by omega, Nat.dvd_sub_mod _, Nat.dvd_sub_mod _, Nat.dvd_sub_mod _⟩

private theorem separated {n j s t u v : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hs : s ≤ t) (hu : u < 8) (hne : t ≠ u) :
    (n-t)*(j-v) ≠ (n-u)*(j-s) := by
  intro he
  let g := Nat.gcd (n-t) (j-s)
  let b := (n-t)/g
  let a := (j-s)/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hb : b*g = n-t := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ha : a*g = j-s := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : b.Coprime a := Nat.coprime_div_gcd_div_gcd hg
  have hbu : b ∣ n-u := by
    apply hc.dvd_of_dvd_mul_right
    have h : (n-u)*a = b*(j-v) := by
      apply Nat.eq_of_mul_eq_mul_right hg
      rw [Nat.mul_assoc, ha, Nat.mul_right_comm b, hb, he]
    rw [h]
    exact dvd_mul_right _ _
  have hbt : b ∣ n-t := by rw [← hb]; exact dvd_mul_right _ _
  have hbd : b ∣ Nat.dist (n-t) (n-u) :=
    dvd_add (Nat.dvd_sub hbt hbu) (Nat.dvd_sub hbu hbt)
  have hb7 := Nat.le_of_dvd (by unfold Nat.dist; omega : 0 < Nat.dist (n-t) (n-u)) hbd
  have hb0 : 0 < b := Nat.pos_of_mul_pos_right (by rw [hb]; omega : 0 < b*g)
  have hb420 : b ∣ 420 :=
    (show ∀ k ∈ range 8, 0 < k → k ∣ 420 by decide +kernel) b
      (mem_range.mpr (by unfold Nat.dist at hb7; omega)) hb0
  apply unoccupied_gap hij hj hbad ht hs
  change n-t ∣ 420*g
  rw [← hb]
  exact Nat.mul_dvd_mul hb420 (dvd_refl g)

private theorem spread {n j t v : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (ht : t < 8) (hv : v < 8) :
    n*j ≤ (n-t)*(j-v) + 14*n := by
  have h1 : n*j = (n-t)*j + t*j := by rw [← Nat.add_mul]; simp [show t ≤ n by omega]
  have h2 : (n-t)*j = (n-t)*(j-v) + (n-t)*v := by
    rw [← Nat.mul_add]; simp [show v ≤ j by omega]
  have h3 := Nat.mul_le_mul (by omega : t ≤ 7) (by omega : j ≤ n)
  have h4 := Nat.mul_le_mul (Nat.sub_le n t) (by omega : v ≤ 7)
  rw [Nat.mul_comm n 7] at h4
  omega

theorem pair {n j p q : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ primes n) (hq : q ∈ primes n) (hne : p ≠ q) :
    top n 8 p * top n 8 q ≤ 16*n := by
  have hc : (top n 8 p).Coprime (top n 8 q) :=
    ((Nat.coprime_primes (mem hp).1 (mem hq).1).mpr hne).pow _ _
  obtain ⟨ht,hs,hpt,hps,_⟩ := point hij hj hbad hp
  obtain ⟨hu,hv,hqu,hqv,_⟩ := point hij hj hbad hq
  by_cases he : n%p = n%q
  · rw [he] at hpt
    exact (Nat.le_of_dvd (by omega : 0 < n-n%q) (hc.mul_dvd_of_dvd_of_dvd hpt hqu)).trans (by omega)
  let A := (n-n%p)*(j-j%q)
  let B := (n-n%q)*(j-j%p)
  have hd : top n 8 p * top n 8 q ∣ Nat.dist A B := by
    have ha := hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hpt (j-j%q))
      (dvd_mul_of_dvd_right hqv (n-n%p))
    have hb := hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hps (n-n%q))
      (dvd_mul_of_dvd_left hqu (j-j%p))
    exact dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)
  have hne' : A ≠ B := separated hij hj hbad ht (by omega) hu he
  have ha : A ≤ n*j := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hb : B ≤ n*j := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have ha' : n*j ≤ A + 14*n := spread hij hj ht (by omega)
  have hb' : n*j ≤ B + 14*n := spread hij hj hu (by omega)
  apply (Nat.le_of_dvd (by unfold Nat.dist; omega : 0 < Nat.dist A B) hd).trans
  unfold Nat.dist
  omega

end Erdos699.Peaks.Eight.PairMass
