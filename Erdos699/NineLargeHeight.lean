module

public import Erdos699.NineLargeLevels
public import Erdos699.NinePowerBands
import all Erdos699.FourteenSound

/-!
# Larger initial range in column nine

The two forced lower exponents for 2 and 3 give a contradiction on
each interval using only one pair of prime powers. We also record the
four divisibilities that any counterexample above the cutoff would impose.
-/

@[expose] public section
namespace Erdos699
open Peaks Peaks.Nine Peaks.Slots Peaks.NineLarge

set_option exponentiation.threshold 1000000000

private theorem high_top {p a n t : ℕ} (hp : 0 < p) (ha : 2^a ≤ n)
    (h : t * 1000000 < a * low 9 1000000 n p) :
    2^t < top n 9 p := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
  calc
    _ = 2^(t*1000000) := (pow_mul _ _ _).symm
    _ < 2^(a * low 9 1000000 n p) := Nat.pow_lt_pow_right (by decide) h
    _ ≤ n ^ low 9 1000000 n p := by rw [pow_mul]; exact Nat.pow_le_pow_left ha _
    _ ≤ _ := low_pow _ _ _ hp

private theorem high_peak {n a p t : ℕ} (hp : 0 < p) (ha : 2^a ≤ n)
    (h : t * 1000000 < a * low 9 1000000 n p) : 2^t < NineCRT.peak n p := by
  apply (high_top hp ha h).trans_le
  apply Nat.pow_le_pow_right hp
  exact Finset.sup_le fun r hr =>
    Finset.le_sup (f := fun u => (n-u).factorization p)
      (Finset.range_mono (by decide : 9 ≤ 14) hr)

private theorem lift_pair {n t a b : ℕ} (hn : 14 ≤ n)
    (h2 : 650000 < (levels n).a) (h3 : 610000 < (levels n).b)
    (ha : 2^a ≤ n) (ht : t*1000000 < a*610001)
    (hc : FourteenCRT.pair t b 3 2 (exponent 3 t) t = true) :
    2^b ≤ n := by
  by_contra! hb
  have h {p : ℕ} (hp : 0 < p) (hl : 610001 ≤ low 9 1000000 n p) :
      2^t < NineCRT.peak n p :=
    high_peak hp ha (ht.trans_le (Nat.mul_le_mul_left a hl))
  rcases FourteenCRT.pair_sound hn hb hc with h3' | h2'
  · exact (h (by decide : 0 < 3) h3).not_ge h3'
  · exact (h (by decide : 0 < 2) (le_trans (by decide : 610001 ≤ 650001) h2)).not_ge h2'

theorem nine_large_height {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    2^475000000 ≤ n := by
  have hn : 14 ≤ n := by omega
  obtain ⟨h2,h3,_⟩ := Portfolio.large_levels hij hj hbad
  have h100 := (nine_restrictions hij hj hbad).1
  have h121 := lift_pair hn h2 h3 h100 (by decide) pair_100_121
  have h147 := lift_pair hn h2 h3 h121 (by decide) pair_121_147
  have h179 := lift_pair hn h2 h3 h147 (by decide) pair_147_179
  have h218 := lift_pair hn h2 h3 h179 (by decide) pair_179_218
  have h265 := lift_pair hn h2 h3 h218 (by decide) pair_218_265
  have h323 := lift_pair hn h2 h3 h265 (by decide) pair_265_323
  have h393 := lift_pair hn h2 h3 h323 (by decide) pair_323_393
  have h475 := lift_pair hn h2 h3 h393 (by decide) pair_393_475
  exact h475

theorem nine_extended {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) (hn : n < 2^475000000) :
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j) := by
  by_contra hbad
  exact hn.not_ge (nine_large_height hij hj hbad)

private theorem forced_dvd {n p b c d k e : ℕ} (hp : 1 < p)
    (hn : 2^475000000 ≤ n) (h : b < low 9 1000000 n p)
    (hc : p^c ≤ 2^d) (ht : d*k*1000000 < 475000000*(b+1))
    (he : e = c*k) : p^e ∣ top n 9 p := by
  subst e
  have hu : p^(c*k) < top n 9 p := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left hc k).trans_lt
    rw [← pow_mul]
    exact high_top (by omega) hn (ht.trans_le (Nat.mul_le_mul_left _ h))
  exact pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right hp).mp hu).le

/-- Divisibilities at any choice of maximizing positions. -/
theorem nine_large_divisors_at {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    2^300000000 ∣ n ∧ 3^180000000 ∣ n-pos 3 ∧
      5^100000000 ∣ n-pos 5 ∧ 7^100000000 ∣ n-pos 7 := by
  have hq := Portfolio.mem_remaining3 hij hj ht hd hbad (nine_restrictions hij hj hbad)
  have hz : pos 2 = 0 :=
    (show ∀ q ∈ Portfolio.remaining3, q.a = 0 from by decide +kernel) _ hq
  have hn := nine_large_height hij hj hbad
  obtain ⟨h2,h3,h5,h7⟩ := Portfolio.large_levels hij hj hbad
  refine ⟨?_,?_,?_,?_⟩
  · have hd2 := hd 2
    rw [hz,Nat.sub_zero] at hd2
    exact (forced_dvd (e:=300000000) (k:=300000000) (by decide : 1 < 2) hn h2
      (by decide : 2^1 ≤ 2^1) (by decide) (by decide)).trans hd2
  · exact (forced_dvd (e:=180000000) (k:=36000000) (by decide : 1 < 3) hn h3
      (by decide : 3^5 ≤ 2^8) (by decide) (by decide)).trans (hd 3)
  · exact (forced_dvd (e:=100000000) (k:=20000000) (by decide : 1 < 5) hn h5
      (by decide : 5^5 ≤ 2^12) (by decide) (by decide)).trans (hd 5)
  · exact (forced_dvd (e:=100000000) (k:=12500000) (by decide : 1 < 7) hn h7
      (by decide : 7^8 ≤ 2^23) (by decide) (by decide)).trans (hd 7)

end Erdos699
