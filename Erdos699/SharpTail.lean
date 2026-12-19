module

public import Erdos699.SharpBound
public import Erdos699.Peaks

/-!
# Combining seven asymmetric prime-pair bounds

Each edge bounds at least one of two ceiling logarithms. The costs
for the two endpoints may differ. All exponent comparisons, including
rounding and the initial constants, are integer inequalities.
-/

@[expose] public section
namespace Erdos699.Peaks.Sharp
open Finset

private def level (n p : ℕ) := Nat.clog n (peak n p ^ 3000)

set_option exponentiation.threshold 100000 in
private theorem level_max {n : ℕ} (hn : 34 ≤ n) (p : ℕ) : level n p ≤ 3000 :=
  Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (peak_le hn p) _)

set_option exponentiation.threshold 100000 in
private theorem level_bound {H R n p a b : ℕ} (hn : 2^32768 ≤ n)
    (hR : R^24000 ≤ H^a) (hc : R^33000 ≤ (2^32768)^b)
    (h : peak n p ≤ R^(8*Nat.log H n+11)) : level n p ≤ a+b := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ (R^(8*Nat.log H n+11))^3000 := Nat.pow_le_pow_left h _
    _ = (R^24000)^(Nat.log H n) * R^33000 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ (H^a)^(Nat.log H n) * (2^32768)^b := Nat.mul_le_mul (Nat.pow_le_pow_left hR _) hc
    _ = (H^(Nat.log H n))^a * (2^32768)^b := by
      rw [← pow_mul H a, Nat.mul_comm a, pow_mul H (Nat.log H n) a]
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_log_le_self H hn0.ne') _)
        (Nat.pow_le_pow_left hn _)

set_option exponentiation.threshold 100000 in
private theorem edge {n A B p q u v P Q H a b c d : ℕ} (hn : 2^32768 ≤ n)
    (h : Pade.Sharp.seed A B P Q H) (hH : H^80 ≤ 2^32768)
    (hp : 0 < p) (hq : 0 < q) (hP : p^u = P) (hQ : q^v = Q)
    (hpa : P^24000 ≤ H^a) (hpb : P^33000 ≤ (2^32768)^b)
    (hqc : Q^24000 ≤ H^c) (hqd : Q^33000 ≤ (2^32768)^d) :
    level n p ≤ a+b ∨ level n q ≤ c+d := by
  have hn' : 34 ≤ n := le_trans (by decide +kernel) hn
  by_contra! he
  let N := 8*Nat.log H n+11
  have hpx : P^N < peak n p := lt_of_not_ge (fun h' =>
    (not_lt_of_ge (level_bound hn hpa hpb h')) he.1)
  have hqy : Q^N < peak n q := lt_of_not_ge (fun h' =>
    (not_lt_of_ge (level_bound hn hqc hqd h')) he.2)
  have hd1 : P^N ∣ peak n p := by
    rw [← hP, ← pow_mul]
    exact forced hp (by rw [pow_mul, hP]; exact Nat.le_mul_of_pos_right _ hp) hpx
  have hd2 : Q^N ∣ peak n q := by
    rw [← hQ, ← pow_mul]
    exact forced hq (by rw [pow_mul, hQ]; exact Nat.le_mul_of_pos_right _ hq) hqy
  obtain ⟨r,hr,h1⟩ := witness n p
  obtain ⟨s,hs,h2⟩ := witness n q
  exact Pade.Sharp.not_both h (hH.trans hn) (by omega : 0 < n-s) (Nat.sub_le n s)
    (by omega : n-r ≤ n-s+33) (by omega) (hd1.trans h1) (hd2.trans h2)

set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 100000 in
private theorem seven {n : ℕ} (hn : 2^32768 ≤ n) :
    ∑ p ∈ indices 23, level n p ≤ 21994 := by
  have hn' : 34 ≤ n := le_trans (by decide +kernel) hn
  have hm := level_max hn'
  have e0 : level n 2 ≤ 2771 ∨ level n 7 ≤ 2592 := by
    apply edge (A := 8) (B := 7) (u := 3) (v := 1) (P := 8) (Q := 7)
      (H := 68246506) (a := 2767) (b := 4) (c := 2589) (d := 3) hn <;> decide +kernel
  have e1 : level n 17 ≤ 2463 ∨ level n 2 ≤ 2411 := by
    apply edge (A := 17) (B := 16) (u := 1) (v := 4) (P := 17) (Q := 16)
      (H := 1036792163158) (a := 2458) (b := 5) (c := 2406) (d := 5) hn <;> decide +kernel
  have e2 : level n 3 ≤ 2428 ∨ level n 11 ≤ 2120 := by
    apply edge (A := 243) (B := 242) (u := 5) (v := 2) (P := 243) (Q := 121)
      (H := 463067408847201712621056) (a := 2420) (b := 8) (c := 2113) (d := 7) hn <;> decide +kernel
  have e3 : level n 3 ≤ 2315 ∨ level n 11 ≤ 2526 := by
    apply edge (A := 243) (B := 242) (u := 4) (v := 2) (P := 81) (Q := 121)
      (H := 70578785070446839296) (a := 2308) (b := 7) (c := 2519) (d := 7) hn <;> decide +kernel
  have e4 : level n 5 ≤ 2188 ∨ level n 7 ≤ 2646 := by
    apply edge (A := 50) (B := 49) (u := 2) (v := 2) (P := 25) (Q := 49)
      (H := 2345010822198583) (a := 2183) (b := 5) (c := 2640) (d := 6) hn <;> decide +kernel
  have e5 : level n 13 ≤ 2252 ∨ level n 5 ≤ 2826 := by
    apply edge (A := 26) (B := 25) (u := 1) (v := 2) (P := 13) (Q := 25)
      (H := 787244535964) (a := 2248) (b := 4) (c := 2821) (d := 5) hn <;> decide +kernel
  have e6 : level n 7 ≤ 1848 ∨ level n 19 ≤ 2796 := by
    apply edge (A := 6860) (B := 6859) (u := 3) (v := 3) (P := 343) (Q := 6859)
      (H := 1224839206436085116928709158010911) (a := 1839) (b := 9) (c := 2783) (d := 13) hn <;> decide +kernel
  have he : indices 23 = {2,3,5,7,11,13,17,19} := by decide +kernel
  rw [he]
  norm_num
  have h2 := hm 2
  have h3 := hm 3
  have h5 := hm 5
  have h7 := hm 7
  have h11 := hm 11
  have h13 := hm 13
  have h17 := hm 17
  have h19 := hm 19
  omega

set_option exponentiation.threshold 100000 in
theorem tail {n i : ℕ} (hi : 23 ≤ i) (hn : 2^32768 ≤ n) :
    (1600 * total n i)^3 ≤ n ^ (3*(indices i).card - 2) := by
  have hn' : 34 ≤ n := le_trans (by decide +kernel) hn
  have hs : indices 23 ⊆ indices i := Finset.filter_subset_filter _ (Finset.range_mono hi)
  have hcard : (indices 23).card = 8 := by decide +kernel
  have h8 : 8 ≤ (indices i).card := hcard ▸ card_le_card hs
  have hu : ∑ p ∈ indices i, level n p ≤ 3000*(indices i).card - 2006 := by
    have h := sum_le_sum (s := indices i \ indices 23) (fun p _ => level_max hn' p)
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset hs, hcard] at h
    rw [← sum_sdiff hs]
    have ht := seven hn
    omega
  have hw : total n i ^ 3000 ≤ n ^ (3000*(indices i).card - 2006) := by
    unfold total
    rw [← prod_pow]
    calc
      _ ≤ ∏ p ∈ indices i, n ^ level n p := prod_le_prod (fun p _ =>
        Nat.le_pow_clog (by omega : 1 < n) _)
      _ = n ^ ∑ p ∈ indices i, level n p := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hu
  have hc : 1600^3000 ≤ n^2 := le_trans (by decide +kernel) (Nat.pow_le_pow_left hn _)
  apply (Nat.pow_le_pow_iff_left (by decide : (1000 : ℕ) ≠ 0)).mp
  rw [← pow_mul, show 3*1000=3000 by decide, mul_pow, ← pow_mul]
  exact (Nat.mul_le_mul hc hw).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))

end Erdos699.Peaks.Sharp
