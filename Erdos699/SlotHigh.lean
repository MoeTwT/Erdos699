module

public import Erdos699.SlotGraph12
public import Erdos699.SlotGraph15
public import Erdos699.SlotBulk

/-!
# Using the smallest available saving in the position-sensitive tree
-/

@[expose] public section
namespace Erdos699.Peaks.Slots
open Finset

set_option exponentiation.threshold 2000000

private theorem recover {n i p : ℕ} (hn : 1 < n) (hp : p.Prime) :
    n ^ level n i p ≤ n * top n i p ^ 1200 := by
  by_cases h : level n i p = 0
  · have ht : 0 < top n i p := pow_pos hp.pos _
    rw [h, pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : n^(level n i p-1) < top n i p ^ 1200 :=
    Nat.pow_lt_of_lt_clog (Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide))
  calc
    _ = n * n^(level n i p-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ he.le

private theorem overlap {n i p q : ℕ} (hn : 1 < n) (hp : p.Prime) (hq : q.Prime)
    (h : top n i p * top n i q ≤ n) : level n i p + level n i q ≤ 1202 := by
  apply (Nat.pow_le_pow_iff_right hn).mp
  calc
    _ = n ^ level n i p * n ^ level n i q := pow_add _ _ _
    _ ≤ (n * top n i p ^ 1200) * (n * top n i q ^ 1200) :=
      Nat.mul_le_mul (recover hn hp) (recover hn hq)
    _ = (top n i p * top n i q)^1200 * n^2 := by rw [mul_pow, sq]; ac_rfl
    _ ≤ n^1200 * n^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [← pow_add]

private theorem retain {n i K m D : ℕ} (hn : 1 < n) (hin : i ≤ n) (hi : 1 ≤ i)
    (hcard : i-K < (indices i).card) (h : budget n i m D) :
    ∃ b : ℕ, b ∣ mass n i ∧ b ∣ rising n i K * K.factorial ∧
      n ^ (m*(∑ r ∈ indices i, level n i r)+20) ≤ n * (n^D*b)^1200 := by
  rcases positions hin hi hcard with ⟨p,hp,hz⟩ | ⟨p,hp,q,hq,hne,ho⟩
  · refine ⟨top n i p, top_dvd_mass hp, hz, ?_⟩
    calc
      _ ≤ n^(D*1200 + level n i p) := Nat.pow_le_pow_right (by omega) (h p hp).1
      _ = n^(D*1200) * n ^ level n i p := pow_add _ _ _
      _ ≤ n^(D*1200) * (n * top n i p ^ 1200) :=
        Nat.mul_le_mul_left _ (recover hn (mem_filter.mp hp).2)
      _ = _ := by rw [mul_pow, ← pow_mul]; ac_rfl
  · refine ⟨1, one_dvd _, one_dvd _, ?_⟩
    have hc := overlap hn (mem_filter.mp hp).2 (mem_filter.mp hq).2 ho
    rw [mul_one, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (((h p hp).2 q hq hne hc).trans (Nat.le_succ _))

theorem high {n i j K m A D : ℕ} (hij : i < j) (hj : j ≤ n/2) (hi : 1 ≤ i)
    (hK : K < i) (hm : m+i ≤ 3*K+1) (hA : 2*A = K*(K+1))
    (hD : D+3*A = i*m) (hcost : (2^i * i.factorial)^m * K.factorial ≤ 2^1000)
    (hcard : i-K < (indices i).card) (hn : 2^147456 ≤ n) (h : budget n i m D) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hn1 : 1 < n := lt_of_lt_of_le (by decide +kernel) hn
  obtain ⟨b,hb,hz,hl⟩ := retain hn1 (by omega) hi hcard h
  by_contra hbad
  have hmain := comparison hij hj hK hm hA hD hcost hb hz hbad
  let S := ∑ p ∈ indices i, level n i p
  have hw : mass n i ^ 1200 ≤ n ^ S := by
    unfold mass S
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _ => Nat.le_pow_clog hn1 _)
  have hc : (2^1000)^1200 ≤ n^10 := (show (2^1000)^1200 ≤ (2^147456)^10 by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)).trans (Nat.pow_le_pow_left hn _)
  have hu : (n^D*b)^1200 ≤ n^(m*S+10) := by
    calc
      _ ≤ (2^1000 * mass n i ^ m)^1200 := Nat.pow_le_pow_left hmain _
      _ = (mass n i ^ 1200)^m * (2^1000)^1200 := by
        rw [mul_pow, ← pow_mul (mass n i), ← pow_mul (mass n i), Nat.mul_comm m, Nat.mul_comm]
      _ ≤ (n^S)^m * n^10 := Nat.mul_le_mul (Nat.pow_le_pow_left hw _) hc
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm S]
  have hh := hl.trans (Nat.mul_le_mul_left n hu)
  rw [← pow_succ'] at hh
  exact (not_lt_of_ge hh) (Nat.pow_lt_pow_right hn1 (by unfold S; omega))

theorem high_columns {n i j : ℕ} (hi : i = 12 ∨ i = 15) (hij : i < j) (hj : j ≤ n/2)
    (hn : 2^147456 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  rcases hi with rfl | rfl
  · exact high (K := 8) (A := 36) hij hj (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hn (budget12 hn)
  · exact high (K := 10) (A := 55) hij hj (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hn (budget15 hn)

end Erdos699.Peaks.Slots
