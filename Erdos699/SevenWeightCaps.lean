module

public import Erdos699.SevenCaps
import all Erdos699.SevenPositions

/-!
# Two weighted estimates for the last triples of total position five

One extra asymmetric bound for the pair (2,5) suffices along with the
preceding ramp estimates. Both inequalities allow any permutation of the
three prime bases.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset

set_option exponentiation.threshold 1000000

private def second25 : Slots.Row :=
  ⟨2, 5, 7, 3, 128, 125, 3, 128, 125, 5, 13, 24, 4551520, 26129458488,
    10133900262067950626021001810718342899513392738938684958337428800, 160, 1, 1146, 4, 708, 3⟩

set_option maxRecDepth 10000 in
private theorem second {n : ℕ} (hn : 2^524288 ≤ n) :
    Ten.level n 7 2 ≤ 2300 ∨ Ten.level n 7 5 ≤ 1422 := by
  have hn1 : 1 < n := lt_of_lt_of_le (by decide +kernel) hn
  have hr : 2^147456 ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 147456 ≤ 524288)).trans hn
  have h : Slots.level n 7 2 ≤ 1150 ∨ Slots.level n 7 5 ≤ 711 :=
    Slots.edge_sound (by decide : 7 ≤ 34) hr second25 (by decide +kernel)
  have h2 := twice (p := 2) hn1
  have h5 := twice (p := 5) hn1
  omega

def all_orders (a b c x y z T : ℕ) : Prop :=
  x*a+y*b+z*c ≤ T ∧ x*a+y*c+z*b ≤ T ∧
  x*b+y*a+z*c ≤ T ∧ x*b+y*c+z*a ≤ T ∧
  x*c+y*a+z*b ≤ T ∧ x*c+y*b+z*a ≤ T

set_option maxHeartbeats 7000000 in
theorem weight_caps {n : ℕ} (hn : 2^524288 ≤ n) :
    all_orders (Ten.level n 7 2) (Ten.level n 7 3) (Ten.level n 7 5) 116 104 58 544364 ∧
    all_orders (Ten.level n 7 2) (Ten.level n 7 3) (Ten.level n 7 5) 24 16 12 102536 := by
  have hn7 : 7 ≤ n := le_trans (by decide +kernel) hn
  have h2 := Ten.level_max (by decide : 1 ≤ 7) hn7 2
  have h3 := Ten.level_max (by decide : 1 ≤ 7) hn7 3
  have h5 := Ten.level_max (by decide : 1 ≤ 7) hn7 5
  have e0 := cap0 hn
  have e1 := cap1 hn
  have e2 := cap2 hn
  have e3 := cap3 hn
  have e6 := cap6 hn
  have e19 := cap19 hn
  have e20 := cap20 hn
  have e21 := cap21 hn
  have ex := extra hn
  have ey := second hn
  clear hn hn7
  unfold all_orders
  omega

private theorem at_power {n p d : ℕ} {pos : ℕ → ℕ} (hn : 7 ≤ n)
    (hd : ∀ p, top n 7 p ∣ n-pos p) (hp : p.Prime) (hr : n % p^d < 7) :
    p^d ∣ n-pos p := by
  have he : d ≤ depth n 7 p := by
    have hl := (hp.pow_dvd_iff_le_factorization (by omega : n-n%p^d ≠ 0)).mp (Nat.dvd_sub_mod n)
    exact hl.trans (le_sup (f := fun u => (n-u).factorization p) (mem_range.mpr hr))
  exact (pow_dvd_pow p he).trans (hd p)

theorem residue_023 {n : ℕ} {pos : ℕ → ℕ} (hn : 7 ≤ n)
    (hd : ∀ p, top n 7 p ∣ n-pos p) (ht : pos 5 = 2 ∨ pos 5 = 3 ∨ pos 2 = 2 ∨ pos 2 = 3) :
    n % 5 = 2 ∨ n % 5 = 3 ∨ n % 8 = 2 ∨ n % 4 = 3 := by
  have h5 : 5 ∣ n-pos 5 :=
    at_power (d := 1) hn hd (by decide : Nat.Prime 5) (by norm_num; omega)
  have h2 : 4 ∣ n-pos 2 :=
    at_power (d := 2) hn hd Nat.prime_two (by norm_num; omega)
  rcases ht with h | h | h | h
  · omega
  · omega
  · have h8 : 8 ∣ n-pos 2 := at_power (d := 3) hn hd Nat.prime_two (by norm_num; omega)
    omega
  · omega

end Erdos699.Seven
