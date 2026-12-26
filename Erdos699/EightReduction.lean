module

public import Erdos699.EightRefined
public import Erdos699.EightAP
public import Erdos699.EightAPRows8
public import Erdos699.EightAPRows49

/-!
# Necessary conditions for an exceptional eighth column

These restrictions are all consequences of a failure of the original
statement. They do not exclude all rows in the infinite range.
-/

@[expose] public section
namespace Erdos699
open Peaks Peaks.Slots Peaks.Eight

set_option exponentiation.threshold 1000000000

def eightPosition (n p : ℕ) : ℕ := n % top n 8 p

structure EightRestrictions (n j : ℕ) : Prop where
  height : 2^100000000 ≤ n
  gcd_bound : n^168 ≤ 2^1905 * (Nat.gcd (n.choose 8) (n.choose j))^68
  seven : n % 49 < 7
  outer : 9 < j → ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ n-8 ∧ p ∣ n.choose j
  zero : ∃ p ∈ indices 8, eightPosition n p = 0
  one : ∃ p ∈ indices 8, eightPosition n p = 1
  at_least_three : 3 ≤ (previous (eightPosition n)).card
  order : Nine.Quad.pack (eightPosition n) ∈ Eight.orders
  refined_order : Nine.Quad.pack (eightPosition n) ∈ Eight.refined
  progression_two : eightPosition n 3 + eightPosition n 7 = 2 * eightPosition n 2 →
    eightPosition n 3 ≠ eightPosition n 7 →
    let L := Nine.low 8 1000000 n
    min (L 2) 609442 + min (L 3) 612217 + min (L 7) 542193 < 1763210
  progression_seven : eightPosition n 5 + eightPosition n 2 = 2 * eightPosition n 7 →
    eightPosition n 5 ≠ eightPosition n 2 →
    let L := Nine.low 8 1000000 n
    min (L 7) 637230 + min (L 5) 638310 + min (L 2) 412358 < 1687772
  factors : ∀ p ∈ indices 8,
    n^Eight.threshold p < (p^(Nat.gcd (n.choose 8) (n.choose j)).factorization p)^1000000
  digits : ∀ p ∈ indices 8, ∀ a ≤ depth n 8 p,
    (p^(depth n 8 p-a))^1000000 ≤ n^Eight.threshold p →
    eightPosition n p < j % p^a ∧ eightPosition n p < (n-j) % p^a

theorem eight_restrictions {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    EightRestrictions n j := by
  have ht (p : ℕ) : eightPosition n p < 8 := by
    obtain ⟨s,hs,h⟩ := locate (by decide : 1 ≤ 8) n p
    have he : eightPosition n p = s % top n 8 p :=
      ((Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr h).symm
    exact he.trans_lt ((Nat.mod_le _ _).trans_lt hs)
  have hd (p : ℕ) : top n 8 p ∣ n - eightPosition n p := Nat.dvd_sub_mod n
  exact ⟨large hij hj hbad, P80.bound hij hj, (row_mod49 hij hj hbad).1,
    fun h => outer_factor h hj hbad, zero_occupied hij hj hbad ht hd,
    one_occupied hij hj hbad ht hd, three_previous hij hj hbad ht hd,
    orders_cover hij hj hbad ht hd, refined_cover hij hj hbad ht hd,
    AP.row8_0_bound (large hij hj hbad) (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7),
    AP.row49_1_bound (large hij hj hbad) (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2),
    fun _ hp => force_part hij hj hbad hp, fun _ hp _ ha hs => carry_block hij hj hbad hp ha hs⟩

theorem column_eight_iff :
    (∀ n j : ℕ, 8 < j → j ≤ n/2 →
      ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) ↔
    (∀ n j : ℕ, 8 < j → j ≤ n/2 → EightRestrictions n j →
      ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) := by
  refine ⟨fun h n j hij hj _ => h n j hij hj, ?_⟩
  intro h n j hij hj
  by_contra hbad
  exact hbad (h n j hij hj (eight_restrictions hij hj hbad))

end Erdos699
