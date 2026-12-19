module

public import Erdos699.UnequalTriangle
public import Erdos699.TenGraph
public import Erdos699.TenMiddle
public import Erdos699.SlotGraph15
public import Erdos699.SlotMiddle

/-!
# Prime-power product bounds at the edge of the row

The prime sets for 8 and 9 agree with that for 10. Likewise 14 and
15 have the same prime set. Thus the existing certificates can be
applied to a larger set of numerator terms, even in a smaller column.
-/

@[expose] public section
namespace Erdos699.Edge
open Finset Peaks

set_option exponentiation.threshold 1000000

theorem gcd_le_wide {n i j d : ℕ} (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hi : i ≤ d) (he : indices i = indices d) :
    Nat.gcd (n.choose i) (n.choose j) ≤ Slots.mass n d := by
  apply (gcd_le_mass hij hj hbad).trans
  unfold Slots.mass
  rw [← he]
  apply prod_le_prod
  intro p hp
  apply Nat.pow_le_pow_right (mem_filter.mp hp).2.pos
  exact Finset.sup_le (fun t ht =>
    le_sup (f := fun r => (n-r).factorization p) (range_mono hi ht))

private theorem levelTen {a b c d : ℕ} (h : Ten.safe a b c d) :
    a+b+c+d ≤ 7540 := by
  have h0 := h.1
  unfold Ten.reward at h0
  have pair (x y : ℕ) : 2*min x y ≤ x+y := by omega
  have := pair a b
  have := pair a c
  have := pair a d
  have := pair b c
  have := pair b d
  have := pair c d
  omega

theorem upperTen {n i j : ℕ} (hij : i < j) (hj : j ≤ n/2) (hi : i = 8 ∨ i = 9)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hn : 2^524288 ≤ n) : Nat.gcd (n.choose i) (n.choose j)^2400 ≤ n^7540 := by
  have he : indices i = indices 10 := by rcases hi with rfl | rfl <;> decide +kernel
  have hs : (∑ p ∈ indices 10, Ten.level n 10 p) ≤ 7540 := by
    rw [show indices 10 = {2,3,5,7} by decide +kernel]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,5,7} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5,7} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)), Finset.sum_singleton, ← add_assoc]
    exact levelTen (Ten.caps hn)
  apply (Nat.pow_le_pow_left (gcd_le_wide hij hj hbad (by omega) he) _).trans
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) hs)
  unfold Slots.mass
  rw [← prod_pow, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun p _ => Nat.le_pow_clog (by omega : 1 < n) _)

theorem middleTen {n i j : ℕ} (hij : i < j) (hj : j ≤ n/2) (hi : i = 8 ∨ i = 9)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hn : 2^1024 ≤ n) (hu : n < 2^524288) :
    Nat.gcd (n.choose i) (n.choose j)^2400 ≤ n^7200 := by
  have he : indices i = indices 10 := by rcases hi with rfl | rfl <;> decide +kernel
  have hg := gcd_le_total hij hj (by omega) hbad
  rw [total, he, ← total] at hg
  have ht := TenCRT.middle (i:=10) (j:=10) (d:=3) (c:=1) (ps:=[2,3,5,7])
    le_rfl (by decide +kernel) (le_trans (by decide +kernel : 8192 ≤ 2^1024) hn) hu
  rw [show 3*(indices 10).card - 3 = 9 by decide +kernel] at ht
  have hw := hg.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^1))
  rw [show 2400 = 3*800 by decide, show 7200 = 9*800 by decide, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hw _).trans ht) _

theorem upperFourteen {n j : ℕ} (hij : 14 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (n.choose 14) (n.choose j))
    (hn : 2^147456 ≤ n) : Nat.gcd (n.choose 14) (n.choose j)^1200 ≤ n^5682 := by
  have hs : (∑ p ∈ indices 15, Slots.level n 15 p) ≤ 5682 := by
    have h := sum_le_sum (s := indices 15) (fun p hp => (Slots.budget15 hn p hp).1)
    rw [sum_add_distrib (f := fun _ => 75*1200), sum_const, sum_const, smul_eq_mul,
      smul_eq_mul, show (indices 15).card = 6 by decide +kernel] at h
    omega
  apply (Nat.pow_le_pow_left (gcd_le_wide (d:=15) hij hj hbad (by decide) (by decide +kernel)) _).trans
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n) hs)
  unfold Slots.mass
  rw [← prod_pow, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun p _ => Nat.le_pow_clog (by omega : 1 < n) _)

theorem middleFourteen {n j : ℕ} (hij : 14 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (n.choose 14) (n.choose j))
    (hn : 2^1024 ≤ n) (hu : n < 2^147456) :
    Nat.gcd (n.choose 14) (n.choose j)^1200 ≤ n^5600 := by
  have hg := gcd_le_total hij hj (by decide) hbad
  have ht := SlotCRT.middle (i:=14) (j:=12) (d:=4) (c:=0) (ps:=[2,3,5,7,11])
    (by decide) (by decide +kernel) (le_trans (by decide +kernel : 16384 ≤ 2^1024) hn) hu
  rw [show 3*(indices 14).card - 4 = 14 by decide +kernel, pow_zero, one_mul] at ht
  rw [show 1200 = 3*400 by decide, show 5600 = 14*400 by decide, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hg _).trans ht) _

end Erdos699.Edge
