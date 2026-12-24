module

public import Erdos699.SevenCaps
public import Erdos699.SevenRamp
public import Erdos699.SlotTail

/-!
# The location of the three peaks in column seven

The ramp has weights 8 − t. If three distinct positions sum to at least
six, the two largest heights pay weights at most 8 and 7, and the third
height pays at most 3 after transferring any unused weight to the first
two. The pair estimates rule out that configuration in every ordering.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset

set_option exponentiation.threshold 3000000

private def edge25 : Slots.Row :=
  ⟨2, 5, 7, 3, 128, 125, 3, 128, 125, 1, 4, 3, 21, 120, 1393515796807, 160, 1, 833, 1, 1037, 1⟩

private theorem twice {n p : ℕ} (hn : 1 < n) :
    Ten.level n 7 p ≤ 2 * Slots.level n 7 p := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm 2, pow_mul, show 2400 = 1200 * 2 by decide, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog hn _) _

set_option maxRecDepth 10000 in
private theorem extra {n : ℕ} (hn : 2^524288 ≤ n) :
    Ten.level n 7 2 ≤ 1668 ∨ Ten.level n 7 5 ≤ 2076 := by
  have hn1 : 1 < n := lt_of_lt_of_le (by decide +kernel) hn
  have hr : 2^147456 ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 147456 ≤ 524288)).trans hn
  have h : Slots.level n 7 2 ≤ 834 ∨ Slots.level n 7 5 ≤ 1038 :=
    Slots.edge_sound (by decide : 7 ≤ 34) hr edge25 (by decide +kernel)
  have h2 := twice (p := 2) hn1
  have h5 := twice (p := 5) hn1
  omega

private theorem ordered {a b c x y z : ℕ} (hx : x < 7) (hy : y < 7) (hz : z < 7)
    (hxy : x ≠ y) (hs : 6 ≤ x+y+z) (ha : b ≤ a) (hb : c ≤ b) :
    (8-x)*a + (8-y)*b + (8-z)*c ≤ 8*a + 7*b + 3*c := by
  have h1 := Nat.mul_le_mul_right c hs
  have h3 := Nat.mul_le_mul_left x ha
  have hx' := congrArg (fun t => t*a) (Nat.sub_add_cancel (by omega : x ≤ 8))
  have hy' := congrArg (fun t => t*b) (Nat.sub_add_cancel (by omega : y ≤ 8))
  have hz' := congrArg (fun t => t*c) (Nat.sub_add_cancel (by omega : z ≤ 8))
  have hb' : (x+y)*(b-c) + (x+y)*c = (x+y)*b := by rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have hl : b-c ≤ (x+y)*(b-c) := Nat.le_mul_of_pos_left _ (by omega)
  simp only [Nat.add_mul] at h1 hx' hy' hz' hb' hl
  omega

private theorem arrange {a b c x y z : ℕ} (hx : x < 7) (hy : y < 7) (hz : z < 7)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hs : 6 ≤ x+y+z)
    (h : 8*a+7*b+3*c ≤ 35862 ∧ 8*a+7*c+3*b ≤ 35862 ∧
         8*b+7*a+3*c ≤ 35862 ∧ 8*b+7*c+3*a ≤ 35862 ∧
         8*c+7*a+3*b ≤ 35862 ∧ 8*c+7*b+3*a ≤ 35862) :
    (8-x)*a + (8-y)*b + (8-z)*c ≤ 35862 := by
  rcases le_total b a with hba | hab
  · rcases le_total c b with hcb | hbc
    · exact (ordered hx hy hz hxy hs hba hcb).trans h.1
    rcases le_total c a with hca | hac
    · have := ordered hx hz hy hxz (by omega) hca hbc
      omega
    · have := ordered hz hx hy hxz.symm (by omega) hac hba
      omega
  · rcases le_total c a with hca | hac
    · have := ordered hy hx hz hxy.symm (by omega) hab hca
      omega
    rcases le_total c b with hcb | hbc
    · have := ordered hy hz hx hyz (by omega) hcb hac
      omega
    · have := ordered hz hy hx hyz.symm (by omega) hbc hab
      omega

set_option maxHeartbeats 3000000 in
private theorem weights {n : ℕ} (hn : 2^524288 ≤ n) {pos : ℕ → ℕ} (ht : ∀ p, pos p < 7)
    (h23 : pos 2 ≠ pos 3) (h25 : pos 2 ≠ pos 5) (h35 : pos 3 ≠ pos 5)
    (hs : 6 ≤ pos 2 + pos 3 + pos 5) :
    (∑ p ∈ indices 7, (8-pos p) * Ten.level n 7 p) ≤ 35862 := by
  rw [show indices 7 = {2,3,5} by decide +kernel]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton, ← add_assoc]
  apply arrange (ht _) (ht _) (ht _) h23 h25 h35 hs
  have hn7 : 7 ≤ n := le_trans (by decide +kernel) hn
  have h2 := Ten.level_max (by decide : 1 ≤ 7) hn7 2
  have h3 := Ten.level_max (by decide : 1 ≤ 7) hn7 3
  have h5 := Ten.level_max (by decide : 1 ≤ 7) hn7 5
  have e0 := cap0 hn
  have e1 := cap1 hn
  have e2 := cap2 hn
  have e6 := cap6 hn
  have e19 := cap19 hn
  have e21 := cap21 hn
  have ex := extra hn
  clear hn hn7 ht h23 h25 h35 hs
  omega

theorem ramp_weight {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (hn : 2^524288 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    35998 ≤ ∑ p ∈ indices 7, (8-pos p)*Ten.level n 7 p := by
  have hn1 : 1 < n := lt_of_lt_of_le (by decide +kernel) hn
  let S := ∑ p ∈ indices 7, (8-pos p)*Ten.level n 7 p
  have hm : (∏ p ∈ indices 7, top n 7 p^(8-pos p))^2400 ≤ n^S := by
    unfold S
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro p _
    rw [← pow_mul, Nat.mul_comm (8-pos p), pow_mul, Nat.mul_comm (8-pos p), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog hn1 _) _
  have hc : (2^300)^2400 ≤ n^2 :=
    (show (2^300)^2400 ≤ (2^524288)^2 by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)).trans (Nat.pow_le_pow_left hn _)
  have hlow := ramp hij hj ht hd hbad
  have hu : n^(15*2400) ≤ n^(2+S) := by
    rw [pow_mul, pow_add]
    exact (Nat.pow_le_pow_left hlow 2400).trans (by rw [mul_pow]; exact Nat.mul_le_mul hc hm)
  have := (Nat.pow_le_pow_iff_right hn1).mp hu
  change 35998 ≤ S
  omega

theorem position_sum {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (hn : 2^524288 ≤ n)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p)
    (h23 : pos 2 ≠ pos 3) (h25 : pos 2 ≠ pos 5) (h35 : pos 3 ≠ pos 5) :
    pos 2 + pos 3 + pos 5 ≤ 5 := by
  by_contra! hs
  exact (not_le_of_gt (by decide : 35862 < 35998))
    ((ramp_weight hij hj hn hbad ht hd).trans (weights hn ht h23 h25 h35 hs))

end Erdos699.Seven
