module

public import Erdos699.Eight025FullCaps
public import Erdos699.Eight025MarkProduct

/-!
# Large divisors on actual marks, including the occupied rows

The complete peak costs at most n^0.877. The remaining part of each
row therefore contributes more than n^0.122999 to the product over
its actual marks. A singleton carries this entire contribution.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1250000

private theorem budget {a n P Z : ℕ} (ha : 1 < a) (hk : 840 ≤ a^10)
    (hn : a^100000000 ≤ n) (hp : P^1000000 ≤ n^877000) (hd : n ≤ 840*P*Z) :
    n^122999 < Z^1000000 := by
  have hn0 : 0 < n := (pow_pos (by omega : 0 < a) _).trans_le hn
  have h840 : 840^1000000 < n := by
    apply (Nat.pow_le_pow_left hk 1000000).trans_lt
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right ha (by decide : 10*1000000 < 100000000)).trans_le hn
  by_contra! hZ
  have h := Nat.pow_le_pow_left hd 1000000
  rw [mul_pow,mul_pow] at h
  have h' : 840^1000000 * P^1000000 * Z^1000000 < n * n^877000 * n^122999 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp) hZ).trans_lt
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right h840 (pow_pos hn0 _)) (pow_pos hn0 _)
  rw [← pow_succ',← pow_add] at h'
  exact h'.not_ge h

theorem marks_power {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8) :
    n^122999 < (∏ s ∈ marks n j t, Nat.gcd (n-t) (j-s))^1000000 := by
  obtain ⟨P,hP,hpow,hp⟩ := row_cap hij hj hbad hr t
  let Z := ∏ s ∈ marks n j t, Nat.gcd (n-t) (j-s)
  have hz : 0 < Z := prod_pos fun s _ ↦ Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : n-t ≤ 420*P*Z := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hP) hz)
    (marks_product_dvd hij hj hbad ht hp)
  apply budget (by decide : 1 < 2) (by decide) (large hij hj hbad) hpow
  change n ≤ 840*P*Z
  rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
  exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)

theorem visible_mark {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8) :
    ∃ s ∈ marks n j t, s ≤ t ∧ n^15374 < (Nat.gcd (n-t) (j-s))^1000000 := by
  have hs {s : ℕ} (h : s ∈ marks n j t) := mark_le hij hj hbad ht h
  have hc : (marks n j t).card ≤ 8 := by
    have hsub : marks n j t ⊆ range 8 := fun s hm ↦ mem_range.mpr ((hs hm).trans_lt ht)
    exact (card_le_card hsub).trans (card_range 8).le
  by_contra! h
  apply (marks_power hij hj hbad hr ht).not_ge
  rw [← prod_pow]
  calc
    _ ≤ ∏ _s ∈ marks n j t, n^15374 := prod_le_prod fun s hm ↦ h s hm (hs hm)
    _ = n^(15374*(marks n j t).card) := by rw [prod_const,← pow_mul]
    _ ≤ n^122999 := Nat.pow_le_pow_right (by omega) (by omega)

theorem single_mark_power {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8)
    (hc : (marks n j t).card ≤ 1) (hs : s ∈ marks n j t) :
    n^122999 < (Nat.gcd (n-t) (j-s))^1000000 := by
  have heq : ({s} : Finset ℕ) = marks n j t :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hs) (hc.trans (card_singleton _).ge)
  have h := marks_power hij hj hbad hr ht
  rwa [← heq,prod_singleton] at h

private theorem raise_power {a n g : ℕ} (hn : a^100000000 ≤ n)
    (h : n^122999 < g^1000000) : a^12299900 < g := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
  apply lt_of_le_of_lt _ h
  apply le_trans _ (Nat.pow_le_pow_left hn 122999)
  rw [← pow_mul,← pow_mul]

theorem single_mark_huge {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8)
    (hc : (marks n j t).card ≤ 1) (hs : s ∈ marks n j t) :
    2^12299900 < Nat.gcd (n-t) (j-s) :=
  raise_power (large hij hj hbad) (single_mark_power hij hj hbad hr ht hc hs)

theorem single_mark_large {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8)
    (hc : (marks n j t).card ≤ 1) (hs : s ∈ marks n j t) :
    2^100 < Nat.gcd (n-t) (j-s) :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 100 ≤ 12299900)).trans_lt
    (single_mark_huge hij hj hbad hr ht hc hs)

end Erdos699.Peaks.Eight.Quartic025
