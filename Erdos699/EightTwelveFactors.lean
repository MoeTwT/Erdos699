module

public import Erdos699.EightIntervalFactors
public import Erdos699.EightUnoccupied

/-!
# Twelve distinct large prime factors forced by a failure in column eight

Group prime factors of the binomial coefficient according to the residue
of the row number. The eight groups are nonempty, and at most four groups
can contain just one prime, since each such residue uses a small prime.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset

private theorem count_fibers {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hfree : ∀ t < 8, t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ) →
      1 < ((n-t).primeFactors.filter fun p => 8 ≤ p).card) :
    12 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  let S := (n.choose 8).primeFactors.filter fun p => 8 ≤ p
  let A : Finset ℕ := {n % 8, n % 27, n % 125, n % 343}
  have hA : A.card ≤ 4 := by
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have hf : 4 ≤ ((range 8).filter fun t => t ∉ A).card := by
    have h := card_filter_add_card_filter_not (s := range 8) (fun t => t ∈ A)
    have hb : ((range 8).filter fun t => t ∈ A).card ≤ 4 :=
      (card_le_card fun t ht => (mem_filter.mp ht).2).trans hA
    rw [card_range] at h
    omega
  have hin {t : ℕ} (ht : t < 8) :
      ((n-t).primeFactors.filter fun p => 8 ≤ p) ⊆ (S.filter fun p => n % p = t) := by
    intro p hmem
    obtain ⟨hp,h8⟩ := mem_filter.mp hmem
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
    have hr : n % p = t :=
      Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
    have hdiv : p ∣ n.choose 8 := by
      apply E699B3.dvd_choose_of_digit (e := 1) hp (by omega) (by decide)
      rwa [pow_one,hr,Nat.mod_eq_of_lt hp8]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,hdiv,Nat.choose_ne_zero (by omega)⟩,h8⟩,hr⟩
  calc
    12 ≤ ∑ t ∈ range 8, (1 + if t ∉ A then 1 else 0 : ℕ) := by
      rw [sum_add_distrib, sum_boole]
      simp only [sum_const, card_range, smul_eq_mul, mul_one, Nat.cast_id]
      omega
    _ ≤ ∑ t ∈ range 8, (S.filter fun p => n % p = t).card := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_range.mp ht
      apply le_trans _ (card_le_card (hin ht'))
      split
      · exact hfree t ht' ‹_›
      · obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad ht'
        exact card_pos.mpr ⟨p,mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,h8⟩⟩
    _ ≤ S.card := by
      rw [sum_card_fiberwise_eq_card_filter S (range 8) (fun p => n % p)]
      exact card_filter_le _ _

/-- A failure requires at least twelve distinct primes greater than seven. -/
theorem twelve_large_primes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    12 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  count_fibers hij hj hbad fun _ ht hf => unoccupied_two hij hj hbad ht hf

/-- All the large primes from the original term divide both smaller terms. -/
theorem twelve_endpoint_primes {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    12 ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card := by
  refine (twelve_large_primes hij hj hbad).trans (card_le_card ?_)
  intro p hm
  obtain ⟨hp,h8⟩ := mem_filter.mp hm
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hs (x : ℕ) (hx : 8 ≤ x) (he : n.choose x = n.choose j) : p ∣ x.choose 8 := by
    have h : p ∣ n.choose x * x.choose 8 := by
      rw [Nat.choose_mul hx]
      exact dvd_mul_of_dvd_left hd _
    apply (hp.dvd_mul.mp h).resolve_left
    rw [he]
    exact fun h => hbad ⟨p,hp,h8,Nat.dvd_gcd hd h⟩
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
    Nat.dvd_gcd (hs j hij.le rfl) (hs (n-j) (by omega) (Nat.choose_symm (by omega))),
    (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hij.le)).ne'⟩,h8⟩

end Erdos699.Peaks.Eight

namespace Erdos699
open Peaks.Eight

theorem fewer_than_twelve_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card < 12) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  exact hc.not_ge (twelve_large_primes hij hj h)

/-- This criterion tests only the two smaller binomial coefficients. -/
theorem fewer_than_twelve_endpoints_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter fun p => 8 ≤ p).card < 12) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  exact hc.not_ge (twelve_endpoint_primes hij hj h)

end Erdos699
