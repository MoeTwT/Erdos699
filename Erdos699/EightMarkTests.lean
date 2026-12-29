module

public import Erdos699.EightMixedMarks

/-!
# Tests on the common prime, endpoint and mixed-product supports

The bound applies to any possible failure at i ≥ 7. The sharper
threshold depends only on n modulo 210³, independently of j.
-/

@[expose] public section
namespace Erdos699
open Finset Peaks Peaks.Eight

namespace Peaks.Eight
open ShortSpan

def requiredMarks (n : ℕ) : ℕ :=
  let w := residues n 3
  if w = ⟨2,0,1,5⟩ ∨ w = ⟨5,1,0,2⟩ ∨ w = ⟨1,0,2,5⟩ then 17 else 15

theorem required_special {n : ℕ} (hr : Three.placement (residues n 3)) : requiredMarks n = 17 := by
  unfold requiredMarks
  exact ite_eq_left hr

theorem required_min (n : ℕ) : 15 ≤ requiredMarks n := by
  simp only [requiredMarks]
  split <;> decide

theorem marks_required {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    requiredMarks n ≤ markCount n j := by
  simp only [requiredMarks]
  split
  · exact Quartic025.seventeen_marks hij hj hbad (by assumption)
  exact fifteen_marks hij hj hbad

theorem mixed_required {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hab : a+b ≤ 8) :
    requiredMarks n - triangleLoss (a+b) ≤ (mixedPrimes n j a b).card := by
  have := (marks_required hij hj hbad).trans (mixed_marks hij hj hbad hab)
  omega

theorem mixed_sixteen {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hab : a+b = 7) :
    16 ≤ (mixedPrimes n j a b).card := by
  have h := mixed_required hij hj hbad (by omega : a+b ≤ 8)
  rwa [required_special hr,hab,show triangleLoss 7 = 1 by decide] at h

theorem stripped_twenty_one {n j K : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hK : K ≤ 1963023) :
    21 ≤ (n.choose 8 / Nat.gcd (n.choose 8) (210^K)).primeFactors.card :=
  stripped_choose_add_four hij hj hbad hK (Quartic025.seventeen_large hij hj hbad hr)

theorem endpoints_required {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    requiredMarks n ≤ ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter
      fun p => 8 ≤ p).card := by
  refine ((marks_required hij hj hbad).trans (markCount_le hij hj)).trans (card_le_card ?_)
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

end Peaks.Eight

theorem too_few_marks_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hf : markCount n j < requiredMarks n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (marks_required hij hj hbad)

theorem too_few_mixed_ge_seven {n i j a b : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hab : a+b ≤ 8) (hf : (mixedPrimes n j a b).card < requiredMarks n - triangleLoss (a+b)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (mixed_required hij hj hbad hab)

theorem too_few_endpoint_primes_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hf : ((Nat.gcd (j.choose 8) ((n-j).choose 8)).primeFactors.filter
      fun p => 8 ≤ p).card < requiredMarks n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hf.not_ge (endpoints_required hij hj hbad)

end Erdos699
