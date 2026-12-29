module

public import Erdos699.EightTwelveFactors
public import Erdos699.EightThreeForms
public import Erdos699.EightSpacing

/-! # Large prime factors above an offset in the length-eight window -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset ShortSpan

def largeRow (n t : ℕ) := (n-t).primeFactors.filter fun p => 8 ≤ p

theorem free {n t : ℕ} (hr : Three.placement (residues n 3))
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ) := by
  change t ∉ ({(residues n 3).a, (residues n 3).b, (residues n 3).c, (residues n 3).d} :
    Finset ℕ)
  rcases hr with e|e|e <;> rw [e] <;> simp at ht ⊢ <;> omega

theorem card_sum {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    (∑ t ∈ range 8, (largeRow n t).card) ≤
      ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  let S := (n.choose 8).primeFactors.filter fun p => 8 ≤ p
  have hin {t : ℕ} (ht : t < 8) :
      largeRow n t ⊆ (S.filter fun p => n % p = t) := by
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
  have h : (∑ t ∈ range 8, (largeRow n t).card) ≤
      ∑ t ∈ range 8, (S.filter fun p => n % p = t).card :=
    sum_le_sum fun _ ht => card_le_card (hin (mem_range.mp ht))
  rw [sum_card_fiberwise_eq_card_filter S (range 8) (fun p => n % p)] at h
  exact h.trans (card_filter_le _ _)

theorem fifteen {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hh : ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ u ∈ ({3,4,6,7} : Finset ℕ), t ≠ u →
      3 ≤ (largeRow n t).card ∨ 3 ≤ (largeRow n u).card) :
    15 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  have h1 (t : ℕ) (ht : t < 8) : 1 ≤ (largeRow n t).card := by
    obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad ht
    exact card_pos.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,h8⟩⟩
  have h2 (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) : 2 ≤ (largeRow n t).card :=
    unoccupied_two hij hj hbad (by simp at ht; omega) (free hr ht)
  have count (f : ℕ → ℕ) (h0 : 1 ≤ f 0) (h1 : 1 ≤ f 1) (h2 : 1 ≤ f 2)
      (h5 : 1 ≤ f 5) (h3 : 2 ≤ f 3) (h4 : 2 ≤ f 4) (h6 : 2 ≤ f 6) (h7 : 2 ≤ f 7)
      (h34 : 3 ≤ f 3 ∨ 3 ≤ f 4) (h36 : 3 ≤ f 3 ∨ 3 ≤ f 6) (h37 : 3 ≤ f 3 ∨ 3 ≤ f 7)
      (h46 : 3 ≤ f 4 ∨ 3 ≤ f 6) (h47 : 3 ≤ f 4 ∨ 3 ≤ f 7) (h67 : 3 ≤ f 6 ∨ 3 ≤ f 7) :
      15 ≤ ∑ t ∈ range 8, f t := by
    simp only [sum_range_succ, sum_range_zero]
    omega
  exact (count (fun t ↦ (largeRow n t).card) (h1 0 (by decide)) (h1 1 (by decide))
    (h1 2 (by decide)) (h1 5 (by decide)) (h2 3 (by decide)) (h2 4 (by decide))
    (h2 6 (by decide)) (h2 7 (by decide)) (hh 3 (by decide) 4 (by decide) (by decide))
    (hh 3 (by decide) 6 (by decide) (by decide)) (hh 3 (by decide) 7 (by decide) (by decide))
    (hh 4 (by decide) 6 (by decide) (by decide)) (hh 4 (by decide) 7 (by decide) (by decide))
    (hh 6 (by decide) 7 (by decide) (by decide))).trans (card_sum hij hj)

end Erdos699.Peaks.Eight.Conic025
