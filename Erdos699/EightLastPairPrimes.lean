module

public import Erdos699.EightRimTotals5102

/-! # Prime factors of the last two consecutive integers in placement 5102 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Solo Conic025 Nine ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem large_row_card (n j t : ℕ) :
    (strongMarks n j t).card ≤ (largeRow n t).card :=
  (card_filter_le _ _).trans card_image_le

private theorem gap_eight {p : ℕ} (hp : p.Prime) (h : 8 ≤ p) : 11 ≤ p := by
  by_contra! g
  have hn : ∀ a ∈ range 11, 8 ≤ a → ¬a.Prime := by decide +kernel
  exact hn p (mem_range.mpr g) h hp

theorem last_pair_lower {n j : ℕ} (hn : 7 < n) :
    (strongMarks n j 6).card + (strongMarks n j 7).card ≤
      (((n-6)*(n-7)).primeFactors.filter fun p => 11 ≤ p).card := by
  have hd : Disjoint (largeRow n 6) (largeRow n 7) := by
    refine disjoint_left.mpr fun p ha hb => ?_
    obtain ⟨hua,hpa⟩ := mem_filter.mp ha
    have hd6 := (Nat.mem_primeFactors.mp hua).2.1
    have hd7 := (Nat.mem_primeFactors.mp (mem_filter.mp hb).1).2.1
    have h := Nat.dvd_sub hd6 hd7
    rw [show n-6-(n-7) = 1 by omega] at h
    have := Nat.le_of_dvd Nat.one_pos h
    omega
  refine (Nat.add_le_add (large_row_card n j 6) (large_row_card n j 7)).trans ?_
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun p hp => ?_
  have hn' : (n-6)*(n-7) ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
  rcases mem_union.mp hp with h|h
  · obtain ⟨hh,he⟩ := mem_filter.mp h
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hh
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,dvd_mul_of_dvd_left hdiv _,hn'⟩,
      gap_eight hpr he⟩
  obtain ⟨hh,he⟩ := mem_filter.mp h
  obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hh
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,dvd_mul_of_dvd_right hdiv _,hn'⟩,
    gap_eight hpr he⟩

theorem ten_primes_last_pair {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    10 ≤ (((n-6)*(n-7)).primeFactors.filter fun p => 11 ≤ p).card :=
  (ten_on_last_two hij hj hbad hr).trans (last_pair_lower (by omega))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
