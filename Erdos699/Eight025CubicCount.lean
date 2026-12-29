module

public import Erdos699.Eight025CubicSupport
public import Erdos699.Eight025Fifteen

/-!
# The only possible distribution with fifteen large primes

Four occupied offsets require one prime each. The other four need two
each, and at most one can be covered by two labels. A total of fifteen
therefore requires a pair and three triples, each triple with three
large gcds.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open Finset ShortSpan Conic025

set_option Elab.async false
set_option maxHeartbeats 1600000

private theorem select (f : ℕ → ℕ) (h : (∑ k ∈ range 8, f k) ≤ 15)
    (hs : ∀ k < 8, 1 ≤ f k) (h2 : ∀ k ∈ ({3,4,6,7} : Finset ℕ), 2 ≤ f k)
    (h3 : ∀ k ∈ ({3,4,6,7} : Finset ℕ), ∀ l ∈ ({3,4,6,7} : Finset ℕ),
      k ≠ l → 3 ≤ f k ∨ 3 ≤ f l) :
    ∃ t u v w, ordering t u v w ∧ f t ≤ 3 ∧ f u ≤ 3 ∧ f v ≤ 3 ∧ f w ≤ 2 := by
  have e0 := hs 0 (by decide)
  have e1 := hs 1 (by decide)
  have e2 := hs 2 (by decide)
  have e5 := hs 5 (by decide)
  have e3 := h2 3 (by decide)
  have e4 := h2 4 (by decide)
  have e6 := h2 6 (by decide)
  have e7 := h2 7 (by decide)
  have h34 := h3 3 (by decide) 4 (by decide) (by decide)
  have h36 := h3 3 (by decide) 6 (by decide) (by decide)
  have h37 := h3 3 (by decide) 7 (by decide) (by decide)
  have h46 := h3 4 (by decide) 6 (by decide) (by decide)
  have h47 := h3 4 (by decide) 7 (by decide) (by decide)
  have h67 := h3 6 (by decide) 7 (by decide) (by decide)
  simp only [sum_range_succ,sum_range_zero] at h
  by_cases h7 : f 7 ≤ 2
  · exact ⟨3,4,6,7,by unfold ordering; decide,by omega,by omega,by omega,h7⟩
  by_cases h6 : f 6 ≤ 2
  · exact ⟨3,4,7,6,by unfold ordering; decide,by omega,by omega,by omega,h6⟩
  by_cases h4 : f 4 ≤ 2
  · exact ⟨3,6,7,4,by unfold ordering; decide,by omega,by omega,by omega,h4⟩
  exact ⟨4,6,7,3,by unfold ordering; decide,by omega,by omega,by omega,by omega⟩

theorem triples {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hcard : ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card ≤ 15) :
    ∃ t u v w A B C, ordering t u v w ∧ Supported n j t A ∧ Supported n j u B ∧
      Supported n j v C ∧ (largeRow n w).card ≤ 2 := by
  have h1 (t : ℕ) (ht : t < 8) : 1 ≤ (largeRow n t).card := by
    obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad ht
    exact card_pos.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,h8⟩⟩
  have h2 (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) : 2 ≤ (largeRow n t).card :=
    unoccupied_two hij hj hbad (by simp at ht; omega) (free hr ht)
  have h3 : ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ u ∈ ({3,4,6,7} : Finset ℕ), t ≠ u →
      3 ≤ (largeRow n t).card ∨ 3 ≤ (largeRow n u).card := by
    intro t ht u hu hne
    by_contra! h
    exact not_both_paid hij hj hbad hr ht hu hne
      (paid_of_two hij hj hbad hr ht (Nat.le_of_lt_succ h.1))
      (paid_of_two hij hj hbad hr hu (Nat.le_of_lt_succ h.2))
  obtain ⟨t,u,v,w,ho,ht,hu,hv,hw⟩ := select (fun k ↦ (largeRow n k).card)
    ((card_sum hij hj).trans hcard) h1 h2 h3
  have hmem : w ∈ ({3,4,6,7} : Finset ℕ) := by unfold ordering at ho; simp; omega
  have hp := paid_of_two hij hj hbad hr hmem hw
  have hget (r : ℕ) (h : (largeRow n r).card ≤ 3)
      (hm : r ∈ ({3,4,6,7} : Finset ℕ)) (hne : r ≠ w) : ∃ A, Supported n j r A :=
    supported_of_three hij hj hbad hr hm
      (fun he ↦ not_both_paid hij hj hbad hr hm hmem hne he hp) h
  have ho' := ho
  unfold ordering at ho'
  obtain ⟨A,hA⟩ := hget t ht (by simp; omega) (by omega)
  obtain ⟨B,hB⟩ := hget u hu (by simp; omega) (by omega)
  obtain ⟨C,hC⟩ := hget v hv (by simp; omega) (by omega)
  exact ⟨t,u,v,w,A,B,C,ho,hA,hB,hC,hw⟩

end Erdos699.Peaks.Eight.Cubic025
