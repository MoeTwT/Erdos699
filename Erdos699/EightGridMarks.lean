module

public import Erdos699.EightAllFifteen
public import Erdos699.Eight025CubicSupport
import all Erdos699.Eight025CubicSupport
import all Erdos699.EightUnoccupied

/-!
# Counting distinct residue points instead of primes

A mark on row t is the residue j mod p of at least one large prime
dividing n-t. Several such primes may give the same mark. The whole
prime-power contribution of that mark is paid by a single gcd.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset ShortSpan Conic025

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

def marks (n j t : ℕ) : Finset ℕ := (largeRow n t).image fun p => j % p

def markCount (n j : ℕ) := ∑ t ∈ range 8, (marks n j t).card

theorem markCount_le {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    markCount n j ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card :=
  le_trans (sum_le_sum fun _ _ => card_image_le) (card_sum hij hj)

theorem one_mark {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) : 1 ≤ (marks n j t).card := by
  obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad ht
  exact card_pos.mpr ⟨_,mem_image.mpr ⟨p,mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,h8⟩,rfl⟩⟩

theorem two_marks {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hf : t ∉ ({n % 8, n % 27, n % 125, n % 343} : Finset ℕ))
    : 2 ≤ (marks n j t).card ∧ ((marks n j t).card ≤ 2 → Paid n j t) := by
  obtain ⟨p,hp,htp,_⟩ := unoccupied_other hij hj hbad ht hf (Nat.zero_le _)
  obtain ⟨q,hq,htq,hne⟩ := unoccupied_other hij hj hbad ht hf htp
  have hmod (r : ℕ) (hr : r ∈ largeRow n t) (hs : j % r^(n-t).factorization r ≤ t) :
      j % r = j % r^(n-t).factorization r := by
    obtain ⟨hr,hr8⟩ := mem_filter.mp hr
    obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hr
    have hk : 0 < (n-t).factorization r := (hpr.pow_dvd_iff_le_factorization hne).mp (by simpa using hd)
    rw [← Nat.mod_mod_of_dvd j (dvd_pow_self r hk.ne'),
      Nat.mod_eq_of_lt (by omega : j % r^(n-t).factorization r < r)]
  rw [← hmod p hp htp,← hmod q hq htq] at hne
  have hsub : ({j%p,j%q} : Finset ℕ) ⊆ marks n j t :=
    insert_subset (mem_image.mpr ⟨p,hp,rfl⟩) (singleton_subset_iff.mpr (mem_image.mpr ⟨q,hq,rfl⟩))
  have hcard : ({j%p,j%q} : Finset ℕ).card = 2 := by simp [hne.symm]
  refine ⟨hcard ▸ card_le_card hsub, fun hc => ?_⟩
  have hpair := eq_of_subset_of_card_le hsub (hc.trans hcard.ge)
  have hpay : ∀ Z, Nat.gcd (n-t) (j-j%p) ∣ Z → Nat.gcd (n-t) (j-j%q) ∣ Z → n-t ∣ 420*Z := by
    intro Z hpZ hqZ
    apply row_pay hij hj hbad ht hf
    rintro r hr _ _ rfl
    have hm : j%r ∈ marks n j t := mem_image.mpr ⟨r,hr,rfl⟩
    rw [← hpair,mem_insert,mem_singleton] at hm
    rcases hm with h|h
    · rwa [h]
    rwa [h]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨_,_,h,(hmod p hp htp).trans_le htp,fun Z hqZ hpZ ↦
      ⟨420,by decide,by decide,hpay Z hpZ hqZ⟩⟩
  exact ⟨_,_,h,(hmod q hq htq).trans_le htq,fun Z hpZ hqZ ↦
    ⟨420,by decide,by decide,hpay Z hpZ hqZ⟩⟩

namespace Cubic025

theorem supported_of_three_marks {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hn : ¬Paid n j t) (hcard : (marks n j t).card ≤ 3) :
    ∃ A, Supported n j t A := by
  have ht' : 1 ≤ t ∧ t < 8 := by simp at ht; omega
  obtain ⟨a,b,c,hab,hbc,ha,hb,hc⟩ := triple hij hj hbad hr ht hn
  have heq : ({a,b,c} : Finset ℕ) = marks n j t := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ha.1 (insert_subset hb.1 (singleton_subset_iff.mpr hc.1))
    · exact hcard.trans (by simp [hab.ne,hbc.ne,(hab.trans hbc).ne])
  refine ⟨⟨a,b,c⟩, ⟨hab,hbc,hc.2.1⟩,ha.2.2,hb.2.2,hc.2.2, fun Z haZ hbZ hcZ ↦ ?_⟩
  apply row_pay hij hj hbad ht'.2 (free hr ht)
  intro p hp s _ hps
  have hs : s ∈ marks n j t := mem_image.mpr ⟨p,hp,hps⟩
  rw [← heq] at hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · exact haZ
  · exact hbZ
  · exact hcZ

end Cubic025

end Erdos699.Peaks.Eight
