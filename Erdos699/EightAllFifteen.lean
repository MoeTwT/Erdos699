module

public import Erdos699.EightConicAllRows
public import Erdos699.EightFreeSets
public import Erdos699.MixedFactors
import all Erdos699.MixedFactors

/-!
# Fifteen large primes for every placement at index eight

Only one of the four free rows can be supported by two labels, even
after a bounded multiplier. Thus at least three free rows supply three
large primes each, in addition to the two on the fourth free row and
one on each of the other four rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

namespace Conic025

private theorem ascending_not_paid {n j t u : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t ∈ freeSet (residues n 3)) (hu : u ∈ freeSet (residues n 3)) (htu : t < u)
    (htp : Paid n j t) (hup : Paid n j u) : False := by
  obtain ⟨v,hv,w,hw,htv,huv,ho⟩ := (free_orders hij hj hbad).2 t ht u hu htu
  exact impossible_free_order hij hj hbad ho (mem_freeSet ht).1 (mem_freeSet hu).1
    (mem_freeSet hv).1 (mem_freeSet hw).1 htu.ne htv huv
    (mem_freeSet hv).2 (mem_freeSet hw).2 htp hup

theorem free_not_both_paid {n j t u : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t ∈ freeSet (residues n 3)) (hu : u ∈ freeSet (residues n 3)) (htu : t ≠ u)
    (htp : Paid n j t) (hup : Paid n j u) : False := by
  rcases lt_or_gt_of_ne htu with h|h
  · exact ascending_not_paid hij hj hbad ht hu h htp hup
  exact ascending_not_paid hij hj hbad hu ht h hup htp

theorem free_paid_of_two {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t ∈ freeSet (residues n 3)) (hc : (largeRow n t).card ≤ 2) : Paid n j t := by
  obtain ⟨a,b,hab,hb,_,_,hpay⟩ := two_labels hij hj hbad (mem_freeSet ht).1 (mem_freeSet ht).2 hc
  exact ⟨a,b,hab,hb,fun Z ha hb ↦ ⟨420,by decide,by decide,hpay Z ha hb⟩⟩

theorem at_most_one_pair {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ((freeSet (residues n 3)).filter (fun t => (largeRow n t).card ≤ 2)).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht u hu
  obtain ⟨ht,hct⟩ := mem_filter.mp ht
  obtain ⟨hu,hcu⟩ := mem_filter.mp hu
  by_contra hne
  exact free_not_both_paid hij hj hbad ht hu hne
    (free_paid_of_two hij hj hbad ht hct) (free_paid_of_two hij hj hbad hu hcu)

private theorem count_bonus (S : Finset ℕ) (hs : S ⊆ range 8) :
    (∑ t ∈ range 8, if t ∈ S then 1 else (0:ℕ)) = S.card := by
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hs, Nat.cast_id]

end Conic025

open Conic025

theorem fifteen_unconditional {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    15 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  let S := freeSet (residues n 3)
  let P := S.filter fun t => (largeRow n t).card ≤ 2
  have hs : S ⊆ range 8 := sdiff_subset
  have h4 : S.card = 4 := (free_orders hij hj hbad).1
  have h1 : P.card ≤ 1 := at_most_one_pair hij hj hbad
  have h3 : 3 ≤ (S \ P).card := by
    rw [card_sdiff_of_subset (show P ⊆ S from filter_subset _ _)]
    omega
  have hb : ∀ t ∈ range 8,
      1 + (if t ∈ S then 1 else 0) + (if t ∈ S \ P then 1 else 0) ≤ (largeRow n t).card := by
    intro t ht
    have ht' := mem_range.mp ht
    obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj hbad ht'
    have hbase : 1 ≤ (largeRow n t).card := card_pos.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,h8⟩⟩
    by_cases hm : t ∈ S
    · have h2 : 2 ≤ (largeRow n t).card := unoccupied_two hij hj hbad ht' (mem_freeSet hm).2
      simp only [P,mem_sdiff,mem_filter,hm,true_and,ite_true]
      split <;> omega
    simp [hm,hbase]
  have h := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_range,
    count_bonus S hs,count_bonus _ (sdiff_subset.trans hs)] at h
  exact le_trans (by omega) (card_sum hij hj)

theorem mixed_fifteen {n j a b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hab : a+b = 8) :
    15 ≤ ((Nat.gcd (n.choose 8) (j.choose a * (n-j).choose b)).primeFactors.filter
      fun p => 8 ≤ p).card := by
  have hm := mixed_transfer (by omega : j ≤ n) (by omega : a ≤ j) (by omega : b ≤ n-j)
  rw [hab] at hm
  refine (fifteen_unconditional hij hj hbad).trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp,h8⟩ := mem_filter.mp hp
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
    Nat.dvd_gcd hd (transfer_large hbad hp h8 hd hm),
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)).ne'⟩,h8⟩

end Erdos699.Peaks.Eight
