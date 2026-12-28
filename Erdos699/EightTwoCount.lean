module

public import Erdos699.EightOrdTwo

/-!
# Counting the two exceptional placements together

The classes 143376 and 6376376 modulo 210³ contain at most one
exceptional row between them. One of two explicit lists of length 67
therefore covers every exceptional row at every admissible precision.
For the logarithmic count, apply the chain bound only to the other
66 classes and add one for the pair.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Finset Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def without0612 : List ℕ := rowClasses68.filter fun r => decide (r ≠ 143376)
def without0216 : List ℕ := rowClasses68.filter fun r => decide (r ≠ 6376376)

private def outsidePair (r : ℕ) : Bool := decide (r ≠ 143376 ∧ r ≠ 6376376)

theorem pair_tables_check :
    without0612.length = 67 ∧ without0216.length = 67 ∧
    without0612.Nodup ∧ without0216.Nodup ∧
    143376 ∉ without0612 ∧ 6376376 ∉ without0216 ∧
    6376376 ∈ without0612 ∧ 143376 ∈ without0216 := by
  decide +kernel

/-- The same choice of list works for all exceptional rows. -/
theorem cover67_pair : RowCover without0612 ∨ RowCover without0216 := by
  by_cases h : ∃ n j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      (¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) ∧
      n % 9261000 = 143376
  · obtain ⟨n,j,hij,hj,hn,hr⟩ := h
    right
    intro m v k huv hv hm hk hk'
    apply cover68.filtered (fun r => decide (r ≠ 6376376)) huv hv hm hk hk'
    apply decide_eq_true
    intro hs
    have he := two_residues_unique (by decide : 7 ≤ 8) hij hj hn (by decide : 7 ≤ 8)
      huv hv hm (Or.inl hr) (Or.inr hs)
    rw [he, hs] at hr
    exact (by decide : 6376376 ≠ 143376) hr
  · left
    intro n j k hij hj hn hk hk'
    apply cover68.filtered (fun r => decide (r ≠ 143376)) hij hj hn hk hk'
    exact decide_eq_true fun hr => h ⟨n,j,hij,hj,hn,hr⟩

theorem rows_in_block67_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 67 := by
  rcases cover67_pair with h | h
  · exact (h.in_block hk hk' hbox hbad).trans_eq pair_tables_check.1
  · exact (h.in_block hk hk' hbox hbad).trans_eq pair_tables_check.2.1

theorem RowCover.filtered_scaled {L : List ℕ} (hc : RowCover L) (keep : ℕ → Bool)
    {s : Finset ℕ} (t : ℕ) (hf : ∀ n ∈ s, keep (n % 9261000))
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * (L.filter keep).length := by
  have h8 (n : ℕ) (hn : n ∈ s) : n < 2^(100000000 * 2^t) ∧
      ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
        ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨hu,i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨hu,j,hij,hj,h⟩
  rw [← (show (positionsOf (L.filter keep)).length = (L.filter keep).length by
    simp [positionsOf])]
  refine count_scaled_classes t (positionsOf (L.filter keep)) ?_ h8
  intro n hn
  obtain ⟨_,j,hij,hj,h⟩ := h8 n hn
  exact (hc.filtered keep hij hj h le_rfl (by decide) (hf n hn)).2

theorem scaled_count_pair_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 66 + 1 := by
  let P := fun n : ℕ => outsidePair (n % 9261000) = true
  rw [← card_filter_add_card_filter_not (s:=s) P]
  refine Nat.add_le_add ?_ ?_
  · rw [← (show (rowClasses68.filter outsidePair).length = 66 by decide +kernel)]
    exact cover68.filtered_scaled outsidePair t
      (fun _ hn => (mem_filter.mp hn).2) (fun n hn => hbad n (mem_filter.mp hn).1)
  · refine two_residues_count ?_ (fun n hn => (hbad n (mem_filter.mp hn).1).2)
    intro n hn
    have h := (mem_filter.mp hn).2
    unfold P outsidePair at h
    rw [decide_eq_true_eq] at h
    omega

end Erdos699.CyclicEight
