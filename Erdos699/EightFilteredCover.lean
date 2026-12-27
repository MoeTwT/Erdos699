module

public import Erdos699.EightOrders73
import all Erdos699.EightCyclicClasses

/-!
# Restricting the eighth-column cover by a condition on the row

All four coordinates at every admissible exponent are determined by the
same representative modulo 210³. A restriction on this representative
therefore applies to the block and logarithmic counting bounds as well.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 5000000

variable {L : List ℕ}

theorem RowCover.at_level (hc : RowCover L) {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    n % 9261000 ∈ L ∧ residues n k = residues (n % 9261000) 3 := by
  obtain ⟨hr,hpos⟩ := hc hij hj hbad hk hk'
  obtain ⟨a,_,he⟩ := List.mem_map.mp hpos
  have h : n % 9261000 = a % 9261000 :=
    congruent_of_residues (reduce_to_cubes hk he)
  refine ⟨hr, ?_⟩
  rw [h, ← he]
  unfold residues
  rw [Nat.mod_mod_of_dvd a (by decide : 2^3 ∣ 9261000),
      Nat.mod_mod_of_dvd a (by decide : 3^3 ∣ 9261000),
      Nat.mod_mod_of_dvd a (by decide : 5^3 ∣ 9261000),
      Nat.mod_mod_of_dvd a (by decide : 7^3 ∣ 9261000)]

theorem RowCover.filtered (hc : RowCover L) (keep : ℕ → Bool) {n j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) (h : keep (n % 9261000)) :
    n % 9261000 ∈ L.filter keep ∧ residues n k ∈ positionsOf (L.filter keep) := by
  obtain ⟨hr,he⟩ := hc.at_level hij hj hbad hk hk'
  have hmem := List.mem_filter.mpr ⟨hr,h⟩
  exact ⟨hmem, List.mem_map.mpr ⟨_,hmem,he.symm⟩⟩

theorem RowCover.filtered_count (hc : RowCover L) (keep : ℕ → Bool)
    {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hf : ∀ n ∈ s, keep (n % 9261000))
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ (L.filter keep).length := by
  have hmem (n : ℕ) (hn : n ∈ s) :
      n % 9261000 ∈ L.filter keep ∧ residues n k = residues (n % 9261000) 3 := by
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    obtain ⟨hr,he⟩ := hc.at_level hij hj h hk hk'
    exact ⟨List.mem_filter.mpr ⟨hr,hf n hn⟩,he⟩
  refine le_trans ?_ (L.filter keep).toFinset_card_le
  refine Finset.card_le_card_of_injOn (fun n => n % 9261000) ?_ ?_
  · intro n hn
    exact List.mem_toFinset.mpr (hmem n hn).1
  · have unique (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s)
        (h : n % 9261000 = m % 9261000) : m ≤ n := by
      by_contra! hlt
      have he : residues n k = residues m k := by
        rw [(hmem n hn).2, (hmem m hm).2, h]
      have hd := (Nat.modEq_iff_dvd' hlt.le).mp (congruent_of_residues he)
      have hbig := Nat.le_of_dvd (by omega : 0 < m-n) hd
      have := (hbox n hn).1
      have := (hbox m hm).2
      omega
    intro n hn m hm h
    exact le_antisymm (unique m n hm hn h.symm) (unique n m hn hm h)

/-- The representative has no coordinate at position two. -/
def missesTwo (r : ℕ) : Bool :=
  decide (r % 8 ≠ 2 ∧ r % 27 ≠ 2 ∧ r % 125 ≠ 2 ∧ r % 343 ≠ 2)

theorem missesTwo_iff {n : ℕ} (hn : 2 ≤ n) :
    missesTwo (n % 9261000) ↔ ¬8 ∣ n-2 ∧ ¬27 ∣ n-2 ∧ ¬125 ∣ n-2 ∧ ¬343 ∣ n-2 := by
  unfold missesTwo
  rw [decide_eq_true_eq, Nat.mod_mod_of_dvd n (by decide : 8 ∣ 9261000),
      Nat.mod_mod_of_dvd n (by decide : 27 ∣ 9261000),
      Nat.mod_mod_of_dvd n (by decide : 125 ∣ 9261000),
      Nat.mod_mod_of_dvd n (by decide : 343 ∣ 9261000)]
  omega

end Erdos699.CyclicEight
