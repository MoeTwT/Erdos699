module

public import Erdos699.EightOrders74
import all Erdos699.EightCyclicClasses

/-!
# Removing an excluded residue class from a uniform covering

The covering records both the residue of the row modulo 210³ and its
four coordinates at every admissible exponent. A proof at exponent three
therefore removes the entire class at every such exponent.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 4000000
set_option maxRecDepth 60000

def positionsOf (L : List ℕ) : List Quad := L.map fun a => residues a 3

def RowCover (L : List ℕ) : Prop :=
  ∀ {n j k : ℕ}, 8 < j → j ≤ n/2 →
    (¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) →
    3 ≤ k → k ≤ 1500000 → n % 9261000 ∈ L ∧ residues n k ∈ positionsOf L

theorem cover74_uniform : RowCover rowClasses74 := fun h hj hb hk hk' => cover74 h hj hb hk hk'

variable {L : List ℕ}

theorem RowCover.remove (hc : RowCover L) (a : ℕ)
    (ha : ∀ {n j : ℕ}, 8 < j → j ≤ n/2 → residues n 3 = residues a 3 →
      ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    RowCover (L.filter fun u => decide (u ≠ a)) := by
  intro n j k hij hj hbad hk hk'
  obtain ⟨h₁,h₂⟩ := hc hij hj hbad hk hk'
  obtain ⟨b,hb,he⟩ := List.mem_map.mp h₂
  have hne : b ≠ a := by
    rintro rfl
    exact hbad (ha hij hj (reduce_to_cubes hk he))
  have hrow : n % 9261000 ≠ a := by
    intro hn
    apply hbad
    apply ha hij hj
    rw [← hn]
    unfold residues
    rw [Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
        Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
        Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
        Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000)]
  exact ⟨List.mem_filter.mpr ⟨h₁,decide_eq_true hrow⟩,
    List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true hne⟩,he⟩⟩

/-- For all columns from seven onwards a single test modulo 9,261,000 suffices. -/
theorem RowCover.outside (hL : RowCover L) {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ L) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hc (hL hij hj hbad le_rfl (by decide)).1

/-- At most one exceptional row per class in any half-open interval of length `210^k`. -/
theorem RowCover.in_block (hL : RowCover L) {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ L.length := by
  refine le_trans ?_ ((positionsOf L).toFinset_card_le.trans_eq (show (positionsOf L).length = L.length by simp [positionsOf]))
  refine Finset.card_le_card_of_injOn (fun n => residues n k) ?_ ?_
  · intro n hn
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact List.mem_toFinset.mpr (hL hij hj h hk hk').2
  · have unique (n m : ℕ) (hn : n ∈ s) (hm : m ∈ s)
        (h : residues n k = residues m k) : m ≤ n := by
      by_contra! hlt
      have hd := (Nat.modEq_iff_dvd' hlt.le).mp (congruent_of_residues h)
      have hbig := Nat.le_of_dvd (by omega : 0 < m-n) hd
      have := (hbox n hn).1
      have := (hbox m hm).2
      omega
    intro n hn m hm h
    exact le_antisymm (unique m n hm hn h.symm) (unique n m hn hm h)

/-- A chain of 93 steps covers 58 doublings of the logarithm of the row. -/
theorem RowCover.scaled (hL : RowCover L) {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * L.length := by
  have h8 (n : ℕ) (hn : n ∈ s) : n < 2^(100000000 * 2^t) ∧
      ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
        ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨hu,i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨hu,j,hij,hj,h⟩
  rw [← (show (positionsOf L).length = L.length by simp [positionsOf])]
  refine count_scaled_classes t (positionsOf L) ?_ h8
  intro n hn
  obtain ⟨_,j,hij,hj,h⟩ := h8 n hn
  exact (hL hij hj h le_rfl (by decide)).2

end Erdos699.CyclicEight
