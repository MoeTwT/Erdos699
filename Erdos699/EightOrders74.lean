module

public import Erdos699.EightOrd6210
public import Erdos699.EightEq7021
public import Erdos699.EightTable74
import all Erdos699.EightOrder2061
import all Erdos699.EightCyclicClasses

/-!
# Uniform consequences of excluding 6210 and 7021

All four prime powers must occur among the first seven entries of an
exceptional row. This excludes four simple residue classes for all i ≥ 7.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 6000000
set_option maxRecDepth 60000

theorem cover74 {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    n % 9261000 ∈ rowClasses74 ∧ residues n k ∈ placements74 := by
  obtain ⟨h₁,h₂⟩ := cover76 hij hj hbad hk hk'
  obtain ⟨a,ha,he⟩ := List.mem_map.mp h₂
  have hne : a ≠ 6545126 ∧ a ≠ 5516127 := by
    constructor
    · rintro rfl
      exact hbad (order6210 hij hj ((reduce_to_cubes hk he).trans (by decide)))
    · rintro rfl
      exact hbad (order7021 hij hj ((reduce_to_cubes hk he).trans (by decide)))
  have hrow : n % 9261000 ≠ 6545126 ∧ n % 9261000 ≠ 5516127 :=
    ⟨fun h => hbad (progression6210 (by decide) hij hj h),
     fun h => hbad (progression7021 (by decide) hij hj h)⟩
  exact ⟨List.mem_filter.mpr ⟨h₁,decide_eq_true hrow⟩,
    List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true hne⟩,he⟩⟩

theorem no_last_position {n i j k : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) : (residues n k).LE ⟨6,6,6,6⟩ := by
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact placements74_small _ (cover74 hij hj hbad hk hk').2

/-- For all columns from seven onwards a single test modulo 9,261,000 suffices. -/
theorem outside_row_classes74_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses74) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hc (cover74 hij hj hbad le_rfl (by decide)).1

/-- A multiple of 8, 9, 25 or 49 at the last position suffices. -/
theorem last_position_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (h : n % 8 = 7 ∨ n % 9 = 7 ∨ n % 25 = 7 ∨ n % 49 = 7) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  apply outside_row_classes74_ge_seven hi hij hj
  intro hm
  have hq := residue74_small _ hm
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 9261000),
      Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 9261000),
      Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 9261000),
      Nat.mod_mod_of_dvd _ (by decide : 49 ∣ 9261000)] at hq
  exact h.elim hq.1 (fun e => e.elim hq.2.1 (fun f => f.elim hq.2.2.1 hq.2.2.2))

/-- At most 74 exceptional rows in any half-open interval of length `210^k`. -/
theorem rows_in_block74_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 74 := by
  refine le_trans ?_ (placements74.toFinset_card_le.trans_eq placements74_length)
  refine Finset.card_le_card_of_injOn (fun n => residues n k) ?_ ?_
  · intro n hn
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact List.mem_toFinset.mpr (cover74 hij hj h hk hk').2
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
theorem scaled_count74_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 74 := by
  have h8 (n : ℕ) (hn : n ∈ s) : n < 2^(100000000 * 2^t) ∧
      ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
        ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨hu,i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨hu,j,hij,hj,h⟩
  rw [← placements74_length]
  refine count_scaled_classes t placements74 ?_ h8
  intro n hn
  obtain ⟨_,j,hij,hj,h⟩ := h8 n hn
  exact (cover74 hij hj h le_rfl (by decide)).2

end Erdos699.CyclicEight
