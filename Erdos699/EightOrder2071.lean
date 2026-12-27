module

public import Erdos699.EightSeven2071
public import Erdos699.EightCyclicClasses
public import Erdos699.EightResidualBounds
import all Erdos699.EightResidualBounds
import all Erdos699.EightCyclicClasses

/-!
# Unrestricted exclusion of the order 2071

The nonlinear upper estimates and the degree-125 lower estimate
contradict one another at every possible height. Translate the
position statement to an explicit arithmetic progression and remove
it from the cover of the exceptional rows.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192

theorem order2071 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨2,0,7,1⟩) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  exact Seven2071.impossible hij hj hbad ht hd (by rw [hw]; decide)

theorem progression2071 {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 468882) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  apply hbad
  apply order2071 hij hj
  unfold residues
  rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000), hr]
  decide

def rowClasses77 : List ℕ := rowClasses78.filter fun a => decide (a ≠ 468882)

def placements77 : List Quad := rowClasses77.map fun a => residues a 3

theorem rowClasses77_check :
    rowClasses77.length = 77 ∧ rowClasses77.Nodup ∧ 468882 ∉ rowClasses77 ∧
    (∀ a ∈ rowClasses77, a < 9261000) ∧ ⟨2,0,7,1⟩ ∉ placements77 := by
  decide +kernel

theorem placements77_length : placements77.length = 77 := by
  rw [placements77, List.length_map, rowClasses77_check.1]

section Consequences

private theorem cover77 {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    n % 9261000 ∈ rowClasses77 ∧ residues n k ∈ placements77 := by
  obtain ⟨h₁,h₂⟩ := cover78 hij hj hbad hk hk'
  obtain ⟨a,ha,he⟩ := List.mem_map.mp h₂
  have hne : a ≠ 468882 := by
    rintro rfl
    exact hbad (order2071 hij hj ((reduce_to_cubes hk he).trans (by decide)))
  exact ⟨List.mem_filter.mpr ⟨h₁,decide_eq_true (fun h => hbad
    (progression2071 (by decide) hij hj h))⟩,
    List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true hne⟩,he⟩⟩

/-- For all columns from seven onwards a single test modulo 9,261,000 suffices. -/
theorem outside_row_classes77_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses77) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hc (cover77 hij hj hbad le_rfl (by decide)).1

/-- At most 77 exceptional rows in any half-open interval of length `210^k`. -/
theorem rows_in_block77_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 77 := by
  refine le_trans ?_ (placements77.toFinset_card_le.trans_eq placements77_length)
  refine Finset.card_le_card_of_injOn (fun n => residues n k) ?_ ?_
  · intro n hn
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact List.mem_toFinset.mpr (cover77 hij hj h hk hk').2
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
theorem scaled_count77_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 77 := by
  have h8 (n : ℕ) (hn : n ∈ s) : n < 2^(100000000 * 2^t) ∧
      ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
        ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨hu,i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨hu,j,hij,hj,h⟩
  rw [← placements77_length]
  refine count_scaled_classes t placements77 ?_ h8
  intro n hn
  obtain ⟨_,j,hij,hj,h⟩ := h8 n hn
  exact (cover77 hij hj h le_rfl (by decide)).2

end Consequences
end Erdos699.CyclicEight
