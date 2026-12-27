module

public import Erdos699.EightCyclicClosure
public import Erdos699.EightChainCount
public import Erdos699.EightProfileCount
public import Erdos699.EightUniform

/-!
# Row classes after exclusion of the repeated placement

The same list of 78 placements covers every admissible precision. Consequently
the count in a block and the absolute count both concern distinct rows, even
when the two column indices vary from row to row.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192

/-- Least representatives modulo `210^3` after deleting the repeated placement. -/
def rowClasses78 : List ℕ := rowClasses.filter fun a => decide (a ≠ 7745626)

def placements78 : List Quad := rowClasses78.map fun a => residues a 3

theorem rowClasses78_check :
    rowClasses78.length = 78 ∧ rowClasses78.Nodup ∧ 7745626 ∉ rowClasses78 ∧
    (∀ a ∈ rowClasses78, a < 9261000) ∧
    (∀ w ∈ placements78, ¬hasCollision w) := by
  decide +kernel

theorem placements78_length : placements78.length = 78 := by
  rw [placements78, List.length_map, rowClasses78_check.1]

private theorem reduce_to_cubes {n a k : ℕ} (hk : 3 ≤ k)
    (he : residues a 3 = residues n k) : residues n 3 = residues a 3 := by
  have step (p : ℕ) (hp : a % p^3 = n % p^k) : n % p^3 = a % p^3 := by
    rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p hk), ← hp, Nat.mod_mod]
  unfold residues
  rw [step 2 (congrArg Quad.a he), step 3 (congrArg Quad.b he),
    step 5 (congrArg Quad.c he), step 7 (congrArg Quad.d he)]

section Consequences

private theorem cover78 {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    n % 9261000 ∈ rowClasses78 ∧ residues n k ∈ placements78 := by
  obtain ⟨a,ha,he⟩ := List.mem_map.mp
    (rowClasses_check.2.2.2 _ (residues_mem hij hj hbad hk hk'))
  have hc := reduce_to_cubes hk he
  have hne : a ≠ 7745626 := by
    intro h
    apply hbad
    apply repeated_placement hij hj
    rw [hc,h]
    decide
  have hmem : a ∈ rowClasses78 := List.mem_filter.mpr ⟨ha,decide_eq_true hne⟩
  have hmod : n % 9261000 = a % 9261000 := congruent_of_residues hc
  rw [hmod, Nat.mod_eq_of_lt (rowClasses_check.2.2.1 a ha)]
  exact ⟨hmem,List.mem_map.mpr ⟨a,hmem,he⟩⟩

/-- For all columns from seven onwards a single test modulo 9,261,000 suffices. -/
theorem outside_row_classes78_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses78) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hc (cover78 hij hj hbad le_rfl (by decide)).1

/-- Absolute bound on the number of exceptional rows across all columns from seven. -/
theorem exceptional_count78_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 300846 := by
  have h8 (n : ℕ) (hn : n ∈ s) : ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨j,hij,hj,h⟩
  have hm (n : ℕ) (hn : n ∈ s) : residues n 3 ∈ placements78 := by
    obtain ⟨j,hij,hj,h⟩ := h8 n hn
    exact (cover78 hij hj h le_rfl (by decide)).2
  have hu := count_with_profiles placements78 hm h8
  rw [placements78_length] at hu
  exact hu

/-- At most 78 exceptional rows in any half-open interval of length `210^k`. -/
theorem rows_in_block78_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 78 := by
  refine le_trans ?_ (placements78.toFinset_card_le.trans_eq placements78_length)
  refine Finset.card_le_card_of_injOn (fun n => residues n k) ?_ ?_
  · intro n hn
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact List.mem_toFinset.mpr (cover78 hij hj h hk hk').2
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
theorem scaled_count78_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 78 := by
  have h8 (n : ℕ) (hn : n ∈ s) : n < 2^(100000000 * 2^t) ∧
      ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
        ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨hu,i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨hu,j,hij,hj,h⟩
  rw [← placements78_length]
  refine count_scaled_classes t placements78 ?_ h8
  intro n hn
  obtain ⟨_,j,hij,hj,h⟩ := h8 n hn
  exact (cover78 hij hj h le_rfl (by decide)).2

end Consequences
end Erdos699.CyclicEight
