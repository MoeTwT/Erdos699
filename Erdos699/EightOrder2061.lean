module

public import Erdos699.EightFourOrderWitness
public import Erdos699.EightFourArchMinor
public import Erdos699.EightFourVerticalSample
public import Erdos699.EightFourComplexTransfer
public import Erdos699.EightOrder2071
import all Erdos699.EightOrder2071
import all Erdos699.EightCyclicClasses
import Mathlib.Tactic.FinCases

/-!
# Unrestricted exclusion of the order 2061

For the same nonzero rational Hankel minor, the finite-place estimates
give a strict lower bound which contradicts the archimedean estimate.
No size restriction on the putative exceptional row remains.
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine
open Erdos699.Peaks.Eight.FourPoint Polynomial

set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192

theorem order2061 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨2,0,6,1⟩) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  obtain ⟨R,hR,_,hu,m,h₀,h₁,h₂,h₃,P,_,hp,e,hq,hstrict⟩ :=
    FourPoint.Local.order_witness hij hj hbad hr
  have hn : 2 ≤ n := by omega
  have hm : ∀ i, 0 < m i := by
    intro i
    fin_cases i <;> simp only [Fin.isValue,Fin.reduceFinMk] <;> omega
  have hdeg : 2*(432*R)+1 < ∑ i, m i := by rw [Fin.sum_univ_four];omega
  obtain ⟨hc,_,he⟩ := complex_transfer hp e
  let D := denominator (fun i => (Arch.pole i:ℂ)) m
  have hne : ((hankel D (P.map (Rat.castHom ℂ)) (432*R)).submatrix id e).det ≠ 0 := by
    unfold D
    rw [he]
    exact_mod_cast hq
  have hb := Arch.minor_log D (P.map (Rat.castHom ℂ)) e hn hR hu h₀ h₁ h₂ h₃
    (Vertical.sample hn hm hdeg hc) hne
  unfold D at hb
  rw [complex_minor_norm] at hb
  exact (not_lt_of_ge hb) hstrict

theorem progression2061 {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 7729506) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  apply hbad
  apply order2061 hij hj
  unfold residues
  rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000), hr]
  decide

def rowClasses76 : List ℕ := rowClasses77.filter fun a => decide (a ≠ 7729506)

def placements76 : List Quad := rowClasses76.map fun a => residues a 3

theorem rowClasses76_check :
    rowClasses76.length = 76 ∧ rowClasses76.Nodup ∧ 7729506 ∉ rowClasses76 ∧
    468882 ∉ rowClasses76 ∧
    (∀ a ∈ rowClasses76, a < 9261000) ∧ ⟨2,0,6,1⟩ ∉ placements76 ∧
    ⟨2,0,7,1⟩ ∉ placements76 := by
  decide +kernel

theorem placements76_length : placements76.length = 76 := by
  rw [placements76, List.length_map, rowClasses76_check.1]

section Consequences

private theorem cover76 {n j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    n % 9261000 ∈ rowClasses76 ∧ residues n k ∈ placements76 := by
  obtain ⟨h₁,h₂⟩ := cover77 hij hj hbad hk hk'
  obtain ⟨a,ha,he⟩ := List.mem_map.mp h₂
  have hne : a ≠ 7729506 := by
    rintro rfl
    exact hbad (order2061 hij hj ((reduce_to_cubes hk he).trans (by decide)))
  exact ⟨List.mem_filter.mpr ⟨h₁,decide_eq_true (fun h => hbad
    (progression2061 (by decide) hij hj h))⟩,
    List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true hne⟩,he⟩⟩

/-- For all columns from seven onwards a single test modulo 9,261,000 suffices. -/
theorem outside_row_classes76_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses76) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hc (cover76 hij hj hbad le_rfl (by decide)).1

/-- At most 76 exceptional rows in any half-open interval of length `210^k`. -/
theorem rows_in_block76_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 76 := by
  refine le_trans ?_ (placements76.toFinset_card_le.trans_eq placements76_length)
  refine Finset.card_le_card_of_injOn (fun n => residues n k) ?_ ?_
  · intro n hn
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact List.mem_toFinset.mpr (cover76 hij hj h hk hk').2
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
theorem scaled_count76_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 76 := by
  have h8 (n : ℕ) (hn : n ∈ s) : n < 2^(100000000 * 2^t) ∧
      ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
        ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨hu,i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨hu,j,hij,hj,h⟩
  rw [← placements76_length]
  refine count_scaled_classes t placements76 ?_ h8
  intro n hn
  obtain ⟨_,j,hij,hj,h⟩ := h8 n hn
  exact (cover76 hij hj h le_rfl (by decide)).2

end Consequences
end Erdos699.CyclicEight
