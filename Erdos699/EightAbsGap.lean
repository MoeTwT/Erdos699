module

public import Erdos699.EightSpacing
public import Erdos699.EightAbsInterp
public import Erdos699.EightAbsHeight
public import Erdos699.EightAbsLocal
public import Erdos699.EightAbsWronskian
import Erdos699.EightAPBridge

/-!
# Two exceptional rows of similar normalized depths cannot be too far apart

A polynomial of degree two in the larger row and weighted degree 2r + ⌊28r/83⌋ − 2 − min(1,⌊r/510⌋)
vanishes at four points with multiplicity r in the first variable.
The prime powers force its first ⌊r/510⌋ + 3 Taylor coefficients to vanish after
specialization. Elimination of the second variable excludes this.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight
open Slots Nine Abs

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

theorem abs_position {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) : n % p^3 < 8 ∧ top n 9 p ∣ n - n % p^3 := by
  obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 8) n p
  have hpr := (Finset.mem_filter.mp hp).2
  have h8 : p ≤ 2^3 := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
  have hh : 3*3 ≤ 100*threshold p := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> decide
  have he : n % p^3 = t := stable_residue hij hj hbad hp ht hd
    (Nat.pow_le_pow_left hpr.two_le 3)
    ((Nat.pow_le_pow_left h8 3).trans ((pow_mul 2 3 3).symm.le.trans
      (Nat.pow_le_pow_right (by decide) hh)))
  rw [he]
  exact ⟨ht, ninth_dvd hij hj hbad hp ht hd⟩

private def primeAt (a : Fin 4) := [2,3,5,7].getD a.val 2

theorem abs_gap {n m j k r : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (heq : residues n 3 = residues m 3)
    (hl : let L := Nine.low 9 1000000 n; let M := Nine.low 9 1000000 m
          2350000 ≤ min (L 2) (M 2) + min (L 3) (M 3) + min (L 5) (M 5) + min (L 7) (M 7))
    (hr : 397 ≤ r) (hlm : n^(r-(3+min 1 (r/510))) ≤ m) (hum : m < n^(r-(2+min 1 (r/510)))) : False := by
  have hp : ∀ a, primeAt a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeAt a)^3
  have hs (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb,hd,hne,hz⟩ := interpolate hr s hs
  have hn1 : 1 < n := by omega
  have hn := large hij hj hbad
  apply wronskian_impossible hr hn hlm hA hB hD ha hb hd hne
  apply jet_dvd
  intro i hi
  have hlower : n^(r-(r/510+3)) ≤ m :=
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn1) (by omega : r-(r/510+3) ≤ r-(3+min 1 (r/510)))).trans hlm
  refine force_zero (r:=r) (Nat.zero_lt_of_lt hn1) hlower hl ?_ hi
    (Abs.height hn hn1 hr hum hA hB hD ha hb hd i)
  intro p hp'
  obtain ⟨a,ha'⟩ : ∃ a : Fin 4, primeAt a = p := by
    rcases four_cases hp' with rfl|rfl|rfl|rfl <;> decide +kernel
  have he : n % p^3 = m % p^3 := by
    rcases four_cases hp' with rfl|rfl|rfl|rfl
    · exact congrArg Quad.a heq
    · exact congrArg Quad.b heq
    · exact congrArg Quad.c heq
    · exact congrArg Quad.d heq
  refine ⟨n % p^3, Nat.mod_le _ _, he.trans_le (Nat.mod_le _ _),
    (abs_position hij hj hbad hp').2, ?_, ?_⟩
  · rw [he]
    exact (abs_position hik hk hbad' hp').2
  · simpa only [s, ha'] using hz a

end Erdos699.Peaks.Eight
