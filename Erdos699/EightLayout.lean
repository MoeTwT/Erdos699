module

public import Erdos699.EightWindow
public import Erdos699.EightEarlyPositions
public import Erdos699.EightPoly99
public import Erdos699.EightResidues

/-!
# A dichotomy for the occupied rows

Either 2 or 3 is occupied, or the positions are exactly 0, 1, 4
and one of 5, 6, 7. In the second case all positions are distinct.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2500000

theorem outside_four {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    ∃ p ∈ indices 8, 2 ≤ pos p ∧ pos p ≠ 4 := by
  have hs := sum_sharp (large hij hj hbad) (by omega)
  by_contra! h
  obtain ⟨F,hF,hb,hv⟩ := P99.witness hij hj
  have hc := numerical (M:=162) (E:=27) (C:=3009) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hall : ∀ t : Fin 8, (2 ≤ t.val → t.val = 4) → P99.m t.val = 9 := by decide +kernel
  have hu (p : ℕ) (hp : p ∈ indices 8) : P99.m (pos p) = 9 :=
    hall ⟨pos p,ht p⟩ (h p hp)
  have he : ((Quad.pack pos).map P99.m) = ⟨9,9,9,9⟩ := by
    simp only [Quad.pack, Quad.map, hu 2 (by decide), hu 3 (by decide),
      hu 5 (by decide), hu 7 (by decide)]
  rw [he] at hc
  simp only [Quad.dot, Quad.sum] at hc hs
  omega

theorem layouts {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    (∃ p ∈ indices 8, pos p = 2 ∨ pos p = 3) ∨
      (Set.InjOn pos (indices 8) ∧
        ∃ t : ℕ, 5 ≤ t ∧ t < 8 ∧ (indices 8).image pos = {0,1,4,t}) := by
  by_cases he : ∃ p ∈ indices 8, pos p = 2 ∨ pos p = 3
  · exact Or.inl he
  push Not at he
  obtain ⟨p,hp,hl,hu⟩ := middle_occupied hij hj hbad ht hd
  obtain ⟨q,hq,ha,hb⟩ := outside_four hij hj hbad ht hd
  have h4 : pos p = 4 := by have := he p hp; omega
  have h5 : 5 ≤ pos q := by have := he q hq; omega
  have hsub : ({0,1,4,pos q} : Finset ℕ) ⊆ (indices 8).image pos := by
    obtain ⟨a,ha',h0⟩ := zero_occupied hij hj hbad ht hd
    obtain ⟨b,hb',h1⟩ := one_occupied hij hj hbad ht hd
    intro t ht'
    simp only [mem_insert, mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact mem_image.mpr ⟨a,ha',h0⟩
    · exact mem_image.mpr ⟨b,hb',h1⟩
    · exact mem_image.mpr ⟨p,hp,h4⟩
    · exact mem_image_of_mem pos hq
  have hn : (indices 8).card = 4 := by decide +kernel
  have hm : ({0,1,4,pos q} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton]; omega
  have hle := card_image_le (f:=pos) (s:=indices 8)
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have hcard := card_le_card hsub
  exact Or.inr ⟨card_image_iff.mp (by omega), pos q, h5, ht q, heq.symm⟩

theorem seven_position {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    pos 7 < 7 := by
  have hh : 6 ≤ 100 * threshold 7 := by decide
  have he := stable_residue (p:=7) (r:=2) hij hj hbad (by decide) (ht 7) (hd 7)
    (by decide) ((show 7^2 ≤ 2^6 by decide).trans (Nat.pow_le_pow_right (by decide) hh))
  rw [← he]
  exact (row_mod49 hij hj hbad).1

end Erdos699.Peaks.Eight
