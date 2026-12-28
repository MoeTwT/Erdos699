module

public import Erdos699.EightOrders68
public import Erdos699.EightOrdTwoAC
public import Erdos699.EightShortCross
import all Erdos699.EightResidualBounds

/-!
# The union of 0612 and 0216 contains at most one exceptional row

The bound concerns distinct rows, without an upper cutoff on n.
It also applies if the two failures have different second indices.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine ShortSpan
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

theorem pair_bounds {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : placement (residues n 3)) :
    BandBounds (levels n) ∧ 1475000 ≤ (levels n).a + (levels n).c := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad (rfl : residues n 3 = residues n 3)
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  rw [hw] at hin
  rcases hr with r|r
  · rw [r] at hw hin
    have hx := Ord0612.levels_lower hij hj hbad ht hd hw hin
    have hy := Ord0612.levels_subsets hij hj hbad ht hd hw hin
    refine ⟨?_, Ord0612.levels_ac hij hj hbad ht hd hw hin⟩
    clear * - hx hy
    unfold BandBounds
    omega
  · rw [r] at hw hin
    have hx := Ord0216.levels_lower hij hj hbad ht hd hw hin
    have hy := Ord0216.levels_subsets hij hj hbad ht hd hw hin
    refine ⟨?_, Ord0216.levels_ac hij hj hbad ht hd hw hin⟩
    clear * - hx hy
    unfold BandBounds
    omega

theorem order0216_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨0,2,1,6⟩) : 2^475000000 ≤ n := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ := by rw [hw]; decide
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  rw [hw] at hin
  have hx := Ord0216.levels_lower hij hj hbad ht hd hw hin
  exact SumSharp.height_of_two_three hin.large hin.hn14
    (lt_of_lt_of_le (by decide : 610000 < 700000) hx.1)
    (lt_of_lt_of_le (by decide : 610000 < 630000) hx.2.1)

theorem orders_unique {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr : placement (residues n 3)) (hs : placement (residues m 3)) : n = m := by
  have hx := pair_bounds hij hj hbad hr
  have hy := pair_bounds hik hk hbad' hs
  rcases lt_trichotomy n m with h|h|h
  · exact (unique_pair hij hj hbad hik hk hbad' hr hs hx.1 hy.1 hx.2 h).elim
  · exact h
  · exact (unique_pair hik hk hbad' hij hj hbad hs hr hy.1 hx.1 hy.2 h).elim

private theorem in_pair {n : ℕ} (hr : n % 9261000 = 143376 ∨ n % 9261000 = 6376376) :
    placement (residues n 3) := by
  unfold residues
  rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000)]
  rcases hr with h|h
  · rw [h]; exact Or.inl (by decide)
  · rw [h]; exact Or.inr (by decide)

theorem two_residues_unique {n m i j u v : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hn : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hu : 7 ≤ u) (huv : u < v) (hv : v ≤ m/2)
    (hm : ¬∃ p : ℕ, p.Prime ∧ u ≤ p ∧ p ∣ Nat.gcd (m.choose u) (m.choose v))
    (hr : n % 9261000 = 143376 ∨ n % 9261000 = 6376376)
    (hs : m % 9261000 = 143376 ∨ m % 9261000 = 6376376) : n = m := by
  obtain rfl := failure_ge_seven hi hij hj hn
  obtain rfl := failure_ge_seven hu huv hv hm
  exact orders_unique hij hj hn huv hv hm (in_pair hr) (in_pair hs)

theorem two_residues_count {s : Finset ℕ}
    (hr : ∀ n ∈ s, n % 9261000 = 143376 ∨ n % 9261000 = 6376376)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro n hn m hm
  obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
  obtain ⟨u,v,hu,huv,hv,g⟩ := hbad m hm
  exact two_residues_unique hi hij hj h hu huv hv g (hr n hn) (hr m hm)

end Erdos699.CyclicEight
