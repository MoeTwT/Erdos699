module

public import Erdos699.EightAffinePair
public import Erdos699.EightMixedPair
public import Erdos699.EightMixedCount
public import Erdos699.EightUniform

/-!
# A count independent of the number of placements

The profile is the only class label. The affine determinant bounds
the product for every pair of primes, even for different placements.
Together with interpolation at independent pairs of offsets, this
removes the factor counting the placements from the absolute bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Affine
open Nine
set_option maxHeartbeats 2500000

theorem separation {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (he : pairedProfile (levels n) = pairedProfile (levels m)) :
    n^16 ≤ m^13 := by
  by_contra! hclose
  obtain ⟨p,hp,q,hq,hpq,h⟩ := profile_pair_strong hij hj hbad hik hk hbad' hlt he hclose
  exact h.not_ge ((product_le hij hj hbad hik hk hbad' hlt hp hq hpq).trans
    (Nat.mul_le_mul_right _ (by decide : 14 ≤ 21)))

theorem count {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 15979 := by
  refine mixed_count_of_growth (by decide : 0 < 13) (by decide : 394*13^29 ≤ 16^29) ?_ hbad
  intro n hn m hm hlt he
  obtain ⟨j,hij,hj,h⟩ := hbad n hn
  obtain ⟨k,hik,hk,h'⟩ := hbad m hm
  exact separation hij hj h hik hk h' hlt he

theorem count_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 15979 := by
  apply count
  intro n hn
  obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
  obtain rfl := failure_ge_seven hi hij hj h
  exact ⟨j,hij,hj,h⟩

end Erdos699.Peaks.Eight.Affine
