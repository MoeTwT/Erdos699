module

public import Erdos699.EightTripleUnique
public import Erdos699.EightTwoCount
public import Erdos699.Eight025Powers

/-!
# Three placements giving at most one exceptional row

The argument allows different witnessing second indices in different rows.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Finset Erdos699.Peaks.Eight Erdos699.Peaks.Nine ShortSpan

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000


abbrev InTriple (r : ℕ) : Prop := r = 8419626 ∨ r = 5303125 ∨ r = 1377
abbrev InPair (r : ℕ) : Prop := r = 143376 ∨ r = 6376376

theorem triple_placement {n : ℕ} (hr : InTriple (n % 9261000)) :
    Three.placement (residues n 3) := by
  unfold residues
  rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000)]
  rcases hr with h|h|h
  · rw [h]; exact Or.inl (by decide)
  · rw [h]; exact Or.inr (Or.inl (by decide))
  · rw [h]; exact Or.inr (Or.inr (by decide))

theorem three_residues_unique {n m i j u v : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hn : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hu : 7 ≤ u) (huv : u < v) (hv : v ≤ m/2)
    (hm : ¬∃ p : ℕ, p.Prime ∧ u ≤ p ∧ p ∣ Nat.gcd (m.choose u) (m.choose v))
    (hr : InTriple (n % 9261000)) (hs : InTriple (m % 9261000)) : n = m := by
  obtain rfl := failure_ge_seven hi hij hj hn
  obtain rfl := failure_ge_seven hu huv hv hm
  exact Three.unique hij hj hn huv hv hm (triple_placement hr) (triple_placement hs)

theorem three_residues_count {s : Finset ℕ}
    (hr : ∀ n ∈ s, InTriple (n % 9261000))
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro n hn m hm
  obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
  obtain ⟨u,v,hu,huv,hv,g⟩ := hbad m hm
  exact three_residues_unique hi hij hj h hu huv hv g (hr n hn) (hr m hm)

/-- A class is settled when every row in it satisfies the original
common-prime conclusion for all admissible indices starting at seven. -/
def GoodClass (r : ℕ) : Prop :=
  ∀ n i j : ℕ, n % 9261000 = r → 7 ≤ i → i < j → j ≤ n/2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

private theorem other_classes {a b : ℕ} (ha : InTriple a) (hb : InTriple b)
    (hne : a ≠ b) (h : ¬GoodClass a) : GoodClass b := by
  intro m u v hs hu huv hv
  by_contra hm
  apply h
  intro n i j hr hi hij hj
  by_contra hn
  have eq := three_residues_unique hi hij hj hn hu huv hv hm
    (hr.symm ▸ ha) (hs.symm ▸ hb)
  exact hne (hr.symm.trans ((congrArg (· % 9261000) eq).trans hs))

/-- At least two whole classes are settled. The disjunction does not
determine which class, if any, contains the exceptional row. -/
theorem two_of_three :
    (GoodClass 8419626 ∧ GoodClass 5303125) ∨
    (GoodClass 8419626 ∧ GoodClass 1377) ∨
    (GoodClass 5303125 ∧ GoodClass 1377) := by
  by_cases a : GoodClass 8419626
  · by_cases b : GoodClass 5303125
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr (Or.inl ⟨a,other_classes (by decide) (by decide) (by decide) b⟩)
  · exact Or.inr (Or.inr ⟨other_classes (by decide) (by decide) (by decide) a,
      other_classes (by decide) (by decide) (by decide) a⟩)

set_option exponentiation.threshold 1000000000 in
theorem three_short_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : InTriple (n % 9261000)) (hl : n < 2^500000000) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  refine hl.not_ge (high_height hij hj hbad ?_)
  have h := triple_placement hr
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

end Erdos699.CyclicEight
