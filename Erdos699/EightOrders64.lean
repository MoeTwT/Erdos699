module

public import Erdos699.EightJointLocal
public import Erdos699.EightSpanCrossUnique

/-!
# At most 64 placements at index eight

The same choice among the five special placements works for all rows,
all second indices, and all precisions from three through 1,500,000.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Finset Erdos699.Peaks.Eight JointForm SplitSieve Erdos699.Peaks.Nine

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem joint_unique : JointUnique :=
  fun h g => five_unique h.1 h.2.1 h.2.2 g.1 g.2.1 g.2.2

theorem cover64 : ∃ a, InFive a ∧ RowCover (classes64 a) := joint_unique.cover

theorem five_count {s : Finset ℕ}
    (hr : ∀ n ∈ s, InFive (n % 9261000))
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 1 := by
  refine joint_unique.rows ?_ hr
  intro n hn
  obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
  obtain rfl := failure_ge_seven hi hij hj h
  exact ⟨j,hij,hj,h⟩

theorem rows_in_block64_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 64 := by
  obtain ⟨u,hu,h⟩ := cover64
  exact (h.in_block hk hk' hbox hbad).trans_eq (tables64_check hu).1

theorem five_triples {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ u ∈ T, exceptional u) (hp : ∀ u ∈ T, InFive (u.1 % 9261000)) : T.card ≤ 12 :=
  joint_unique.five_triples hT hp

private theorem total {T : Finset (ℕ × ℕ × ℕ)} (hT : ∀ u ∈ T, exceptional u) :
    T.card ≤ ∑ n ∈ T.image Prod.fst, cap (residues n 3) :=
  fiber_sum hT _ fun _ _ _ h => by_placement h

theorem counts_in_block {T : Finset (ℕ × ℕ × ℕ)} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ u ∈ T, a ≤ u.1 ∧ u.1 < a + 210^k) (hT : ∀ u ∈ T, exceptional u) :
    (T.image Prod.fst).card ≤ 64 ∧ T.card ≤ 1448 := by
  have h := joint_unique.block (a:=a) hk hk' (by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact hbox u hu) (into_rows hT)
  exact ⟨h.1, (total hT).trans h.2⟩

theorem scaled_counts {T : Finset (ℕ × ℕ × ℕ)} (t : ℕ)
    (hbox : ∀ u ∈ T, u.1 < 2^(100000000*2^t)) (hT : ∀ u ∈ T, exceptional u) :
    (T.image Prod.fst).card ≤ 63*((137*t+107)/100)+1 ∧
    T.card ≤ 1436*((137*t+107)/100)+12 := by
  have h := joint_unique.scaled t (by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact hbox u hu) (into_rows hT)
  exact ⟨h.1, (total hT).trans h.2⟩

end Erdos699.CyclicEight
