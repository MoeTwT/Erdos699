module

public import Erdos699.SevenFactors
public import Erdos699.SevenPositions
public import Erdos699.SevenWeighted
public import Erdos699.SevenWeightBound
public import Erdos699.SevenWeightCaps

/-!
# Only two peak patterns remain in the infinite range

The descending ramp bounds the sum of the distinct positions by five.
The only two triples of sum five are ruled out by separate polynomials.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset

set_option exponentiation.threshold 1000000

private def locations (x y z i k : ℕ) : Prop :=
  (x = 0 ∧ y = i ∧ z = k) ∨ (x = 0 ∧ y = k ∧ z = i) ∨
  (x = i ∧ y = 0 ∧ z = k) ∨ (x = k ∧ y = 0 ∧ z = i) ∨
  (x = i ∧ y = k ∧ z = 0) ∨ (x = k ∧ y = i ∧ z = 0)

private theorem order_bound {n i k T : ℕ} {pos m : ℕ → ℕ}
    (hw : all_orders (Ten.level n 7 2) (Ten.level n 7 3) (Ten.level n 7 5)
      (m 0) (m i) (m k) T) (hs : locations (pos 2) (pos 3) (pos 5) i k) :
    (∑ p ∈ indices 7, m (pos p) * Ten.level n 7 p) ≤ T := by
  rw [show indices 7 = {2,3,5} by decide +kernel]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3,5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton]
  unfold all_orders at hw
  rcases hs with ⟨h2,h3,h5⟩ | ⟨h2,h3,h5⟩ | ⟨h2,h3,h5⟩ | ⟨h2,h3,h5⟩ | ⟨h2,h3,h5⟩ | ⟨h2,h3,h5⟩
  all_goals rw [h2,h3,h5]; omega

private instance (x y z i k : ℕ) : Decidable (locations x y z i k) := by
  unfold locations
  infer_instance

private theorem sum_five {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : x+y+z = 5) : locations x y z 1 4 ∨ locations x y z 2 3 := by
  have check : ∀ a b c : Fin 6, a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val →
      a.val+b.val+c.val = 5 → locations a.val b.val c.val 1 4 ∨ locations a.val b.val c.val 2 3 := by
    decide +kernel
  exact check ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ hxy hxz hyz hs

theorem position_sum_four {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    pos 2 + pos 3 + pos 5 ≤ 4 := by
  obtain ⟨h23,h25,h35⟩ := distinct hn hij hj hbad ht hd
  have h5 := position_sum hij hj hn hbad ht hd h23 h25 h35
  by_contra! hf
  obtain ⟨ha,hb⟩ := weight_caps hn
  rcases sum_five h23 h25 h35 (by omega) with hs | hs
  · obtain ⟨F,hF,hbnd,hv⟩ := polyA hij hj hbad
    have hu := order_bound (m := mA) (n := n) (i := 1) (k := 4) ha hs
    have hl := weight_bound (M := 577) (m := mA) hn (by decide +kernel) (by decide)
      hF hbnd hv ht hd
    omega
  · have hr := residue_023 (by omega : 7 ≤ n) hd (by unfold locations at hs; omega)
    obtain ⟨F,hF,hbnd,hv⟩ := polyB hij hj hbad hr
    have hu := order_bound (m := mB) (n := n) (i := 2) (k := 3) hb hs
    have hl := weight_bound (M := 107) (m := mB) hn (by decide +kernel) (by decide)
      hF hbnd hv ht hd
    omega

end Erdos699.Seven
