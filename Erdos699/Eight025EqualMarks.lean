module

public import Erdos699.Eight025SeventeenShape
public import Erdos699.Eight025SingleMark

/-!
# The four occupied rows in the seventeen-mark case

Every occupied row has one actual mark. Each of these marks gives
a grid divisor large enough to force a bounded polynomial value to zero.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 600000

theorem occupied_large {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (h17 : markCount n j ≤ 17)
    (ht : t ∈ ({0,1,2,5} : Finset ℕ)) (hs : s ∈ marks n j t) :
    2^100 < Nat.gcd (n-t) (j-s) := by
  have he := h17.antisymm (seventeen_marks hij hj hbad hr)
  have hc := (equality_shape hij hj hbad hr he).1 t ht
  exact single_mark_large hij hj hbad hr (by simp at ht; omega) hc.le hs

theorem occupied_point {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : markCount n j = 17)
    (ht : t ∈ ({0,1,2,5} : Finset ℕ)) :
    ∃ s : ℕ, marks n j t = {s} ∧ s ≤ t ∧ 2^100 < Nat.gcd (n-t) (j-s) := by
  obtain ⟨s,hs⟩ := card_eq_one.mp ((equality_shape hij hj hbad hr he).1 t ht)
  have hm : s ∈ marks n j t := hs.symm ▸ mem_singleton_self s
  exact ⟨s,hs,mark_le hij hj hbad (by simp at ht; omega) hm,
    occupied_large hij hj hbad hr he.le ht hm⟩

end Erdos699.Peaks.Eight.Quartic025
