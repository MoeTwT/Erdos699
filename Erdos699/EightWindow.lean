module

public import Erdos699.EightEarlySharper
public import Erdos699.EightFirst
public import Erdos699.EightPoly62

/-!
# A third occupied position in the first five rows

After the two compulsory positions 0 and 1, the degree-62 polynomial
forces one of 2, 3 or 4 by the upper bound on the total level.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2000000

theorem middle_occupied {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    : ∃ p ∈ indices 8, 2 ≤ pos p ∧ pos p ≤ 4 := by
  have hs := sum_sharp (large hij hj hbad) (by omega)
  by_contra! h
  obtain ⟨F,hF,hb,hv⟩ := P62.witness hij hj
  have hc := numerical (M:=181) (E:=47) (C:=2076) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hall : ∀ t : Fin 8, (2 ≤ t.val → 4 < t.val) → P62.m t.val = 16 := by decide +kernel
  have hu (p : ℕ) (hp : p ∈ indices 8) : P62.m (pos p) = 16 :=
    hall ⟨pos p,ht p⟩ (h p hp)
  have he : ((Quad.pack pos).map P62.m) = ⟨16,16,16,16⟩ := by
    simp only [Quad.pack, Quad.map, hu 2 (by decide), hu 3 (by decide),
      hu 5 (by decide), hu 7 (by decide)]
  rw [he] at hc
  simp only [Quad.dot, Quad.sum] at hc hs
  omega

end Erdos699.Peaks.Eight
