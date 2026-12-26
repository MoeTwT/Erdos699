module

public import Erdos699.SevenJet120A
public import Erdos699.SevenForestWeight
import all Erdos699.SevenForestWeight

/-!
# Weighted peak bound at positions (1,2,0)

The interpolation product has degree 302 and the sum of the seven row
multiplicities is 500.
-/

@[expose] public section
namespace Erdos699.Seven.Forest

set_option exponentiation.threshold 1000000

theorem weight120A {n j a b c d N T : ℕ}
    (hn : 2^N ≤ n) (hT : 6066*d ≤ N*T)
    (hij : 7 < j) (hj : j ≤ n/2)
    (hb : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    (hu : a < 7) (hv : b < 7) (hw : c < 7) (hs : AtSlots n a b c) :
    198*d ≤ T + m120A a*level d n 2 + m120A b*level d n 3 + m120A c*level d n 5 := by
  obtain ⟨pos,ht,hd,h2,h3,h5⟩ := route hu hv hw hs
  obtain ⟨F,hF,hB,hv'⟩ := poly120A hij hj hb
  have h := weight_bound_scaled (M := 500) (m := m120A) hn (by omega)
    (by decide +kernel) (by decide) hF hB (by decide) hT hv' ht hd
  rw [terms, h2, h3, h5] at h
  omega

end Erdos699.Seven.Forest
