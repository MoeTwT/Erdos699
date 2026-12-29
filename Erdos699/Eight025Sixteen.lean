module

public import Erdos699.Eight025CubicAbsurd
public import Erdos699.Eight025CubicCount

/-! # Sixteen distinct primes above seven for 5102, 2015 and 1025 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open ShortSpan

theorem sixteen_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    16 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  by_contra! hc
  obtain ⟨t,u,v,w,A,B,C,ho,ha,hb,hc',hw⟩ :=
    triples hij hj hbad hr (Nat.le_of_lt_succ hc)
  exact cubic_absurd hij hj hbad hr ho ha hb (rich_of_supported hc') hw

end Erdos699.Peaks.Eight.Cubic025
