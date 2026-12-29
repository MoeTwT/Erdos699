module

public import Erdos699.Eight025QuarticGrid
public import Erdos699.Eight025QuarticBound

/-! # Excluding four unoccupied rows with three large supporting labels each -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025 ShortSpan

theorem quartic_absurd {n j : ℕ} {A B C D : Tri} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (ha : Supported n j 3 A) (hb : Supported n j 4 B)
    (hc : Supported n j 6 C) (hd : Supported n j 7 D) : False :=
  quartic_grid hij hj hbad hr ha hb hc hd
    (first_bound hij hj ha.1 hb.1 hc.1 hd.1)
    (second_bound hij hj ha.1 hb.1 hc.1 hd.1)

end Erdos699.Peaks.Eight.Quartic025
