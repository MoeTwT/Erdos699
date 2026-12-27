module

public import Erdos699.EightFirst
public import Erdos699.EightPoly1430
public import Erdos699.EightClips1430Bound

/-!
# Exclude the assignment 1, 4, 3, 0 at the primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

theorem no_1430 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : pos 2 = 1) (h3 : pos 3 = 4) (h5 : pos 5 = 3) (h7 : pos 7 = 0) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P1430Case142.witness hij hj
  have h := numerical (M:=476) (E:=186) (C:=7101) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hs := Clips.For1430.upper (large hij hj hbad) (by omega)
  simp only [Clips.For1430.weights, Quad.dot, levels, Quad.pack] at hs
  have hm2 : P1430Case142.m (pos 2) = 76 :=
    (congrArg P1430Case142.m h2).trans (by decide)
  have hm3 : P1430Case142.m (pos 3) = 38 :=
    (congrArg P1430Case142.m h3).trans (by decide)
  have hm5 : P1430Case142.m (pos 5) = 52 :=
    (congrArg P1430Case142.m h5).trans (by decide)
  have hm7 : P1430Case142.m (pos 7) = 89 :=
    (congrArg P1430Case142.m h7).trans (by decide)
  simp only [Quad.map, Quad.pack, Quad.dot, Quad.sum, hm2, hm3, hm5, hm7] at h
  omega

end Erdos699.Peaks.Eight
