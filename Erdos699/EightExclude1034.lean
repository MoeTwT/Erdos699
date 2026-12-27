module

public import Erdos699.EightFirst
public import Erdos699.EightPoly1034
public import Erdos699.EightClips1034Bound

/-!
# Exclude the assignment 1, 0, 3, 4 at the primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

theorem no_1034 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : pos 2 = 1) (h3 : pos 3 = 0) (h5 : pos 5 = 3) (h7 : pos 7 = 4) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P1034Case102.witness hij hj
  have h := numerical (M:=343) (E:=137) (C:=5194) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hs := Clips.For1034.upper (large hij hj hbad) (by omega)
  simp only [Clips.For1034.weights, Quad.dot, levels, Quad.pack] at hs
  have hm2 : P1034Case102.m (pos 2) = 52 :=
    (congrArg P1034Case102.m h2).trans (by decide)
  have hm3 : P1034Case102.m (pos 3) = 75 :=
    (congrArg P1034Case102.m h3).trans (by decide)
  have hm5 : P1034Case102.m (pos 5) = 34 :=
    (congrArg P1034Case102.m h5).trans (by decide)
  have hm7 : P1034Case102.m (pos 7) = 26 :=
    (congrArg P1034Case102.m h7).trans (by decide)
  simp only [Quad.map, Quad.pack, Quad.dot, Quad.sum, hm2, hm3, hm5, hm7] at h
  omega

end Erdos699.Peaks.Eight
