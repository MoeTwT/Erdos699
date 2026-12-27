module

public import Erdos699.EightFirst
public import Erdos699.EightPoly3150
public import Erdos699.EightCap3150

/-!
# Exclude the assignment 3, 1, 5, 0 at the primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

theorem no_3150 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : pos 2 = 3) (h3 : pos 3 = 1) (h5 : pos 5 = 5) (h7 : pos 7 = 0) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P3150Case172.witness hij hj (large hij hj hbad)
  have h := numerical (M:=622) (E:=234) (C:=9700) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hs := Grid.For3150.upper (large hij hj hbad) (by omega)
  simp only [Grid.For3150.Result, levels, Quad.pack] at hs
  have hm2 : P3150Case172.m (pos 2) = 73 :=
    (congrArg P3150Case172.m h2).trans (by decide)
  have hm3 : P3150Case172.m (pos 3) = 91 :=
    (congrArg P3150Case172.m h3).trans (by decide)
  have hm5 : P3150Case172.m (pos 5) = 50 :=
    (congrArg P3150Case172.m h5).trans (by decide)
  have hm7 : P3150Case172.m (pos 7) = 102 :=
    (congrArg P3150Case172.m h7).trans (by decide)
  simp only [Quad.map, Quad.pack, Quad.dot, Quad.sum, hm2, hm3, hm5, hm7] at h
  omega

end Erdos699.Peaks.Eight
