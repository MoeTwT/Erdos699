module

public import Erdos699.EightFirst
public import Erdos699.EightPoly5130
public import Erdos699.EightCap5130

/-!
# Exclude the assignments 5031 and 5130 at the primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

theorem no_5130 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : pos 2 = 5) (h3 : pos 3 = 1) (h5 : pos 5 = 3) (h7 : pos 7 = 0) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P5130Case130.witness hij hj
  have h := numerical (M:=480) (E:=182) (C:=6373) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hs := Grid.For5130.upper (large hij hj hbad) (by omega)
  simp only [Grid.For5130.Result, levels, Quad.pack] at hs
  have hm2 : P5130Case130.m (pos 2) = 37 :=
    (congrArg P5130Case130.m h2).trans (by decide)
  have hm3 : P5130Case130.m (pos 3) = 70 :=
    (congrArg P5130Case130.m h3).trans (by decide)
  have hm5 : P5130Case130.m (pos 5) = 56 :=
    (congrArg P5130Case130.m h5).trans (by decide)
  have hm7 : P5130Case130.m (pos 7) = 82 :=
    (congrArg P5130Case130.m h7).trans (by decide)
  simp only [Quad.map, Quad.pack, Quad.dot, Quad.sum, hm2, hm3, hm5, hm7] at h
  omega

theorem no_5031_from_5130 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : pos 2 = 5) (h3 : pos 3 = 0) (h5 : pos 5 = 3) (h7 : pos 7 = 1) : False := by
  obtain ⟨F,hF,hb,hv⟩ := P5130Case130.witness hij hj
  have h := numerical (M:=480) (E:=182) (C:=6373) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hs := Grid.For5130.upper (large hij hj hbad) (by omega)
  simp only [Grid.For5130.Result, levels, Quad.pack] at hs
  have hm2 : P5130Case130.m (pos 2) = 37 :=
    (congrArg P5130Case130.m h2).trans (by decide)
  have hm3 : P5130Case130.m (pos 3) = 82 :=
    (congrArg P5130Case130.m h3).trans (by decide)
  have hm5 : P5130Case130.m (pos 5) = 56 :=
    (congrArg P5130Case130.m h5).trans (by decide)
  have hm7 : P5130Case130.m (pos 7) = 70 :=
    (congrArg P5130Case130.m h7).trans (by decide)
  simp only [Quad.map, Quad.pack, Quad.dot, Quad.sum, hm2, hm3, hm5, hm7] at h
  omega

end Erdos699.Peaks.Eight
