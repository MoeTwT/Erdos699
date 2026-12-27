module

public import Erdos699.EightFirst
public import Erdos699.EightPoly1043
public import Erdos699.EightPoly1034
public import Erdos699.EightClips1043Bound

/-!
# Exclude the assignment 1, 0, 4, 3 at the primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

theorem no_1043 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : pos 2 = 1) (h3 : pos 3 = 0) (h5 : pos 5 = 4) (h7 : pos 7 = 3) : False := by
  have lower0 : 140999500 < Clips.For1043.weights.dot (levels n) := by
    obtain ⟨F,hF,hb,hv⟩ := P1043Case108.witness hij hj
    have h := numerical (M:=361) (E:=141) (C:=5029) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    have he : (Quad.pack pos).map P1043Case108.m = Clips.For1043.weights := by
      have hy : Quad.pack pos = ⟨1,0,4,3⟩ := by simp [Quad.pack, h2, h3, h5, h7]
      exact congrArg (fun q : Quad => q.map P1043Case108.m) hy
    rw [he] at h
    have hc : Clips.For1043.weights.sum + 5029/100 < 500 := by decide +kernel
    omega
  have lower1 : 136999500 < Clips.For1043.side0.dot (levels n) := by
    obtain ⟨F,hF,hb,hv⟩ := P1034Case102.witness hij hj
    have h := numerical (M:=343) (E:=137) (C:=5194) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    have he : (Quad.pack pos).map P1034Case102.m = Clips.For1043.side0 := by
      have hy : Quad.pack pos = ⟨1,0,4,3⟩ := by simp [Quad.pack, h2, h3, h5, h7]
      exact congrArg (fun q : Quad => q.map P1034Case102.m) hy
    rw [he] at h
    have hc : Clips.For1043.side0.sum + 5194/100 < 500 := by decide +kernel
    omega
  exact (not_lt_of_ge (Clips.For1043.upper (large hij hj hbad) (by omega) lower1)) lower0

end Erdos699.Peaks.Eight
