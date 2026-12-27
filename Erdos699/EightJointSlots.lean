module

public import Erdos699.EightProductCore

/-!
# Using joint bounds at four prescribed positions

A partial assignment on 2, 3, 5 and 7 extends to a full choice of
positions by locating every remaining power independently.  This lets
the same quadratic estimate apply to several position patterns.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointSlots
open Slots Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

structure Input (n : ℕ) (w : Quad) : Prop where
  large : 2^100000000 ≤ n
  hn14 : 14 ≤ n
  small : w.LE ⟨7,7,7,7⟩
  h2 : top n 9 2 ∣ n-w.a
  h3 : top n 9 3 ∣ n-w.b
  h5 : top n 9 5 ∣ n-w.c
  h7 : top n 9 7 ∣ n-w.d

theorem input {n j : ℕ} {w : Quad} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hs : w.LE ⟨7,7,7,7⟩) (h2 : top n 8 2 ∣ n-w.a) (h3 : top n 8 3 ∣ n-w.b)
    (h5 : top n 8 5 ∣ n-w.c) (h7 : top n 8 7 ∣ n-w.d) : Input n w := by
  refine ⟨large hij hj hbad, by omega, hs, ?_, ?_, ?_, ?_⟩
  · exact ninth_dvd hij hj hbad (by decide) (Nat.lt_succ_of_le hs.1) h2
  · exact ninth_dvd hij hj hbad (by decide) (Nat.lt_succ_of_le hs.2.1) h3
  · exact ninth_dvd hij hj hbad (by decide) (Nat.lt_succ_of_le hs.2.2.1) h5
  · exact ninth_dvd hij hj hbad (by decide) (Nat.lt_succ_of_le hs.2.2.2) h7

def assign (w : Quad) (other : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p = 2 then w.a else if p = 3 then w.b else if p = 5 then w.c
  else if p = 7 then w.d else other p

theorem Input.joint {n : ℕ} {w : Quad} (hn : Input n w) (r : Joint)
    (hr : r.numeric 1000000 100000000) (hc : r.seed.common)
    (ha : ∀ other, r.applicable (assign w other)) :
    r.holds (low 9 1000000 n) := by
  choose other ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  have valid (p : ℕ) : assign w other p < 9 ∧ top n 9 p ∣ n-assign w other p := by
    obtain ⟨h2,h3,h5,h7⟩ := hn.small
    unfold assign
    split
    · subst p
      exact ⟨lt_of_le_of_lt h2 (by decide), hn.h2⟩
    split
    · subst p
      exact ⟨lt_of_le_of_lt h3 (by decide), hn.h3⟩
    split
    · subst p
      exact ⟨lt_of_le_of_lt h5 (by decide), hn.h5⟩
    split
    · subst p
      exact ⟨lt_of_le_of_lt h7 (by decide), hn.h7⟩
    exact ⟨ht p,hd p⟩
  exact r.soundAt hn.large (by decide) ((show 9 ≤ 14 by decide).trans hn.hn14)
    (fun p => (valid p).1) (fun p => (valid p).2) hr hc (ha other)

/-- Trade one copy of each of two capped terms for their constant caps.
This reduces the coefficient of the squared term from two to one. -/
theorem reduce_square {b c d x y z C u v w K : ℕ}
    (h : min c y + min d z + min (2*b) x < C)
    (hv : v ≤ y) (hw : w ≤ z) (hk : C + v + w + (2*u-x) ≤ 2*K) :
    min b u + min c v + min d w < K := by
  have hb : 2 * min b u ≤ min (2*b) x + (2*u-x) := by omega
  have hc : min c v ≤ min c y := min_le_min le_rfl hv
  have hd : min d w ≤ min d z := min_le_min le_rfl hw
  omega

end Erdos699.Peaks.Eight.JointSlots
