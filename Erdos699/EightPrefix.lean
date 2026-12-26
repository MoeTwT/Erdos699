module

public import Erdos699.EightDouble
public import Erdos699.EightEarlyJoint
public import Erdos699.EightPoly36
public import Erdos699.EightPoly72

/-!
# Three occupied positions among the first four

The two polynomial witnesses have weights 5k, 5k, 3k, 3k on
the indicated positions, with k = 7 or k = 3. The upper bound
on three times the total level plus twice any pair rules out
both cases, without imposing a bound on the row number.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset Nine

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

theorem two_or_three {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    ∃ p ∈ indices 8, pos p = 2 ∨ pos p = 3 := by
  rcases layouts hij hj hbad ht hd with h | ⟨hi,t,ht5,ht8,he⟩
  · exact h
  have hJ : ∀ p ∈ indices 8, ∀ q ∈ indices 8, p ≠ q →
      3*(levels n).sum + 2*(low 9 1000000 n p + low 9 1000000 n q) ≤ 12272902 :=
    fun _ hp _ hq hne => pair_joint (large hij hj hbad) (by omega) hp hq hne
  exfalso
  by_cases h : t = 5
  · subst t
    have hu := double_upper (m:=P72.m) (k:=7) hij hj hbad ht hd hi he hJ
      (by decide) (by decide) (by decide) (by decide)
    obtain ⟨F,hF,hb,hv⟩ := P72.witness hij hj
    have hl := numerical (M:=242) (E:=86) (C:=3034) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    omega
  · have hm : P36.m t ≤ 3*3 := by
      rcases (show t = 6 ∨ t = 7 by omega) with rfl|rfl <;> decide
    have hu := double_upper (m:=P36.m) (k:=3) hij hj hbad ht hd hi he hJ
      (by decide) (by decide) (by decide) hm
    obtain ⟨F,hF,hb,hv⟩ := P36.witness hij hj
    have hl := numerical (M:=111) (E:=37) (C:=1333) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    omega

end Erdos699.Peaks.Eight
