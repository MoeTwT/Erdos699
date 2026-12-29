module

public import Erdos699.EightWideReduction
public import Erdos699.EightWideTest7
public import Erdos699.EightWideTest8

/-!
# Excluding twenty-one strong marks

The four finite section checks exhaust the possibilities furnished by
the contact estimates for arbitrary n and j. No search bound on n or j
is involved.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open ShortSpan
open Solo (strongCount)

set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Wide

theorem no_seven {w : Grid} (h : Candidate 7 w) (hf : front w.r3 = true) : False :=
  h.reject (fastOccupied_of_rapid (h.test hf (p:=rapidOccupied 7) checked7))

theorem no_eight {w : Grid} (h : Candidate 8 w) (hf : front w.r3 = true) : False :=
  h.reject (fastOccupied_of_rapid (h.test hf (p:=rapidOccupied 8) checked8))

end Wide

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem twenty_two_strong : 22 ≤ strongCount n j := by
  by_contra! h
  obtain ⟨w,hf,h7|h8⟩ := Wide.remaining hij hj hbad hr (Nat.le_of_lt_succ h)
  · exact Wide.no_seven h7 hf
  · exact Wide.no_eight h8 hf

theorem not_twenty_one : strongCount n j ≠ 21 :=
  (show 21 < strongCount n j from twenty_two_strong hij hj hbad hr).ne'

omit hr in
theorem not_twenty_one_5102 (h : residues n 3 = ⟨5,1,0,2⟩) : strongCount n j ≠ 21 :=
  not_twenty_one hij hj hbad (Or.inr (Or.inl h))

end Erdos699.Peaks.Eight.Quint
