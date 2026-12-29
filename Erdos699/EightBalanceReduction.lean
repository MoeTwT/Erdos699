module

public import Erdos699.EightSweepBridge
public import Erdos699.EightGeoDecic
public import Erdos699.EightBalanceNonic
public import Erdos699.EightBalanceQuintic
public import Erdos699.EightSweepTest6
import all Erdos699.EightFiveSection

/-!
# The two remaining section checks

Contact forces exact orders on the free sections. The auxiliary
intersection inequalities eliminate degrees nine and ten when there
are 22 strong marks. The lower-degree argument is independent of the
number of marks.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Balance
open MvPolynomial ShortSpan Wide
open Solo (strongCount)

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem low_exclusion (h7 : Sweep.verified 7) (h8 : Sweep.verified 8)
    {F : Biv} {μ : GridPt → ℕ} (c : PrimeCurve n j F μ) (hd : F.totalDegree ≤ 8) : False := by
  apply Sweep.exclude hij hj hbad hr c hd
  have lo := c.lo
  rcases (show F.totalDegree = 6 ∨ F.totalDegree = 7 ∨ F.totalDegree = 8 by omega) with h|h|h
  · rw [h]
    exact Sweep.checked6
  · rw [h]
    exact h7
  · rw [h]
    exact h8

theorem exclude_twenty_two (h7 : Sweep.verified 7) (h8 : Sweep.verified 8)
    (hc : strongCount n j = 22) : False := by
  obtain ⟨F,μ,c⟩ := curve_exists hij hj hbad hr hc (fun _ => quintic_zero hij hj hbad hr)
  have hf (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) := free_full hij hj hbad hr c ht
  have ho := occupied_more hij hj hbad hr c hc
  have hi := c.hi
  rcases (show F.totalDegree ≤ 8 ∨ F.totalDegree = 9 ∨ F.totalDegree = 10 by omega) with h|h|h
  · exact low_exclusion hij hj hbad hr h7 h8 c h
  · rw [h] at hf ho
    exact no_nine hij hj hbad hr hc c.prime h c.lower c.pos hf ho
      (origin hij hj hbad hr c (by omega) h.le)
  · rw [h] at hf ho
    exact Geo.no_ten hij hj hbad hr hc c.prime h c.lower hf ho

end Erdos699.Peaks.Eight.Quint.Balance
