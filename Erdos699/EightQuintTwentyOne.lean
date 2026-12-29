module

public import Erdos699.EightFiveBridge
public import Erdos699.EightFiveSearch

/-!
# Excluding exactly twenty strong marks at a single candidate

This applies to 5102, 2015 and 1025. The exhaustive step involves
only the four sorted sections and the two possible row-one labels.
The reduction does not impose any upper bound on the candidate.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open ShortSpan Solo

set_option Elab.async false

variable {n j : ℕ}

theorem not_twenty (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : strongCount n j ≠ 20 := by
  intro heq
  obtain ⟨A,B,C,D,u,ha,hb,hc,hd,hu,hlo,hhi,h6,h7,hp,hpass⟩ :=
    candidate_sections hij hj hbad hr heq
  exact Bool.false_ne_true ((FiveScan.impossible ha hb hc hd hu hlo hhi h6 h7 hp).symm.trans hpass)

theorem twenty_one_strong (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 21 ≤ strongCount n j :=
  Nat.succ_le_of_lt (lt_of_le_of_ne (twenty_strong hij hj hbad hr)
    (Ne.symm (not_twenty hij hj hbad hr)))

end Erdos699.Peaks.Eight.Quint
