module

public import Erdos699.EightBalanceLines
public import Erdos699.EightProjectedRows

/-! # Upper and lower bounds used in the balanced row exclusions -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Nine Solo ShortSpan
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

structure Bounds26 (x : Quad) : Prop where
  base : Bounds x
  rowA : Hi x ⟨⟨7,4,7,8⟩,18724718⟩
  rowB : Hi x ⟨⟨7,4,7,4⟩,16023745⟩
  rowC : Hi x ⟨⟨8,16,16,9⟩,35184793⟩
  rowD : Hi x ⟨⟨6,9,8,4⟩,19408045⟩
  upperA : Hi x ⟨⟨1,0,0,0⟩,800899⟩
  upperB : Hi x ⟨⟨0,1,0,0⟩,820199⟩
  upperC : Hi x ⟨⟨0,0,1,0⟩,833899⟩
  upperD : Hi x ⟨⟨0,0,0,1⟩,844599⟩
  lowerA : Lo x ⟨⟨1,0,0,0⟩,593500⟩
  lowerD : Lo x ⟨⟨0,0,0,1⟩,622700⟩
  lower87 : Lo x ⟨⟨33,77,91,58⟩,182999683⟩

theorem bounds26 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) : Bounds26 (levels n) := by
  obtain ⟨hl,hu,h87,_⟩ := Projected.peak_limits hij hj hbad hr
  refine ⟨bounds hij hj hbad hr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h87⟩
  · exact Nat.le_of_lt_succ (lt_of_not_ge (PeakBoundary.exclude12145165 hij hj hbad hr))
  · exact Nat.le_of_lt_succ (lt_of_not_ge (PeakBoundary.exclude12245164 hij hj hbad hr))
  · exact Nat.le_of_lt_succ (lt_of_not_ge (PeakBoundary.exclude11245255 hij hj hbad hr))
  · exact Nat.le_of_lt_succ (lt_of_not_ge (PeakBoundary.exclude11245165 hij hj hbad hr))
  all_goals
    clear * - hl hu
    simp only [Quad.LE] at hl hu
    first | unfold Hi | unfold Lo
    simp only [Quad.dot]
    omega

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
