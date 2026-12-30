module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetRim52606670717677
public import Erdos699.EightJetRim50515455606670717677
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # Restrictions on row seven from reflected sets of missing marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

private def null : ProductTree.Branch := .tip 1 []

def g52606670717677 (u : Bool) : TripleHoles := if u then ({3},{0,6},{0,1,6,7}) else ({2},{0,6},{0,1,6,7})

private def w52606670717677 (u : Bool) : Plan :=
  if u then ⟨[11,7,5,12,9,3,9,11],[0,0,1,0],[0,0,0,0]⟩
  else ⟨[11,7,5,12,9,3,9,11],[0,0,0,0],[0,0,1,0]⟩

private def t52606670717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.tip 6 [(30,758),(24,183),(18,93)]) (.cut 92 ⟨0,706557,713853,0⟩ null (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 741 ⟨731098,0,0,688246⟩ (.tip 6 [(30,730),(18,47)]) null null (.tip 6 [(12,730),(18,94)])) (.cut 61 ⟨720274,0,782027,0⟩ (.cut 58 ⟨0,0,813875,647330⟩ null null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(30,717),(36,670)]) (.cut 79 ⟨0,638770,797369,0⟩ null (.cut 73 ⟨704180,0,809486,0⟩ (.cut 87 ⟨0,0,809276,663882⟩ null null (.tip 6 [(30,86),(36,79)]) (.tip 6 [(30,88),(18,79),(18,73)])) null (.tip 6 [(30,86),(18,79),(18,75)]) null) (.tip 6 [(42,79),(18,75)]) null)) (.cut 78 ⟨0,635933,818948,0⟩ null (.cut 70 ⟨698608,0,821438,0⟩ (.cut 653 ⟨0,629789,829990,0⟩ null (.tip 6 [(30,89),(18,653),(18,69)]) (.cut 706 ⟨0,0,818809,645023⟩ null null (.tip 6 [(30,706)]) (.cut 653 ⟨0,631305,828474,0⟩ null (.tip 6 [(30,89),(18,653),(18,69)]) (.tip 6 [(30,89),(18,78),(18,69)]) null)) null) null (.tip 6 [(30,706),(18,78),(18,75)]) null) (.cut 79 ⟨0,638770,797369,0⟩ null (.tip 6 [(30,706),(18,78),(18,75)]) (.tip 6 [(42,79),(18,75)]) null) null)) null (.cut 62 ⟨729884,0,756326,0⟩ (.tip 6 [(42,670),(18,74)]) null (.tip 6 [(18,72)]) null) null)) (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 741 ⟨731098,0,0,688246⟩ (.cut 4 ⟨0,0,728000,716957⟩ null null (.tip 6 [(12,145),(42,162),(18,94)]) (.tip 6 [(12,736),(42,162),(18,94)])) null null (.tip 6 [(42,162),(18,94)])) (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 47 ⟨729987,0,756036,0⟩ (.cut 26 ⟨0,0,771000,685173⟩ null null (.tip 6 [(30,730),(36,756)]) (.tip 6 [(42,731),(18,74)])) null (.cut 795 ⟨752000,0,742735,0⟩ (.tip 6 [(12,736),(42,96),(18,94)]) null (.tip 6 [(12,736),(18,94)]) null) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(12,736),(42,756),(18,94)]) (.tip 6 [(12,736),(42,727),(18,94)]) null) null (.tip 6 [(42,162),(18,94)]) null) null)) null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 93 ⟨707326,709374,0,0⟩ (.tip 6 [(30,145),(24,150),(18,93)]) (.tip 6 [(12,145),(42,91),(18,94)]) null null) (.tip 6 [(12,84),(42,752),(18,94)]) null) null))

private theorem valid52606670717677 : ProductTree.inspect HighTotal.rows
    ⟨3,7,11,5⟩ 18867501 ⟨800899,820199,833899,844599⟩ t52606670717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed52606670717677 : blockedThree 5 n j g52606670717677 :=
  rejectThree hij hj hbad hr 5 g52606670717677 Rim52606670717677.sample w52606670717677 47001827 18867501
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid52606670717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim52606670717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

def g50515455606670717677 (u : Bool) : TripleHoles := if u then ({0,1,4,5},{0,6},{0,1,6,7}) else ({0,1,4,5},{0,6},{0,1,6,7})

private def w50515455606670717677 (u : Bool) : Plan :=
  if u then ⟨[7,5,4,9,7,7,7,9],[0,0,2,1],[0,0,2,1]⟩
  else ⟨[7,5,4,9,7,7,7,9],[0,0,2,1],[0,0,2,1]⟩

private def t50515455606670717677 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734654⟩ null null (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(24,758),(30,93)]) (.tip 6 [(24,94),(18,6)]) null null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 47 ⟨729987,0,756036,0⟩ (.cut 670 ⟨0,646568,779383,0⟩ null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(24,726),(18,74)]) (.tip 6 [(24,89),(18,75)])) (.cut 96 ⟨0,674439,756154,0⟩ null (.tip 6 [(12,730),(30,731),(12,94)]) (.tip 6 [(30,727),(24,94)]) null) null) null (.cut 94 ⟨750184,0,0,676728⟩ (.cut 94 ⟨729120,0,0,697792⟩ (.tip 6 [(30,727),(24,94)]) null null (.tip 6 [(30,727),(24,94),(12,749)])) null null (.cut 686 ⟨773745,0,721698,0⟩ (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(30,727),(24,94),(12,749)]) null (.tip 6 [(42,72)]) null) null (.cut 506 ⟨791238,693027,0,0⟩ (.tip 6 [(42,686)]) (.tip 6 [(42,677)]) null null) null)) null) (.cut 8 ⟨715000,701195,0,0⟩ (.cut 705 ⟨0,748165,628844,0⟩ null (.tip 6 [(24,145),(30,93)]) (.tip 6 [(24,84),(30,93)]) null) (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(24,94),(18,9)]) null null (.tip 6 [(42,677)])) null null) null))

private theorem valid50515455606670717677 : ProductTree.inspect HighTotal.rows
    ⟨7,5,7,4⟩ 16841611 ⟨800899,820199,833899,844599⟩ t50515455606670717677 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed50515455606670717677 : blockedThree 5 n j g50515455606670717677 :=
  rejectThree hij hj hbad hr 5 g50515455606670717677 Rim50515455606670717677.sample w50515455606670717677 32001827 16841611
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid50515455606670717677)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Rim50515455606670717677.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
