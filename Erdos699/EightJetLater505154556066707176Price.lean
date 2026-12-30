module

public import Erdos699.EightJetSplit27
public import Erdos699.EightJetLater505154556066707176
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102

/-! # A four-row exclusion from a line interpolation table -/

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

private def wLater505154556066707176 (u : Bool) : Plan :=
  if u then ⟨[33,27,22,28,22,18,18,17],[12,8,8,5],[10,7,7,4]⟩
  else ⟨[33,27,22,28,22,18,18,17],[10,7,7,4],[12,8,8,5]⟩

private def tLater505154556066707176 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 732 ⟨672223,712606,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 481 ⟨654000,807514,0,0⟩ (.tip 6 [(84,118),(114,183),(48,273)]) (.tip 6 [(132,118),(54,175),(108,93)]) null null) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(132,236),(54,170),(108,93)]) (.tip 6 [(24,236),(54,183),(108,207)]) null)) (.tip 6 [(24,758),(108,94)]) null null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 670 ⟨0,647666,778285,0⟩ null (.cut 47 ⟨729987,0,756036,0⟩ (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(24,736),(108,94)]) (.tip 6 [(132,730),(66,62)])) (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 75 ⟨711653,0,799586,0⟩ (.cut 86 ⟨0,0,803768,670643⟩ null null (.tip 6 [(132,717),(66,79)]) (.tip 6 [(132,86),(66,76)])) null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(132,717),(66,74)]) (.tip 6 [(90,79),(108,75)])) null) (.cut 70 ⟨701208,0,818838,0⟩ (.tip 6 [(132,89),(66,653)]) null (.tip 6 [(90,706),(108,75)]) null))) null (.cut 741 ⟨735475,0,0,683869⟩ (.tip 6 [(24,736),(108,94)]) null null (.tip 6 [(108,72)])) null) (.cut 92 ⟨0,706556,713853,0⟩ null (.cut 38 ⟨753928,0,730859,0⟩ (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(132,145),(66,91),(96,8)]) (.tip 6 [(24,145),(108,94)]) null null) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 34 ⟨716000,700885,0,0⟩ (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(132,166),(66,719)]) (.tip 6 [(36,166),(162,719)]) null) (.cut 94 ⟨725599,0,0,701313⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.tip 6 [(132,166),(108,9)]) (.tip 6 [(24,28),(108,94)])) (.tip 6 [(24,29),(108,94)])) null null (.tip 6 [(108,94)])) null null) (.cut 16 ⟨0,697367,731000,0⟩ null (.cut 94 ⟨729743,0,0,697169⟩ (.cut 33 ⟨0,0,733500,713114⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(24,30),(108,94)]) (.tip 6 [(24,5),(162,17),(108,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(132,736),(66,17)]) null null (.tip 6 [(162,17),(108,94)]))) null null (.tip 6 [(162,17),(108,94)])) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(132,30),(54,0),(108,34)]) (.tip 6 [(162,719)]) null) (.cut 94 ⟨729743,0,0,697169⟩ (.tip 6 [(24,30),(162,0),(108,94)]) null null (.tip 6 [(162,0),(108,94)])) null null) null))) (.cut 760 ⟨0,676452,753654,0⟩ null (.cut 731 ⟨0,662514,771257,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(132,730)]) (.tip 6 [(162,731),(36,74)])) null (.tip 6 [(24,736),(108,94)]) null) (.cut 62 ⟨729884,0,756326,0⟩ (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(24,736),(162,756),(108,94)]) (.tip 6 [(36,730),(162,756),(96,94)])) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(132,730)]) (.tip 6 [(36,25),(162,731)])) (.tip 6 [(162,756)]) null)) null (.tip 6 [(24,736),(162,96),(108,94)]) null) null) (.cut 20 ⟨0,684288,745500,0⟩ null (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(24,736),(162,756),(108,94)]) (.tip 6 [(24,736),(108,94)]) null) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 52 ⟨732125,0,0,686036⟩ (.tip 6 [(24,736),(162,727),(108,94)]) null null (.tip 6 [(162,727),(108,94)])) (.tip 6 [(162,162),(108,94)]) null) null) null)) null (.cut 741 ⟨735475,0,0,683869⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(132,145),(66,91),(96,8)]) (.tip 6 [(24,145),(108,94)]) null null) (.cut 719 ⟨0,701050,722469,0⟩ null (.cut 29 ⟨0,0,727500,717437⟩ null null (.cut 28 ⟨0,0,724500,721004⟩ null null (.tip 6 [(24,166),(162,719),(108,94)]) (.tip 6 [(24,3),(162,719),(108,94)])) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(132,4),(54,0),(108,34)]) (.tip 6 [(24,4),(162,0),(108,94)]) null null)) (.tip 6 [(24,166),(162,719),(108,94)]) null)) null null (.cut 686 ⟨775260,0,720183,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(162,162)]) (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(162,0),(108,94)]) null null (.tip 6 [(90,0),(108,72)])) null null) null (.cut 768 ⟨785000,696508,0,0⟩ (.cut 12 ⟨773000,0,0,671898⟩ (.tip 6 [(162,91),(108,94)]) null null (.tip 6 [(162,91),(72,13),(36,686)])) (.cut 13 ⟨780500,0,0,670382⟩ (.tip 6 [(108,94)]) null null (.tip 6 [(108,677)])) null null) null)) null) (.cut 35 ⟨721000,699673,0,0⟩ (.cut 755 ⟨672704,711560,0,0⟩ (.cut 77 ⟨0,729275,694910,0⟩ null (.tip 6 [(132,145),(66,744),(96,732)]) (.tip 6 [(36,84),(162,150)]) null) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(132,145),(54,91),(108,93)]) (.tip 6 [(132,145),(108,34)]) null null) null null) (.cut 741 ⟨735475,0,0,683869⟩ (.tip 6 [(24,145),(108,94)]) null null (.tip 6 [(108,94)])) null null) null) null) (.cut 136 ⟨670155,734250,0,0⟩ (.tip 6 [(36,84),(162,752)]) (.tip 6 [(24,84),(108,94)]) null null) null))

private theorem validLater505154556066707176 : ProductTree.inspect HighTotal.rows
    ⟨18,27,33,22⟩ 71846201 ⟨800899,820199,833899,844599⟩ tLater505154556066707176 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closedLater505154556066707176 : blockedFour n j gLater505154556066707176 :=
  rejectFour hij hj hbad hr gLater505154556066707176 Later505154556066707176.sample wLater505154556066707176 52001827 71846201
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 validLater505154556066707176)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Later505154556066707176.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
