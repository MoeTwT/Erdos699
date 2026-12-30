module

public import Erdos699.EightJetSingletonRow
public import Erdos699.EightJetSingle50
public import Erdos699.EightJetSingle51
public import Erdos699.EightJetSingle52
import all Erdos699.EightClippedPrice
import all Erdos699.EightHighTotal5102
import Mathlib.Tactic.IntervalCases

/-! # At least two strong marks on row five -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.SingleRow
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

private def null : ProductTree.Branch := .tip 1 []

private def w50 (u : Bool) : Plan :=
  if u then ⟨[24,18,14,15,12,16,8,7],[8,5,3,1],[10,6,4,2]⟩
  else ⟨[24,18,14,15,12,16,8,7],[10,6,4,2],[8,5,3,1]⟩

private def t50 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(84,758),(12,183),(96,93)]) (.tip 6 [(84,94),(12,93)]) null null) (.cut 705 ⟨0,748166,628844,0⟩ null (.cut 47 ⟨729987,0,756036,0⟩ (.cut 670 ⟨0,647666,778285,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(84,94)]) (.tip 6 [(84,730),(60,62)])) (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 75 ⟨711653,0,799586,0⟩ (.cut 86 ⟨0,0,804533,669878⟩ null null (.tip 6 [(84,717),(60,79)]) (.tip 6 [(84,86),(60,76)])) null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(84,717),(60,74)]) (.tip 6 [(48,79),(96,75)])) null) (.cut 73 ⟨703789,0,809877,0⟩ (.tip 6 [(84,89),(60,653)]) null (.tip 6 [(48,79),(96,75)]) null))) (.cut 110 ⟨0,701452,721496,0⟩ null (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(84,94),(12,8)]) (.tip 6 [(108,719),(84,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.tip 6 [(84,94)]) (.tip 6 [(108,719),(84,94)]) null)) (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(108,756),(84,94),(12,62)]) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(84,730),(60,62)]) (.tip 6 [(108,756),(36,62)]) null)) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 731 ⟨0,662486,771285,0⟩ null (.tip 6 [(108,731),(36,74)]) (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 [(96,62)]) (.tip 6 [(108,731),(36,62)])) null) (.tip 6 [(108,756),(36,62)]) null)) (.cut 20 ⟨0,684288,745500,0⟩ null (.tip 6 [(108,756),(84,94)]) (.tip 6 [(108,727),(84,94)]) null) null)) (.cut 8 ⟨715000,701195,0,0⟩ (.tip 6 [(84,145),(12,150),(96,93)]) (.tip 6 [(84,94),(12,9)]) null null) null) null) null (.cut 8 ⟨715000,701195,0,0⟩ (.cut 110 ⟨0,701735,721213,0⟩ null (.cut 5 ⟨0,0,732500,713648⟩ null null (.cut 28 ⟨0,0,724500,721004⟩ null null (.tip 6 [(84,145),(60,719)]) (.tip 6 [(36,3),(108,719)])) (.cut 20 ⟨0,684288,745500,0⟩ null (.tip 6 [(36,736),(108,756)]) (.tip 6 [(36,736),(108,727)]) null)) (.tip 6 [(84,145),(12,150),(96,93)]) null) (.cut 94 ⟨750184,0,0,676728⟩ (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(84,94),(12,9)]) (.tip 6 [(108,719),(84,94)])) (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 94 ⟨730148,0,0,696764⟩ (.tip 6 [(84,94)]) null null (.tip 6 [(84,94)])) (.cut 94 ⟨730148,0,0,696764⟩ (.tip 6 [(108,719),(84,94)]) null null (.tip 6 [(108,719),(84,94)])) null)) (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(108,756),(84,94),(12,749)]) (.tip 6 [(108,727),(84,94),(12,749)]) null)) null null (.cut 38 ⟨753928,0,730859,0⟩ (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(108,756),(60,94),(36,749)]) (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(108,20),(60,94),(36,749)]) (.tip 6 [(108,727),(84,94)]) null) null) null (.cut 686 ⟨775260,0,720183,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(108,719)]) (.cut 72 ⟨769691,0,727146,0⟩ (.tip 6 [(48,0),(96,72)]) null (.tip 6 [(96,686)]) null) null null) null (.cut 677 ⟨791477,0,712812,0⟩ (.cut 13 ⟨780500,0,0,670382⟩ (.tip 6 [(96,9)]) null null (.cut 7 ⟨785500,696240,0,0⟩ (.tip 6 [(96,6)]) (.tip 6 [(96,494)]) null null)) null (.cut 507 ⟨791475,692905,0,0⟩ (.tip 6 [(96,6)]) (.tip 6 [(96,677)]) null null) null) null) null)) null null) null) (.cut 732 ⟨674406,710423,0,0⟩ (.tip 6 [(36,84),(108,752)]) (.tip 6 [(84,94),(12,93)]) null null) null))

private theorem valid50 : ProductTree.inspect HighTotal.rows
    ⟨16,18,24,14⟩ 51894955 ⟨800899,820199,833899,844599⟩ t50 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed50 : excluded n j 5 0 :=
  reject hij hj hbad hr 5 0 (by decide) Single50.sample w50 23001827 51894955
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid50)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Single50.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

private def w51 (u : Bool) : Plan :=
  if u then ⟨[34,28,20,24,19,22,13,12],[11,7,3,0],[12,10,4,1]⟩
  else ⟨[34,28,20,24,19,22,13,12],[12,10,4,1],[11,7,3,0]⟩

private def t51 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734653⟩ null null (.cut 732 ⟨672223,712606,0,0⟩ (.cut 236 ⟨0,0,588091,810463⟩ null null (.tip 6 [(78,758),(126,183),(42,273)]) (.tip 6 [(120,236),(84,183),(84,93)])) (.tip 6 [(120,94),(12,93)]) null null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 670 ⟨0,647666,778285,0⟩ null (.cut 47 ⟨729987,0,756036,0⟩ (.cut 64 ⟨0,0,792455,674001⟩ null null (.cut 730 ⟨0,0,766865,691150⟩ null null (.tip 6 [(120,730),(84,62)]) (.tip 6 [(120,726),(84,74)])) (.cut 73 ⟨703789,0,809877,0⟩ (.cut 706 ⟨0,0,817578,646254⟩ null null (.tip 6 [(120,86),(84,79)]) (.tip 6 [(120,89),(84,653)])) null (.cut 75 ⟨712607,0,798632,0⟩ (.tip 6 [(120,86),(84,76)]) null (.tip 6 [(72,79),(132,75)]) null) null)) null (.cut 94 ⟨749167,0,0,677746⟩ (.tip 6 [(120,94),(12,749)]) null null (.tip 6 [(132,72)])) null) (.cut 8 ⟨715000,701195,0,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(120,736)]) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(120,730),(84,731)]) (.tip 6 [(36,736),(168,756)]) null)) (.cut 719 ⟨0,703212,720307,0⟩ null (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(36,145),(168,719)]) (.tip 6 [(36,736),(168,719)])) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(36,145),(168,150)]) (.tip 6 [(120,145),(36,91),(132,93)]) null null) null) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(120,94),(12,9)]) (.cut 94 ⟨729401,0,0,697511⟩ (.tip 6 [(168,719),(120,94)]) null null (.tip 6 [(168,719),(120,94)]))) (.cut 741 ⟨731098,0,0,688246⟩ (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(120,736)]) null null (.tip 6 [(120,94)])) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(168,719),(120,94)]) (.tip 6 [(168,719),(120,94)])) null) null null (.tip 6 [(168,719),(120,94)]))) (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.tip 6 [(168,756),(120,94)]) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(120,730)]) (.tip 6 [(168,756)]) null)) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(168,731),(36,74)]) (.tip 6 [(168,756)]) null)) null (.tip 6 [(168,96),(120,94),(12,47)]) null) (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(168,756),(120,94),(12,749)]) (.cut 749 ⟨747613,0,743222,0⟩ (.tip 6 [(168,727),(120,94)]) null (.cut 741 ⟨735475,0,0,683869⟩ (.tip 6 [(168,727),(120,94)]) null null (.tip 6 [(168,727),(120,94),(12,795)])) null) null) null)) null (.cut 94 ⟨749167,0,0,677746⟩ (.cut 166 ⟨0,0,722367,723480⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(120,145),(84,719),(84,9)]) null null (.tip 6 [(168,719),(120,94)])) (.cut 29 ⟨0,0,727500,717437⟩ null null (.tip 6 [(168,719),(120,94)]) (.tip 6 [(168,719),(120,94)]))) null null (.cut 686 ⟨775260,0,720183,0⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(168,719)]) (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(168,0),(120,94),(12,72)]) null null (.cut 72 ⟨769624,0,727213,0⟩ (.tip 6 [(72,0),(132,72)]) null (.tip 6 [(132,686)]) null)) null null) null (.cut 677 ⟨791477,0,712812,0⟩ (.cut 13 ⟨780500,0,0,670382⟩ (.tip 6 [(120,94),(12,9)]) null null (.cut 7 ⟨785500,696240,0,0⟩ (.tip 6 [(132,6)]) (.tip 6 [(132,494)]) null null)) null (.cut 514 ⟨790750,693281,0,0⟩ (.tip 6 [(120,94),(12,6)]) (.tip 6 [(132,677)]) null null) null) null)) null) null null) null) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(36,84),(168,752)]) (.tip 6 [(120,94),(12,93)]) null null) null))

private theorem valid51 : ProductTree.inspect HighTotal.rows
    ⟨22,28,34,20⟩ 74852357 ⟨800899,820199,833899,844599⟩ t51 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed51 : excluded n j 5 1 :=
  reject hij hj hbad hr 5 1 (by decide) Single51.sample w51 49001827 74852357
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid51)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Single51.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

private def w52 (u : Bool) : Plan :=
  if u then ⟨[46,38,32,35,28,30,20,17],[18,13,9,8],[18,13,12,4]⟩
  else ⟨[46,38,32,35,28,30,20,17],[18,13,12,4],[18,13,9,8]⟩

private def t52 : ProductTree.Branch := (.cut 84 ⟨0,0,608171,734655⟩ null null (.cut 755 ⟨672704,711560,0,0⟩ (.cut 747 ⟨0,0,584461,810885⟩ null null (.cut 483 ⟨654188,805988,0,0⟩ (.tip 6 [(120,118),(156,183),(72,273)]) (.tip 6 [(192,118),(180,93)]) null null) (.cut 170 ⟨0,798814,588666,0⟩ null (.tip 6 [(192,236),(48,170),(180,93)]) (.tip 6 [(12,236),(48,183),(180,207)]) null)) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(192,758),(180,93)]) null null (.tip 6 [(180,94)])) null null) (.cut 705 ⟨0,748165,628844,0⟩ null (.cut 670 ⟨0,647666,778285,0⟩ null (.cut 47 ⟨729987,0,756036,0⟩ (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 736 ⟨0,0,736679,703360⟩ null null (.tip 6 [(12,736),(180,94)]) (.tip 6 [(192,730),(84,62)])) (.cut 661 ⟨0,0,813455,648069⟩ null null (.cut 75 ⟨711653,0,799586,0⟩ (.cut 86 ⟨0,0,803520,670891⟩ null null (.tip 6 [(192,717),(84,79)]) (.tip 6 [(192,86),(84,76)])) null (.cut 64 ⟨0,0,792455,674001⟩ null null (.tip 6 [(192,717),(84,74)]) (.tip 6 [(96,79),(180,75)])) null) (.cut 73 ⟨703789,0,809877,0⟩ (.tip 6 [(192,89),(84,653)]) null (.tip 6 [(96,79),(180,75)]) null))) null (.cut 94 ⟨744826,0,0,682086⟩ (.tip 6 [(12,736),(180,94)]) null null (.cut 38 ⟨753928,0,730859,0⟩ (.tip 6 [(180,94)]) null (.tip 6 [(180,94)]) null)) null) (.cut 8 ⟨715000,701195,0,0⟩ (.cut 18 ⟨0,691581,736500,0⟩ null (.cut 736 ⟨0,0,736679,703360⟩ null null (.cut 3 ⟨0,0,725500,719662⟩ null null (.tip 6 [(192,145)]) (.tip 6 [(192,736)])) (.cut 756 ⟨0,673996,757182,0⟩ null (.cut 24 ⟨0,0,768500,686663⟩ null null (.tip 6 [(192,730),(84,22)]) (.tip 6 [(48,25),(228,731)])) (.cut 21 ⟨0,680058,748500,0⟩ null (.tip 6 [(48,736),(228,756)]) (.tip 6 [(48,736),(228,727)]) null) null)) (.cut 92 ⟨0,706557,713852,0⟩ null (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(192,145),(84,91)]) (.tip 6 [(48,166),(228,719)])) (.cut 0 ⟨0,698121,730500,0⟩ null (.tip 6 [(192,736),(84,16)]) (.cut 719 ⟨0,701050,722469,0⟩ null (.tip 6 [(48,4),(228,15)]) (.tip 6 [(228,719)]) null) null)) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(48,145),(228,150)]) (.tip 6 [(192,145),(48,91),(180,93)]) null null) null) null) (.cut 38 ⟨753928,0,730859,0⟩ (.cut 672 ⟨0,0,736338,703497⟩ null null (.cut 27 ⟨0,0,715000,724491⟩ null null (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(192,145),(180,9)]) null null (.tip 6 [(180,94)])) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 94 ⟨727344,0,0,699568⟩ (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(192,166),(84,719),(144,34)]) (.tip 6 [(12,166),(180,94)]) null null) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(48,28),(228,719)]) (.tip 6 [(12,28),(180,94)]) null null)) (.cut 9 ⟨723000,699342,0,0⟩ (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(48,29),(228,719)]) (.tip 6 [(192,29)]) null null) (.tip 6 [(12,29),(180,94)]) null null)) null null (.tip 6 [(228,719),(180,94)])) (.cut 741 ⟨731098,0,0,688246⟩ (.cut 17 ⟨0,695395,732500,0⟩ null (.cut 33 ⟨0,0,733500,713114⟩ null null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(12,30),(180,94)]) (.tip 6 [(12,5),(180,94)])) (.cut 94 ⟨724901,0,0,702011⟩ (.tip 6 [(192,736)]) null null (.tip 6 [(180,94)]))) (.cut 0 ⟨0,698121,730500,0⟩ null (.cut 32 ⟨0,0,730500,714919⟩ null null (.tip 6 [(12,30),(180,94)]) (.cut 16 ⟨0,697367,731000,0⟩ null (.tip 6 [(180,94)]) (.tip 6 [(180,94)]) null)) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(48,30),(228,719)]) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(12,30),(180,94)]) (.tip 6 [(228,15),(180,94)])) null null) null) null) null null (.tip 6 [(228,719),(180,94)])))) (.cut 760 ⟨0,674806,755300,0⟩ null (.cut 62 ⟨729884,0,756326,0⟩ (.cut 24 ⟨0,0,768500,686663⟩ null null (.cut 23 ⟨0,0,762000,692025⟩ null null (.cut 730 ⟨0,0,759722,698293⟩ null null (.tip 6 [(12,736),(228,756),(180,94)]) (.cut 756 ⟨0,673996,757182,0⟩ null (.tip 6 [(192,730),(84,756)]) (.tip 6 [(228,756),(180,94)]) null)) (.cut 22 ⟨0,671819,764000,0⟩ null (.tip 6 [(192,730)]) (.tip 6 [(228,756)]) null)) (.cut 22 ⟨0,671819,764000,0⟩ null (.cut 26 ⟨0,0,771000,685173⟩ null null (.cut 25 ⟨0,0,770000,685737⟩ null null (.tip 6 []) (.tip 6 [])) (.cut 731 ⟨0,662514,771257,0⟩ null (.tip 6 [(228,731),(48,74)]) (.tip 6 [(228,731)]) null)) (.tip 6 [(228,756)]) null)) null (.tip 6 [(12,736),(228,96),(180,94)]) null) (.cut 21 ⟨0,680058,748500,0⟩ null (.cut 741 ⟨734273,0,0,685071⟩ (.tip 6 [(12,736),(228,756),(180,94)]) null null (.tip 6 [(228,756),(180,94)])) (.cut 741 ⟨734273,0,0,685071⟩ (.cut 19 ⟨0,688280,742500,0⟩ null (.tip 6 [(12,736),(228,20),(180,94)]) (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(12,736),(180,94)]) (.tip 6 [(12,672),(228,719),(180,94)]) null) null) null null (.cut 749 ⟨747613,0,743222,0⟩ (.tip 6 [(228,727),(180,94)]) null (.cut 18 ⟨0,691581,736500,0⟩ null (.tip 6 [(228,19),(180,94)]) (.tip 6 [(228,719),(180,94)]) null) null)) null) null)) null (.cut 741 ⟨735475,0,0,683869⟩ (.cut 27 ⟨0,0,715000,724491⟩ null null (.tip 6 [(12,145),(180,94)]) (.cut 3 ⟨0,0,725500,719662⟩ null null (.cut 2 ⟨0,0,724000,721749⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(192,166),(84,719),(144,34)]) (.tip 6 [(12,166),(180,94)]) null null) (.cut 9 ⟨723000,699342,0,0⟩ (.tip 6 [(48,28),(228,719)]) (.tip 6 [(12,28),(180,94)]) null null)) (.cut 4 ⟨0,0,728000,716957⟩ null null (.cut 9 ⟨723000,699342,0,0⟩ (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(48,29),(228,719)]) (.tip 6 [(192,29)]) null null) (.tip 6 [(12,29),(180,94)]) null null) (.cut 35 ⟨721000,699673,0,0⟩ (.tip 6 [(48,30),(228,719)]) (.cut 31 ⟨0,0,729500,715668⟩ null null (.tip 6 [(12,30),(180,94)]) (.cut 15 ⟨0,698935,730000,0⟩ null (.tip 6 [(12,32),(228,0),(180,94)]) (.tip 6 [(180,94)]) null)) null null)))) null null (.cut 686 ⟨775260,0,720183,0⟩ (.cut 11 ⟨766000,0,0,674494⟩ (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(228,719)]) (.tip 6 [(228,0),(180,94)]) null null) null null (.cut 10 ⟨730000,698839,0,0⟩ (.tip 6 [(228,719)]) (.cut 72 ⟨769642,0,727195,0⟩ (.tip 6 [(96,0),(180,72)]) null (.tip 6 [(180,686)]) null) null null)) null (.cut 13 ⟨780500,0,0,670382⟩ (.cut 11 ⟨766000,0,0,674494⟩ (.tip 6 [(180,94)]) null null (.tip 6 [(180,9)])) null null (.cut 512 ⟨789577,693906,0,0⟩ (.cut 311 ⟨784000,697050,0,0⟩ (.tip 6 [(180,9)]) (.tip 6 [(180,6)]) null null) (.cut 677 ⟨791477,0,712812,0⟩ (.tip 6 [(180,498)]) null (.tip 6 [(180,677)]) null) null null)) null)) null) null null) null) (.cut 732 ⟨672223,712606,0,0⟩ (.tip 6 [(48,84),(228,752)]) (.tip 6 [(12,84),(180,94)]) null null) null))

private theorem valid52 : ProductTree.inspect HighTotal.rows
    ⟨30,38,46,32⟩ 104845523 ⟨800899,820199,833899,844599⟩ t52 = true := by
  decide +kernel

include hij hj hbad hr in
theorem closed52 : excluded n j 5 2 :=
  reject hij hj hbad hr 5 2 (by decide) Single52.sample w52 46001827 104845523
    (ProductTree.sound (Twin.table hij hj hbad hr) (peak_limits hij hj hbad hr).2.1 valid52)
    (by intro u; cases u <;> rfl)
    (by intro u; cases u <;> decide +kernel)
    (by intro u; cases u <;> decide +kernel)
    (by decide +kernel)
    (fun _ hl hln => Single52.bound hl hln
      (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))))

include hij hj hbad hr in
theorem five_two : 2 ≤ (strongMarks n j 5).card := by
  apply two hij hj hbad hr (by decide : 5 < 8)
  intro a ha
  interval_cases a
  · exact closed50 hij hj hbad hr false
  · exact closed51 hij hj hbad hr false
  · exact closed52 hij hj hbad hr false
  · exact closed52 hij hj hbad hr true
  · exact closed51 hij hj hbad hr true
  · exact closed50 hij hj hbad hr true

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.SingleRow
