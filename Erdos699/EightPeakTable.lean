module

public import Erdos699.EightOrdThreeValid
public import Erdos699.EightPeakPairs
public import Erdos699.ProjectedPowers

/-!
# Joint bounds for four peaks in tall rows

The projected splits are used at their individual cutoffs. The additional
pairs retain their truncated sum so that the branch proof can choose
how much of each modulus to use.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PeakBoundary
open Nine Nine.Combine ProductTree

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000

private theorem row746 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,1,0,0⟩ ⟨565625,933135,0,0⟩ 1498760).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,3,565625,933135) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row749 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,1,0,0⟩ ⟨885875,592715,0,0⟩ 1478590).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,3,885875,592715) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row751 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨753928,0,730859,0⟩ 1484787).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,753928,730859) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row752 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨625141,0,894023,0⟩ 1519164).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,625141,894023) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row753 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨545736,0,943750,0⟩ 1489486).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,545736,943750) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row754 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨588607,0,926685,0⟩ 1515292).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,588607,926685) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row757 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨675621,0,856102,0⟩ 1531723).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,675621,856102) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row758 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨655483,0,874445,0⟩ 1529928).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,655483,874445) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row759 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨632344,0,889157,0⟩ 1521501).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,632344,889157) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row760 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨659055,0,870873,0⟩ 1529928).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,659055,870873) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row763 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨688053,0,849461,0⟩ 1537514).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,688053,849461) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row765 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨729987,0,756036,0⟩ 1486023).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,729987,756036) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row766 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨897132,0,620988,0⟩ 1518120).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,897132,620988) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row767 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨786100,0,717125,0⟩ 1503225).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,786100,717125) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row768 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨946318,0,541748,0⟩ 1488066).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,946318,541748) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row769 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨934578,0,570869,0⟩ 1505447).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,934578,570869) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row770 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,0,1⟩ ⟨732125,0,0,686036⟩ 1418161).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,7,732125,686036) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row772 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,0,1⟩ ⟨899907,0,0,649613⟩ 1549520).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,7,899907,649613) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row776 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,577237,877889,0⟩ 1455126).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (3,5,577237,877889) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row777 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,524661,943527,0⟩ 1468188).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (3,5,524661,943527) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row780 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,554866,913469,0⟩ 1468335).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (3,5,554866,913469) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row781 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,537799,928259,0⟩ 1466058).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (3,5,537799,928259) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row786 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,813875,647330⟩ 1461205).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (5,7,813875,647330) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row787 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,911520,577300⟩ 1488820).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (5,7,911520,577300) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row788 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,956067,541873⟩ 1497940).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (5,7,956067,541873) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row789 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨720274,0,782027,0⟩ 1502301).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,720274,782027) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row792 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨729884,0,756326,0⟩ 1486210).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (2,5,729884,756326) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row793 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,771529,685762⟩ 1457291).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (5,7,771529,685762) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row794 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,792455,674001⟩ 1466456).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (5,7,792455,674001) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row797 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,548887,855659⟩ 1404546).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (5,7,548887,855659) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row798 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,799122,587959,0⟩ 1387081).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (3,5,799122,587959) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row801 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,573700,885496,0⟩ 1459196).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (3,5,573700,885496) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row810 {n : ℕ} (hn : 2^100000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,905866,580360⟩ 1486226).holds (levels n) := by
  have h := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (5,7,905866,580360) ∈ ProjectedPowers.edges)
  clear hn
  simp only [Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row814 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨697999,0,828162,0⟩ 1522752).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH814 hn

private theorem row815 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨701208,0,821438,0⟩ 1520045).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH815 hn

private theorem row816 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨802549,0,709890,0⟩ 1510723).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH816 hn

private theorem row817 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨770767,0,736319,0⟩ 1496836).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH817 hn

private theorem row818 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨704298,0,809877,0⟩ 1513665).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH818 hn

private theorem row819 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨727928,0,774907,0⟩ 1499778).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH819 hn

private theorem row820 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨717423,0,799586,0⟩ 1511238).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH820 hn

private theorem row821 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,1,0⟩ ⟨709811,0,807247,0⟩ 1513577).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH821 hn

private theorem row822 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,734330,694910,0⟩ 1424184).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH822 hn

private theorem row823 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,638011,818948,0⟩ 1454880).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH823 hn

private theorem row824 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,641483,797369,0⟩ 1436138).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH824 hn

private theorem row825 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,826829,553729,0⟩ 1378123).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH825 hn

private theorem row826 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,819040,565654,0⟩ 1382714).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH826 hn

private theorem row827 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,822650,560112,0⟩ 1380633).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH827 hn

private theorem row828 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,651839,779532,0⟩ 1428308).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH828 hn

private theorem row829 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,608171,735316⟩ 1342823).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH829 hn

private theorem row830 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,844420,628281⟩ 1461888).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH830 hn

private theorem row831 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,808107,672516⟩ 1474410).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH831 hn

private theorem row832 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,809306,664414⟩ 1473157).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH832 hn

private theorem row833 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,812816,658763⟩ 1469773).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH833 hn

private theorem row834 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,833745,645605⟩ 1471315).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH834 hn

private theorem row835 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,0,1,1⟩ ⟨0,0,601462,775685⟩ 1375156).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using boundH835 hn

private theorem row836 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,706896,714196,0⟩ 1420610).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using bound35high hn

private theorem row837 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨0,1,1,0⟩ ⟨0,706557,713853,0⟩ 1420408).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using bound35near hn

private theorem row838 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,1,0,0⟩ ⟨707326,747391,0,0⟩ 1416699).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using bound23 hn

private theorem row839 {n : ℕ} (hn : 2^500000000 ≤ n) :
    (Row.mk ⟨1,0,0,1⟩ ⟨750184,0,0,702011⟩ 1426911).holds (levels n) := by
  simpa only [Row.holds, Row.value, one_mul, zero_mul, min_self, Nat.zero_add, Nat.add_zero]
    using bound27 hn

def added : List Row := [
  ⟨⟨1,1,0,0⟩, ⟨565625,933135,0,0⟩, 1498760⟩,
  ⟨⟨1,1,0,0⟩, ⟨885875,592715,0,0⟩, 1478590⟩,
  ⟨⟨1,0,1,0⟩, ⟨753928,0,730859,0⟩, 1484787⟩,
  ⟨⟨1,0,1,0⟩, ⟨625141,0,894023,0⟩, 1519164⟩,
  ⟨⟨1,0,1,0⟩, ⟨545736,0,943750,0⟩, 1489486⟩,
  ⟨⟨1,0,1,0⟩, ⟨588607,0,926685,0⟩, 1515292⟩,
  ⟨⟨1,0,1,0⟩, ⟨675621,0,856102,0⟩, 1531723⟩,
  ⟨⟨1,0,1,0⟩, ⟨655483,0,874445,0⟩, 1529928⟩,
  ⟨⟨1,0,1,0⟩, ⟨632344,0,889157,0⟩, 1521501⟩,
  ⟨⟨1,0,1,0⟩, ⟨659055,0,870873,0⟩, 1529928⟩,
  ⟨⟨1,0,1,0⟩, ⟨688053,0,849461,0⟩, 1537514⟩,
  ⟨⟨1,0,1,0⟩, ⟨729987,0,756036,0⟩, 1486023⟩,
  ⟨⟨1,0,1,0⟩, ⟨897132,0,620988,0⟩, 1518120⟩,
  ⟨⟨1,0,1,0⟩, ⟨786100,0,717125,0⟩, 1503225⟩,
  ⟨⟨1,0,1,0⟩, ⟨946318,0,541748,0⟩, 1488066⟩,
  ⟨⟨1,0,1,0⟩, ⟨934578,0,570869,0⟩, 1505447⟩,
  ⟨⟨1,0,0,1⟩, ⟨732125,0,0,686036⟩, 1418161⟩,
  ⟨⟨1,0,0,1⟩, ⟨899907,0,0,649613⟩, 1549520⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,577237,877889,0⟩, 1455126⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,524661,943527,0⟩, 1468188⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,554866,913469,0⟩, 1468335⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,537799,928259,0⟩, 1466058⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,813875,647330⟩, 1461205⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,911520,577300⟩, 1488820⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,956067,541873⟩, 1497940⟩,
  ⟨⟨1,0,1,0⟩, ⟨720274,0,782027,0⟩, 1502301⟩,
  ⟨⟨1,0,1,0⟩, ⟨729884,0,756326,0⟩, 1486210⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,771529,685762⟩, 1457291⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,792455,674001⟩, 1466456⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,548887,855659⟩, 1404546⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,799122,587959,0⟩, 1387081⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,573700,885496,0⟩, 1459196⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,905866,580360⟩, 1486226⟩,
  ⟨⟨1,0,1,0⟩, ⟨697999,0,828162,0⟩, 1522752⟩,
  ⟨⟨1,0,1,0⟩, ⟨701208,0,821438,0⟩, 1520045⟩,
  ⟨⟨1,0,1,0⟩, ⟨802549,0,709890,0⟩, 1510723⟩,
  ⟨⟨1,0,1,0⟩, ⟨770767,0,736319,0⟩, 1496836⟩,
  ⟨⟨1,0,1,0⟩, ⟨704298,0,809877,0⟩, 1513665⟩,
  ⟨⟨1,0,1,0⟩, ⟨727928,0,774907,0⟩, 1499778⟩,
  ⟨⟨1,0,1,0⟩, ⟨717423,0,799586,0⟩, 1511238⟩,
  ⟨⟨1,0,1,0⟩, ⟨709811,0,807247,0⟩, 1513577⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,734330,694910,0⟩, 1424184⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,638011,818948,0⟩, 1454880⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,641483,797369,0⟩, 1436138⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,826829,553729,0⟩, 1378123⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,819040,565654,0⟩, 1382714⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,822650,560112,0⟩, 1380633⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,651839,779532,0⟩, 1428308⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,608171,735316⟩, 1342823⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,844420,628281⟩, 1461888⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,808107,672516⟩, 1474410⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,809306,664414⟩, 1473157⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,812816,658763⟩, 1469773⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,833745,645605⟩, 1471315⟩,
  ⟨⟨0,0,1,1⟩, ⟨0,0,601462,775685⟩, 1375156⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,706896,714196,0⟩, 1420610⟩,
  ⟨⟨0,1,1,0⟩, ⟨0,706557,713853,0⟩, 1420408⟩,
  ⟨⟨1,1,0,0⟩, ⟨707326,747391,0,0⟩, 1416699⟩,
  ⟨⟨1,0,0,1⟩, ⟨750184,0,0,702011⟩, 1426911⟩]

def fullTable : List Row := added ++ OrdThree.table

theorem full_valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (hn : 2^500000000 ≤ n) : Valid fullTable (levels n) := by
  refine Ord0162.append_valid ?_ (OrdThree.valid hin)
  unfold Valid added
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨row746 hin.large,
    row749 hin.large,
    row751 hin.large,
    row752 hin.large,
    row753 hin.large,
    row754 hin.large,
    row757 hin.large,
    row758 hin.large,
    row759 hin.large,
    row760 hin.large,
    row763 hin.large,
    row765 hin.large,
    row766 hin.large,
    row767 hin.large,
    row768 hin.large,
    row769 hin.large,
    row770 hin.large,
    row772 hin.large,
    row776 hin.large,
    row777 hin.large,
    row780 hin.large,
    row781 hin.large,
    row786 hin.large,
    row787 hin.large,
    row788 hin.large,
    row789 hin.large,
    row792 hin.large,
    row793 hin.large,
    row794 hin.large,
    row797 hin.large,
    row798 hin.large,
    row801 hin.large,
    row810 hin.large,
    row814 hn,
    row815 hn,
    row816 hn,
    row817 hn,
    row818 hn,
    row819 hn,
    row820 hn,
    row821 hn,
    row822 hn,
    row823 hn,
    row824 hn,
    row825 hn,
    row826 hn,
    row827 hn,
    row828 hn,
    row829 hn,
    row830 hn,
    row831 hn,
    row832 hn,
    row833 hn,
    row834 hn,
    row835 hn,
    row836 hn,
    row837 hn,
    row838 hn,
    row839 hn, fun _ => trivial⟩

end Erdos699.Peaks.Eight.PeakBoundary
