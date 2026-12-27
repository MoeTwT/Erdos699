module

public import Erdos699.EightReverseSevenRows
public import Erdos699.EightRoad2001Mid
public import Erdos699.NineGcd5_9_22
import all Erdos699.EightRoad2001Mid

/-!
# Further estimates for the order 2,0,t,1

The six midpoint bounds were first applied with the powers of 3 and 5
at the same position. Their proofs only use the positions of 2, 3 and 7.
The last estimate is a quadratic bound from the identity 49 = 48 + 1.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ReverseSeven
open Slots Nine Nine.Combine Fourteen ProductBound Road2001 AP AP.Interval

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem mid23 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    Road2001.cut23.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input23) (Y:=49) (W:=21)
    (i:=1) (j:=0) (l:=2) midBound12_21_1 (by decide +kernel) valid23 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 744808 + min (low 8 1000000 n 3) 533711 +
    min (low 8 1000000 n 2) 673469 < 1951606 at h
  simp only [cut23, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

theorem mid24 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    Road2001.cut24.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input24) (Y:=49) (W:=6)
    (i:=1) (j:=0) (l:=2) midBound12_19_3 (by decide +kernel) valid24 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 805168 + min (low 8 1000000 n 3) 469730 +
    min (low 8 1000000 n 2) 592734 < 1861692 at h
  simp only [cut24, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

theorem mid25 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    Road2001.cut25.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input25) (Y:=49) (W:=4)
    (i:=1) (j:=0) (l:=2) midBound8_12_3 (by decide +kernel) valid25 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 836233 + min (low 8 1000000 n 3) 429196 +
    min (low 8 1000000 n 2) 541586 < 1798745 at h
  simp only [cut25, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

theorem mid26 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    Road2001.cut26.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input26) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) midBound14_20_7 (by decide +kernel) valid26 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 857519 + min (low 8 1000000 n 3) 391918 +
    min (low 8 1000000 n 2) 494545 < 1740361 at h
  simp only [cut26, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

theorem mid27 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    Road2001.cut27.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input27) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) midBound8_11_4 (by decide +kernel) valid27 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 883212 + min (low 8 1000000 n 3) 394756 +
    min (low 8 1000000 n 2) 498127 < 1761467 at h
  simp only [cut27, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

theorem mid28 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    Road2001.cut28.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input28) (Y:=49) (W:=2)
    (i:=1) (j:=0) (l:=2) midBound17_20_10 (by decide +kernel) valid28 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 997349 + min (low 8 1000000 n 3) 385813 +
    min (low 8 1000000 n 2) 486842 < 1805795 at h
  simp only [cut28, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

private def square : Joint :=
  ⟨⟨49,48,1,15,27,66,1000,347695,69113,
   143691324629068789005173588065930700684759524,
   391074261951930690983209022633644135986369833966831934673668214829441889618977666564311970993161187926496422410765716831351717939303914219777981687030907323039960079947893656327185848041927651732197616571188,
   2721627492825938906965888590465849405394331308207484997566250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   35742754191946,370647,211,
   1853620589238918806275589245410333288550903606675480765624047393364928909952606635071090047393364928909952606635071090047393364928909952606635071090047393364928909952606635071090047393364928909952606635072,
   4033,2515085⟩,
    .square ⟨7,2,1685671⟩, .two ⟨2,4,622687⟩ ⟨3,1,246733⟩⟩

private theorem numeric : square.numeric 1000000 100000000 := by decide +kernel

private theorem common : square.seed.common :=
  common_from square.seed Erdos699.Peaks.Fourteen.Factors.f5_9_22 (by decide +kernel)

theorem square_bound {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    min (2 * low 9 1000000 n 7) 1685671 +
      (min (low 9 1000000 n 2) 622687 + min (low 9 1000000 n 3) 246733) < 2515085 :=
  hn.joint square numeric common (fun _ => Or.inr rfl)

def squareRow : Row := ⟨⟨1,1,0,1⟩, ⟨582682,246733,0,842835⟩, 1672250⟩

theorem square_row {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    squareRow.holds (levels n) := by
  have source := square_bound hn
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 7) 842835 + min (low 9 1000000 n 2) 582682 +
      min (low 9 1000000 n 3) 246733 < 1672250 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  simp only [squareRow, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  clear * - h
  omega

def rows : List Row := [Road2001.cut23, Road2001.cut24, Road2001.cut25,
  Road2001.cut26, Road2001.cut27, Road2001.cut28, squareRow] ++ Flip0261.rows

theorem valid_all {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    ProductTree.Valid rows (levels n) := by
  unfold ProductTree.Valid rows
  rw [List.forall_mem_append]
  refine ⟨?_, valid hn⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨mid23 hn, mid24 hn, mid25 hn, mid26 hn, mid27 hn, mid28 hn, square_row hn,
    fun _ => trivial⟩

/-- A coordinatewise exclusion, valid even when the position of 5 is unknown. -/
theorem midpoint_split {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    low 9 1000000 n 2 < 533316 ∨ low 9 1000000 n 3 < 429196 ∨
      low 9 1000000 n 7 < 836233 := by
  have h := mid25 hn
  simp only [Road2001.cut25, Row.holds, Row.value, levels, Quad.pack, one_mul,
    zero_mul, min_self] at h
  clear * - h
  omega

end Erdos699.Peaks.Eight.ReverseSeven
