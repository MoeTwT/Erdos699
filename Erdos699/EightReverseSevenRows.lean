module

public import Erdos699.EightEarlyFlip0261Rows
import all Erdos699.EightEarlyFlip0261Part0
import all Erdos699.EightEarlyFlip0261Part1
import all Erdos699.EightEarlyFlip0261Part2
import all Erdos699.EightEarlyFlip0261Part3

/-!
# The 2,0,t,1 order with 7 at the midpoint

The first 34 bounds depend only on the size of the row. The five square
bounds use the midpoint identity, which is invariant under reversal.
The last five use the ordered endpoints 0 and 2 in the original estimates.
No step depends on the position of the power of 5.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ReverseSeven
open Slots Nine Nine.Combine Fourteen ProductBound Flip0261
open Flip0261.Part0 Flip0261.Part1 Flip0261.Part2 Flip0261.Part3

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private theorem row0 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut0.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 711560 + min (low 9 1000000 n 2) 673417 < 1384263 :=
    Twins.estimate hn.large hn.hn14 r0 numeric0 common0
  clear hn
  simp only [cut0, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row1 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut1.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 940419 + min (low 9 1000000 n 2) 569605 < 1502135 :=
    Twins.estimate hn.large hn.hn14 r1 numeric1 common1
  clear hn
  simp only [cut1, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row2 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut2.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 857456 + min (low 9 1000000 n 7) 687766 < 1528811 :=
    Twins.estimate hn.large hn.hn14 r2 numeric2 common2
  clear hn
  simp only [cut2, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row3 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut3.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 826406 + min (low 9 1000000 n 2) 677826 < 1496118 :=
    Twins.estimate hn.large hn.hn14 r3 numeric3 common3
  clear hn
  simp only [cut3, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row4 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut4.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 841039 + min (low 9 1000000 n 5) 703020 < 1533206 :=
    Twins.estimate hn.large hn.hn14 r4 numeric4 common4
  clear hn
  simp only [cut4, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row5 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut5.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 927780 + min (low 9 1000000 n 5) 607991 < 1533483 :=
    Twins.estimate hn.large hn.hn14 r5 numeric5 common5
  clear hn
  simp only [cut5, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row6 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut6.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 861347 + min (low 9 1000000 n 5) 673465 < 1532244 :=
    Twins.estimate hn.large hn.hn14 r6 numeric6 common6
  clear hn
  simp only [cut6, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row7 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut7.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 722469 + min (low 9 1000000 n 3) 703212 < 1423518 :=
    Twins.estimate hn.large hn.hn14 r7 numeric7 common7
  clear hn
  simp only [cut7, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row8 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut8.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 627337 + min (low 9 1000000 n 3) 749392 < 1376104 :=
    Twins.estimate hn.large hn.hn14 r8 numeric8 common8
  clear hn
  simp only [cut8, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row9 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut9.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 757182 + min (low 9 1000000 n 3) 678375 < 1431177 :=
    Twins.estimate hn.large hn.hn14 r9 numeric9 common9
  clear hn
  simp only [cut9, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row10 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut10.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 423445 + min (low 9 1000000 n 3) 921335 < 1339097 :=
    Twins.estimate hn.large hn.hn14 r10 numeric10 common10
  clear hn
  simp only [cut10, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row11 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut11.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 722032 + min (low 9 1000000 n 7) 723936 < 1445639 :=
    Twins.estimate hn.large hn.hn14 r11 numeric11 common11
  clear hn
  simp only [cut11, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row12 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut12.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 699137 + min (low 9 1000000 n 7) 734441 < 1432670 :=
    Twins.estimate hn.large hn.hn14 r12 numeric12 common12
  clear hn
  simp only [cut12, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row13 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut13.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 835254 + min (low 9 1000000 n 3) 890731 < 1725466 :=
    Twins.estimate hn.large hn.hn14 r13 numeric13 common13
  clear hn
  simp only [cut13, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row14 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut14.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 874914 + min (low 9 1000000 n 2) 667753 < 1523197 :=
    Twins.estimate hn.large hn.hn14 r14 numeric14 common14
  clear hn
  simp only [cut14, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row15 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut15.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 747391 + min (low 9 1000000 n 2) 707326 < 1417473 :=
    Twins.estimate hn.large hn.hn14 r15 numeric15 common15
  clear hn
  simp only [cut15, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row16 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut16.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 684403 + min (low 9 1000000 n 2) 842031 < 1518167 :=
    Twins.estimate hn.large hn.hn14 r16 numeric16 common16
  clear hn
  simp only [cut16, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row17 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut17.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 593491 + min (low 9 1000000 n 2) 886858 < 1478945 :=
    Twins.estimate hn.large hn.hn14 r17 numeric17 common17
  clear hn
  simp only [cut17, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row18 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut18.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 547309 + min (low 9 1000000 n 2) 941765 < 1486335 :=
    Twins.estimate hn.large hn.hn14 r18 numeric18 common18
  clear hn
  simp only [cut18, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row19 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut19.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 498467 + min (low 9 1000000 n 2) 968322 < 1464151 :=
    Twins.estimate hn.large hn.hn14 r19 numeric19 common19
  clear hn
  simp only [cut19, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row20 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut20.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 870616 + min (low 9 1000000 n 2) 633805 < 1504172 :=
    Twins.estimate hn.large hn.hn14 r20 numeric20 common20
  clear hn
  simp only [cut20, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row21 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut21.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 887973 + min (low 9 1000000 n 5) 642642 < 1526613 :=
    Twins.estimate hn.large hn.hn14 r21 numeric21 common21
  clear hn
  simp only [cut21, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row22 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut22.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 750184 + min (low 9 1000000 n 7) 702011 < 1427730 :=
    Twins.estimate hn.large hn.hn14 r22 numeric22 common22
  clear hn
  simp only [cut22, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row23 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut23.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 609433 + min (low 9 1000000 n 3) 812005 < 1409159 :=
    Twins.estimate hn.large hn.hn14 r23 numeric23 common23
  clear hn
  simp only [cut23, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row24 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut24.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 560871 + min (low 9 1000000 n 3) 820744 < 1380989 :=
    Twins.estimate hn.large hn.hn14 r24 numeric24 common24
  clear hn
  simp only [cut24, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row25 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut25.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 539416 + min (low 9 1000000 n 3) 828470 < 1366850 :=
    Twins.estimate hn.large hn.hn14 r25 numeric25 common25
  clear hn
  simp only [cut25, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row26 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut26.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 509789 + min (low 9 1000000 n 3) 867327 < 1373608 :=
    Twins.estimate hn.large hn.hn14 r26 numeric26 common26
  clear hn
  simp only [cut26, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row27 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut27.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 632300 + min (low 9 1000000 n 7) 764490 < 1381665 :=
    Twins.estimate hn.large hn.hn14 r27 numeric27 common27
  clear hn
  simp only [cut27, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row28 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut28.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 394807 + min (low 9 1000000 n 7) 979816 < 1351911 :=
    Twins.estimate hn.large hn.hn14 r28 numeric28 common28
  clear hn
  simp only [cut28, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row29 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut29.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 792612 + min (low 9 1000000 n 5) 725638 < 1508730 :=
    Twins.estimate hn.large hn.hn14 r29 numeric29 common29
  clear hn
  simp only [cut29, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row30 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut30.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 718405 + min (low 9 1000000 n 5) 812379 < 1520866 :=
    Twins.estimate hn.large hn.hn14 r30 numeric30 common30
  clear hn
  simp only [cut30, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row31 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut31.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 879397 + min (low 9 1000000 n 5) 662237 < 1531981 :=
    Twins.estimate hn.large hn.hn14 r31 numeric31 common31
  clear hn
  simp only [cut31, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row32 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut32.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 937660 + min (low 9 1000000 n 3) 578714 < 1493621 :=
    Twins.estimate hn.large hn.hn14 r32 numeric32 common32
  clear hn
  simp only [cut32, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row33 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut33.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 578734 + min (low 9 1000000 n 3) 812620 < 1388742 :=
    Twins.estimate hn.large hn.hn14 r33 numeric33 common33
  clear hn
  simp only [cut33, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private theorem row34 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut34.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 7) 1574002 +
      (min (low 9 1000000 n 2) 666744 + min (low 9 1000000 n 3) 264191) < 2471988 :=
    hn.joint r34 numeric34 common34 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 7) 787001 + min (low 9 1000000 n 2) 666744 + min (low 9 1000000 n 3) 264191 < 1701462 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut34, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row35 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut35.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 7) 1574002 +
      (min (low 9 1000000 n 2) 666744 + min (low 9 1000000 n 3) 264191) < 2471988 :=
    hn.joint r35 numeric35 common35 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 7) 787001 + min (low 9 1000000 n 2) 635795 + min (low 9 1000000 n 3) 264191 < 1685987 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut35, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row36 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut36.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 7) 1326529 +
      (min (low 9 1000000 n 2) 885974 + min (low 9 1000000 n 3) 351058) < 2509467 :=
    hn.joint r36 numeric36 common36 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 7) 663264 + min (low 9 1000000 n 2) 885974 + min (low 9 1000000 n 3) 351058 < 1873250 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut36, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row37 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut37.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 7) 1232893 +
      (min (low 9 1000000 n 2) 936886 + min (low 9 1000000 n 3) 371232) < 2505148 :=
    hn.joint r37 numeric37 common37 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 7) 616446 + min (low 9 1000000 n 2) 909023 + min (low 9 1000000 n 3) 371232 < 1892702 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut37, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row38 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut38.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 7) 1508749 +
      (min (low 9 1000000 n 2) 537427 + min (low 9 1000000 n 3) 851802) < 2882321 :=
    hn.joint r38 numeric38 common38 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 7) 754374 + min (low 9 1000000 n 2) 537427 + min (low 9 1000000 n 3) 836146 < 2127947 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut38, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row39 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut39.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 804865 + min (low 9 1000000 n 3) 469553 + min (low 9 1000000 n 2) 592511 < 1860991 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e7,d7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
    rw [e2,e3,e7]
    exact Estimates.bound39 (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d7 d3 d2 (by decide) (by decide)
  clear hn
  simp only [cut39, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row40 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut40.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 891578 + min (low 9 1000000 n 3) 398495 + min (low 9 1000000 n 2) 502845 < 1768680 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e7,d7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
    rw [e2,e3,e7]
    exact Estimates.bound40 (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d7 d3 d2 (by decide) (by decide)
  clear hn
  simp only [cut40, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row41 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut41.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 629633 + min (low 9 1000000 n 3) 628006 + min (low 9 1000000 n 2) 792456 < 2042535 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e7,d7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
    rw [e2,e3,e7]
    exact Estimates.bound41 (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d7 d3 d2 (by decide) (by decide)
  clear hn
  simp only [cut41, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row42 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut42.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 604936 + min (low 9 1000000 n 3) 658669 + min (low 9 1000000 n 2) 831147 < 2075425 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e7,d7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
    rw [e2,e3,e7]
    exact Estimates.bound42 (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d7 d3 d2 (by decide) (by decide)
  clear hn
  simp only [cut42, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private theorem row43 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) : cut43.holds (levels n) := by
  have h : min (low 9 1000000 n 7) 678990 + min (low 9 1000000 n 3) 642660 + min (low 9 1000000 n 2) 810947 < 2089335 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e7,d7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
    rw [e2,e3,e7]
    exact Estimates.bound43 (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d7 d3 d2 (by decide) (by decide)
  clear hn
  simp only [cut43, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

theorem valid {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    ProductTree.Valid Flip0261.rows (levels n) := by
  unfold ProductTree.Valid Flip0261.rows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨row0 hn,
    row1 hn,
    row2 hn,
    row3 hn,
    row4 hn,
    row5 hn,
    row6 hn,
    row7 hn,
    row8 hn,
    row9 hn,
    row10 hn,
    row11 hn,
    row12 hn,
    row13 hn,
    row14 hn,
    row15 hn,
    row16 hn,
    row17 hn,
    row18 hn,
    row19 hn,
    row20 hn,
    row21 hn,
    row22 hn,
    row23 hn,
    row24 hn,
    row25 hn,
    row26 hn,
    row27 hn,
    row28 hn,
    row29 hn,
    row30 hn,
    row31 hn,
    row32 hn,
    row33 hn,
    row34 hn,
    row35 hn,
    row36 hn,
    row37 hn,
    row38 hn,
    row39 hn,
    row40 hn,
    row41 hn,
    row42 hn,
    row43 hn, fun _ => trivial⟩

theorem bound {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    Quad.dot ⟨116,77,32,93⟩ (levels n) < 230999000 :=
  Flip0261.upper ((show 9 ≤ 14 by decide).trans hn.hn14) (valid hn)

theorem of_pack {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,t,1⟩) : JointSlots.Input n ⟨2,0,t,1⟩ := by
  rw [← hw]
  exact JointSlots.input hij hj hbad
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩ (hd 2) (hd 3) (hd 5) (hd 7)

end Erdos699.Peaks.Eight.ReverseSeven
