module

public import Erdos699.EightEarlyFlip2104EstimatesPart0
public import Erdos699.EightEarlyFlip2104Negative
public import Erdos699.EightEarlyFlipTransfer
public import Erdos699.EightJointSlots
public import Erdos699.FourteenGcd3_9_11
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.NineExtraRows2
public import Erdos699.NineMoreRows

/-!
# Capped inequalities for position pattern 2104
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip2104.Part3
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut39 : Row := ⟨⟨1,1,1,0⟩, ⟨527331,652331,612212,0⟩, 1771484⟩

theorem bound39 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut39.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 652331 + min (low 9 1000000 n 5) 612212 + min (low 9 1000000 n 2) 527331 < 1771484 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound111_bound (s3:=1) (s5:=0) (s2:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut39, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut40 : Row := ⟨⟨1,1,1,0⟩, ⟨570016,584895,661768,0⟩, 1810072⟩

theorem bound40 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut40.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 584895 + min (low 9 1000000 n 5) 661768 + min (low 9 1000000 n 2) 570016 < 1810072 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound144_bound (s3:=1) (s5:=0) (s2:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut40, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut41 : Row := ⟨⟨1,1,1,0⟩, ⟨474464,752008,550836,0⟩, 1747277⟩

theorem bound41 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut41.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 752008 + min (low 9 1000000 n 5) 550836 + min (low 9 1000000 n 2) 474464 < 1747277 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound155_bound (s3:=1) (s5:=0) (s2:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut41, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut42 : Row := ⟨⟨1,1,1,0⟩, ⟨498381,718105,578603,0⟩, 1758839⟩

theorem bound42 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut42.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 718105 + min (low 9 1000000 n 5) 578603 + min (low 9 1000000 n 2) 498381 < 1758839 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound169_bound (s3:=1) (s5:=0) (s2:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut42, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut43 : Row := ⟨⟨1,1,1,0⟩, ⟨432098,821832,501651,0⟩, 1696213⟩

theorem bound43 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut43.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 821832 + min (low 9 1000000 n 5) 501651 + min (low 9 1000000 n 2) 432098 < 1696213 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound184_bound (s3:=1) (s5:=0) (s2:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut43, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut44 : Row := ⟨⟨1,1,1,0⟩, ⟨598267,571054,694567,0⟩, 1863660⟩

theorem bound44 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut44.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 571054 + min (low 9 1000000 n 5) 694567 + min (low 9 1000000 n 2) 598267 < 1863660 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact AP.Flip.rowNew104_97_bound (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut44, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut45 : Row := ⟨⟨1,1,1,0⟩, ⟨609306,537150,707383,0⟩, 1853635⟩

theorem bound45 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut45.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 537150 + min (low 9 1000000 n 5) 707383 + min (low 9 1000000 n 2) 609306 < 1853635 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact AP.Flip.rowNew104_179_bound (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut45, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut46 : Row := ⟨⟨1,1,1,0⟩, ⟨596804,578213,692868,0⟩, 1866972⟩

theorem bound46 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut46.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 578213 + min (low 9 1000000 n 5) 692868 + min (low 9 1000000 n 2) 596804 < 1866972 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact AP.Flip.rowNew104_211_bound (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut46, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut47 : Row := ⟨⟨1,1,1,0⟩, ⟨601238,562480,698016,0⟩, 1861124⟩

theorem bound47 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut47.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 562480 + min (low 9 1000000 n 5) 698016 + min (low 9 1000000 n 2) 601238 < 1861124 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact AP.Flip.rowNew104_244_bound (i:=1) (j:=0) (l:=2)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut47, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut48 : Row := ⟨⟨1,1,1,0⟩, ⟨621392,886394,360706,0⟩, 1808818⟩

theorem bound48 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut48.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1772789 +
      (min (low 9 1000000 n 2) 621392 + min (low 9 1000000 n 5) 360706) < 2635537 :=
    hn.joint Nine.Rows.u10 Nine.Rows.u10_numeric Nine.Rows.u10_common
      (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 886394 + min (low 9 1000000 n 2) 621392 + min (low 9 1000000 n 5) 360706 < 1808818 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut48, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut49 : Row := ⟨⟨1,1,1,0⟩, ⟨538658,896442,312681,0⟩, 1706091⟩

theorem bound49 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut49.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1792884 +
      (min (low 9 1000000 n 2) 538658 + min (low 9 1000000 n 5) 312681) < 2560843 :=
    hn.joint Nine.Rows.v39 Nine.Rows.v39_numeric Nine.Rows.v39_common
      (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 896442 + min (low 9 1000000 n 2) 538658 + min (low 9 1000000 n 5) 312681 < 1706091 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut49, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private def r50 : Joint :=
  ⟨⟨81,80,1,15,45,55,1000,616787,147396,
   835203233689782745308888524166587837429336313770,
   1207619415722670379994617020334118859855712218594930985282423146063901361104963900867960255751618366093304294333380483564576386917627214269877566697967006937013811981500409586249802073185207289953479414884503467553355305395263036276865046911638741291,
   1445898872786704894237286176316866193241962766371091629827180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   72420350832518,299293,1283,
   941372069601800042226111168979752059010005234362959409870241621200311769290724863600935307872174590802805923616523772408417770849571317225253312548713951675759937646141855027279812938425565081839438815276695245518316445830085736554949337490257210,
   5924,2445561⟩,
   .square ⟨3,4,1328234⟩, .two ⟨2,4,718305⟩ ⟨5,1,416963⟩⟩

private theorem numeric50 : r50.numeric 1000000 100000000 := by decide +kernel

private theorem common50 : r50.seed.common :=
  common_from r50.seed Erdos699.Peaks.Fourteen.Factors.f3_9_11 (by decide +kernel)

def cut50 : Row := ⟨⟨1,1,1,0⟩, ⟨718305,664117,416963,0⟩, 1790415⟩

theorem bound50 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut50.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1328234 +
      (min (low 9 1000000 n 2) 718305 + min (low 9 1000000 n 5) 416963) < 2445561 :=
    hn.joint r50 numeric50 common50 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 664117 + min (low 9 1000000 n 2) 718305 + min (low 9 1000000 n 5) 416963 < 1790415 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut50, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private def r51 : Joint :=
  ⟨⟨81,80,1,18,63,57,1000,617362,170693,
   3261632719777936913031471685095319141869278147788386450943,
   109223917631797424521415204977527888257589264345127504051509363965400207814045732868409746179808029666569584655927706444521529542381439471040899536283019988865772408416752453133309773193002745847600909352995741088187568446089191836859976338186024163530949872783127750800288651444302396381324741930861,
   33487497478124666079162005302502046962056934752759762580720300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   72623081439470,249274,124016,
   880866893390032158394011937684838769416640745865609253290115791510772803509224616178557605470261901690104502644820023222809960005160624435556702360985679267191330150948264740033544058831118565346406915236743645981163720810218036382402270674751644949038833698877564185266417236485614759385885693,
   8391,2434087⟩,
   .square ⟨3,4,1185272⟩, .two ⟨2,4,807649⟩ ⟨5,1,468825⟩⟩

private theorem numeric51 : r51.numeric 1000000 100000000 := by decide +kernel

private theorem common51 : r51.seed.common :=
  common_from r51.seed Erdos699.Peaks.Fourteen.Factors.f6_21_19 (by decide +kernel)

def cut51 : Row := ⟨⟨1,1,1,0⟩, ⟨807649,592636,468825,0⟩, 1855281⟩

theorem bound51 {n : ℕ} (hn : JointSlots.Input n ⟨2,1,0,4⟩) : cut51.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1185272 +
      (min (low 9 1000000 n 2) 807649 + min (low 9 1000000 n 5) 468825) < 2434087 :=
    hn.joint r51 numeric51 common51 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 592636 + min (low 9 1000000 n 2) 807649 + min (low 9 1000000 n 5) 468825 < 1855281 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut51, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Flip2104.Part3
