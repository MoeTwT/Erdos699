module

public import Erdos699.EightCuts237Third
public import Erdos699.EightEarlyFlip0125EstimatesPart0
public import Erdos699.EightEarlyFlip0125Negative
public import Erdos699.EightEarlyFlipTransfer
public import Erdos699.EightJointSlots
public import Erdos699.FourteenGcd3_9_11
public import Erdos699.FourteenGcd6_19_21
public import Erdos699.NineExtraRows2

/-!
# Capped inequalities for position pattern 0125
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip0125.Part3
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut30 : Row := ⟨⟨1,1,0,1⟩, ⟨584497,870017,0,913192⟩, 2317782⟩

theorem bound30 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut30.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 584497 + min (low 9 1000000 n 3) 870017 + min (low 9 1000000 n 7) 913192 < 2317782 :=
    Erdos699.Peaks.Eight.Grid.StrongerThird.cut0 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear hn
  simp only [cut30, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut31 : Row := ⟨⟨1,1,1,0⟩, ⟨603015,637170,700078,0⟩, 1881209⟩

theorem bound31 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut31.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 637170 + min (low 9 1000000 n 5) 700078 + min (low 9 1000000 n 2) 603015 < 1881209 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=0) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=2) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound53_bound (s3:=1) (s5:=2) (s2:=0)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut31, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut32 : Row := ⟨⟨1,1,1,0⟩, ⟨527331,652331,612212,0⟩, 1771484⟩

theorem bound32 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut32.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 652331 + min (low 9 1000000 n 5) 612212 + min (low 9 1000000 n 2) 527331 < 1771484 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=0) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=2) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound111_bound (s3:=1) (s5:=2) (s2:=0)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut32, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut33 : Row := ⟨⟨1,1,1,0⟩, ⟨498381,718105,578603,0⟩, 1758839⟩

theorem bound33 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut33.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 718105 + min (low 9 1000000 n 5) 578603 + min (low 9 1000000 n 2) 498381 < 1758839 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=0) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=2) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound169_bound (s3:=1) (s5:=2) (s2:=0)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut33, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut34 : Row := ⟨⟨1,1,1,0⟩, ⟨432098,821832,501651,0⟩, 1696213⟩

theorem bound34 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut34.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 821832 + min (low 9 1000000 n 5) 501651 + min (low 9 1000000 n 2) 432098 < 1696213 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=0) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=2) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bound184_bound (s3:=1) (s5:=2) (s2:=0)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut34, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut35 : Row := ⟨⟨1,1,1,0⟩, ⟨597404,574430,693564,0⟩, 1864976⟩

theorem bound35 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut35.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 574430 + min (low 9 1000000 n 5) 693564 + min (low 9 1000000 n 2) 597404 < 1864976 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=0) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=2) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact AP.Flip.rowNew125_127_bound (i:=1) (j:=2) (l:=0)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut35, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut36 : Row := ⟨⟨1,1,1,0⟩, ⟨606229,546691,703810,0⟩, 1856313⟩

theorem bound36 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut36.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 546691 + min (low 9 1000000 n 5) 703810 + min (low 9 1000000 n 2) 606229 < 1856313 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=0) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=1) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=2) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact AP.Flip.rowNew125_215_bound (i:=1) (j:=2) (l:=0)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut36, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut37 : Row := ⟨⟨1,1,1,0⟩, ⟨538658,896442,312681,0⟩, 1706091⟩

theorem bound37 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut37.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1792884 +
      (min (low 9 1000000 n 2) 538658 + min (low 9 1000000 n 5) 312681) < 2560843 :=
    hn.joint Nine.Rows.v39 Nine.Rows.v39_numeric Nine.Rows.v39_common
      (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 896442 + min (low 9 1000000 n 2) 538658 + min (low 9 1000000 n 5) 312681 < 1706091 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut37, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private def r38 : Joint :=
  ⟨⟨81,80,1,15,55,45,1000,617554,180185,
   850911828757624422019862480315882190876211357387,
   1046857030658225912750985896158017513716859731818290387554094425256158585558178412929670445904835412958482881579601884652369349769312317461160159425805267732531327192725251342299304715246698925357778193913183363307337932367573325872641332315732303603,
   1230276736662003226921562461052696597757754956619770257104680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   72690859996774,299398,1283,
   816055037278757859921354207976659065438137981623803696068051441932969602494154325798908807482462977396726422447388932190179267342166796570537802026500389711613406079501169134840218238503507404520654715510522213561964146531566640685892439594699923,
   5921,2445797⟩,
   .square ⟨3,4,1138884⟩, .two ⟨2,4,838315⟩ ⟨5,1,486626⟩⟩

private theorem numeric38 : r38.numeric 1000000 100000000 := by decide +kernel

private theorem common38 : r38.seed.common :=
  common_from r38.seed Erdos699.Peaks.Fourteen.Factors.f3_11_9 (by decide +kernel)

def cut38 : Row := ⟨⟨1,1,1,0⟩, ⟨838315,569442,486626,0⟩, 1885369⟩

theorem bound38 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut38.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1138884 +
      (min (low 9 1000000 n 2) 838315 + min (low 9 1000000 n 5) 486626) < 2445797 :=
    hn.joint r38 numeric38 common38 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 569442 + min (low 9 1000000 n 2) 838315 + min (low 9 1000000 n 5) 486626 < 1885369 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut38, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private def r39 : Joint :=
  ⟨⟨81,80,1,18,63,57,1000,617362,170693,
   3261632719777936913031471685095319141869278147788386450943,
   109223917631797424521415204977527888257589264345127504051509363965400207814045732868409746179808029666569584655927706444521529542381439471040899536283019988865772408416752453133309773193002745847600909352995741088187568446089191836859976338186024163530949872783127750800288651444302396381324741930861,
   33487497478124666079162005302502046962056934752759762580720300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   72623081439470,249274,124016,
   880866893390032158394011937684838769416640745865609253290115791510772803509224616178557605470261901690104502644820023222809960005160624435556702360985679267191330150948264740033544058831118565346406915236743645981163720810218036382402270674751644949038833698877564185266417236485614759385885693,
   8391,2434087⟩,
   .square ⟨3,4,1185272⟩, .two ⟨2,4,807649⟩ ⟨5,1,468825⟩⟩

private theorem numeric39 : r39.numeric 1000000 100000000 := by decide +kernel

private theorem common39 : r39.seed.common :=
  common_from r39.seed Erdos699.Peaks.Fourteen.Factors.f6_21_19 (by decide +kernel)

def cut39 : Row := ⟨⟨1,1,1,0⟩, ⟨807649,592636,468825,0⟩, 1855281⟩

theorem bound39 {n : ℕ} (hn : JointSlots.Input n ⟨0,1,2,5⟩) : cut39.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1185272 +
      (min (low 9 1000000 n 2) 807649 + min (low 9 1000000 n 5) 468825) < 2434087 :=
    hn.joint r39 numeric39 common39 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 592636 + min (low 9 1000000 n 2) 807649 + min (low 9 1000000 n 5) 468825 < 1855281 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut39, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Flip0125.Part3
