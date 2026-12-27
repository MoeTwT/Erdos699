module

public import Erdos699.EightCommonPairs
public import Erdos699.EightJointSlots
public import Erdos699.EightStrongerCross
public import Erdos699.EightStrongerExtra
public import Erdos699.EightStrongerPairs
public import Erdos699.EightStrongerWest
import all Erdos699.EightEarlyFlip0125Part0
import all Erdos699.EightProduct2021Part0

/-!
# Reusing earlier estimates for two prime powers
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FineRows
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut5 : Row := ⟨⟨1,1,0,0⟩, ⟨628775,915382,0,0⟩, 1538717⟩

theorem bound5 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut5.holds (levels n) := by
  exact CommonPairs.bound37 hn.large hn.hn14

def cut6 : Row := ⟨⟨1,1,0,0⟩, ⟨647374,866454,0,0⟩, 1511652⟩

theorem bound6 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut6.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 866454 + min (low 9 1000000 n 2) 647374 < 1511652 :=
    Twins.estimate hn.large hn.hn14 Product2021.Part0.r6 Product2021.Part0.numeric6 Product2021.Part0.common6
  clear hn
  simp only [cut6, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut41 : Row := ⟨⟨0,1,1,0⟩, ⟨0,826268,558674,0⟩, 1381623⟩

theorem bound41 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut41.holds (levels n) := by
  exact CommonPairs.bound65 hn.large hn.hn14

def cut42 : Row := ⟨⟨0,1,1,0⟩, ⟨0,835426,537968,0⟩, 1371288⟩

theorem bound42 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut42.holds (levels n) := by
  have h := Grid.StrongerExtra.cut1 hn.large ((by decide : 9 ≤ 14).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn
  simp only [cut42, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut43 : Row := ⟨⟨0,1,1,0⟩, ⟨0,871878,491261,0⟩, 1362608⟩

theorem bound43 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut43.holds (levels n) := by
  have h := Grid.StrongerWest.cut10 hn.large ((by decide : 9 ≤ 14).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn
  simp only [cut43, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut44 : Row := ⟨⟨0,1,1,0⟩, ⟨0,873646,487569,0⟩, 1360827⟩

theorem bound44 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut44.holds (levels n) := by
  have h := Grid.StrongerCross.cut0 hn.large ((by decide : 9 ≤ 14).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn
  simp only [cut44, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut45 : Row := ⟨⟨0,1,1,0⟩, ⟨0,878297,477910,0⟩, 1354430⟩

theorem bound45 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut45.holds (levels n) := by
  have h := Grid.StrongerPairs.cut0 hn.large ((by decide : 9 ≤ 14).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn
  simp only [cut45, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut46 : Row := ⟨⟨0,1,1,0⟩, ⟨0,892576,455919,0⟩, 1347620⟩

theorem bound46 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut46.holds (levels n) := by
  have h := Grid.StrongerWest.cut1 hn.large ((by decide : 9 ≤ 14).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn
  simp only [cut46, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut47 : Row := ⟨⟨0,1,1,0⟩, ⟨0,897564,450825,0⟩, 1345803⟩

theorem bound47 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut47.holds (levels n) := by
  have h := Grid.StrongerWest.cut8 hn.large ((by decide : 9 ≤ 14).trans hn.hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack, Nat.min_zero, Nat.add_zero] at h
  clear hn
  simp only [cut47, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut48 : Row := ⟨⟨0,1,1,0⟩, ⟨0,901961,443185,0⟩, 1344070⟩

theorem bound48 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut48.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 443185 + min (low 9 1000000 n 3) 901961 < 1344070 :=
    Twins.estimate hn.large hn.hn14 Flip0125.Part0.r8 Flip0125.Part0.numeric8 Flip0125.Part0.common8
  clear hn
  simp only [cut48, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.FineRows
