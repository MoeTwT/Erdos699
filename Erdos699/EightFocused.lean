module

public import Erdos699.EightSurviving
public import Erdos699.EightEarlyOnlyFour
public import Erdos699.EightEarlyOddSeven
public import Erdos699.EightEarlyOddThree
public import Erdos699.EightEarlyEndSix
public import Erdos699.EightEarlyWideFour
public import Erdos699.EightEarlyFlatThree
public import Erdos699.EightEarlyFlatSeven
public import Erdos699.EightEarlyVarSeven
public import Erdos699.EightEarlyVarThree
public import Erdos699.EightEarlyTrimSeven
public import Erdos699.EightJoint35s
public import Erdos699.EightSixRight
public import Erdos699.EightSixLeft
public import Erdos699.EightProduct00121102
public import Erdos699.EightProduct0121
public import Erdos699.EightProduct01221022
public import Erdos699.EightProduct1020
public import Erdos699.EightProduct2101
public import Erdos699.EightProduct0102
public import Erdos699.EightProduct0201
public import Erdos699.EightProduct2010
public import Erdos699.EightProduct1012
public import Erdos699.EightProduct02111200
public import Erdos699.EightProduct20112100
public import Erdos699.EightProduct0221
public import Erdos699.EightProduct1210
public import Erdos699.EightExclude1034
public import Erdos699.EightExclude3150
public import Erdos699.EightExclude1430
public import Erdos699.EightExclude1403
public import Erdos699.EightExclude1304
public import Erdos699.EightExclude1043

/-!
# Necessary placements after joint estimates for shared positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192

def focused : List Quad :=
  surviving.filter fun w => decide (
    w ∉ OnlyFour.excluded ∧
    w ∉ OddSeven.excluded ∧
    w ∉ OddThree.excluded ∧
    w ∉ EndSix.excluded ∧
    w ∉ WideFour.excluded ∧
    w ∉ FlatThree.excluded ∧
    w ∉ FlatSeven.excluded ∧
    w ∉ VarSeven.excluded ∧
    w ∉ VarThree.excluded ∧
    w ∉ TrimSeven.excluded ∧
    w ∉ Joint35.excluded ∧
    w ∉ SixRight.excluded ∧
    w ∉ SixLeft.excluded ∧
    w ∉ Product00121102.excluded ∧
    w ∉ Product0121.excluded ∧
    w ∉ Product01221022.excluded ∧
    w ∉ Product1020.excluded ∧
    w ∉ Product2101.excluded ∧
    w ∉ Product0102.excluded ∧
    w ∉ Product0201.excluded ∧
    w ∉ Product2010.excluded ∧
    w ∉ Product1012.excluded ∧
    w ∉ Product02111200.excluded ∧
    w ∉ Product20112100.excluded ∧
    w ∉ Product0221.excluded ∧
    w ∉ Product1210.excluded ∧
    w ≠ ⟨1,0,3,4⟩ ∧
    w ≠ ⟨3,1,5,0⟩ ∧
    w ≠ ⟨1,4,3,0⟩ ∧
    w ≠ ⟨1,4,0,3⟩ ∧
    w ≠ ⟨1,3,0,4⟩ ∧
    w ≠ ⟨1,0,4,3⟩)

theorem focused_length : focused.length = 100 := by decide +kernel

theorem focused_cover {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Quad.pack pos ∈ focused := by
  refine List.mem_filter.mpr ⟨surviving_cover hij hj hbad ht hd, decide_eq_true ?_⟩
  refine ⟨OnlyFour.impossible hij hj hbad ht hd,
    OddSeven.impossible hij hj hbad ht hd,
    OddThree.impossible hij hj hbad ht hd,
    EndSix.impossible hij hj hbad ht hd,
    WideFour.impossible hij hj hbad ht hd,
    FlatThree.impossible hij hj hbad ht hd,
    FlatSeven.impossible hij hj hbad ht hd,
    VarSeven.impossible hij hj hbad ht hd,
    VarThree.impossible hij hj hbad ht hd,
    TrimSeven.impossible hij hj hbad ht hd,
    Joint35.impossible hij hj hbad ht hd,
    SixRight.impossible hij hj hbad ht hd,
    SixLeft.impossible hij hj hbad ht hd,
    Product00121102.impossible hij hj hbad ht hd,
    Product0121.impossible hij hj hbad ht hd,
    Product01221022.impossible hij hj hbad ht hd,
    Product1020.impossible hij hj hbad ht hd,
    Product2101.impossible hij hj hbad ht hd,
    Product0102.impossible hij hj hbad ht hd,
    Product0201.impossible hij hj hbad ht hd,
    Product2010.impossible hij hj hbad ht hd,
    Product1012.impossible hij hj hbad ht hd,
    Product02111200.impossible hij hj hbad ht hd,
    Product20112100.impossible hij hj hbad ht hd,
    Product0221.impossible hij hj hbad ht hd,
    Product1210.impossible hij hj hbad ht hd,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · intro h
    exact no_1034 hij hj hbad ht hd (congrArg Quad.a h) (congrArg Quad.b h)
      (congrArg Quad.c h) (congrArg Quad.d h)
  · intro h
    exact no_3150 hij hj hbad ht hd (congrArg Quad.a h) (congrArg Quad.b h)
      (congrArg Quad.c h) (congrArg Quad.d h)
  · intro h
    exact no_1430 hij hj hbad ht hd (congrArg Quad.a h) (congrArg Quad.b h)
      (congrArg Quad.c h) (congrArg Quad.d h)
  · intro h
    exact no_1403 hij hj hbad ht hd (congrArg Quad.a h) (congrArg Quad.b h)
      (congrArg Quad.c h) (congrArg Quad.d h)
  · intro h
    exact no_1304 hij hj hbad ht hd (congrArg Quad.a h) (congrArg Quad.b h)
      (congrArg Quad.c h) (congrArg Quad.d h)
  · intro h
    exact no_1043 hij hj hbad ht hd (congrArg Quad.a h) (congrArg Quad.b h)
      (congrArg Quad.c h) (congrArg Quad.d h)

def withoutTwo := focused.filter fun w => decide (2 ∉ [w.a,w.b,w.c,w.d])

theorem withoutTwo_length : withoutTwo.length = 11 := by decide +kernel

def repeated := focused.filter fun w =>
  decide (w.a = w.b ∨ w.a = w.c ∨ w.a = w.d ∨ w.b = w.c ∨ w.b = w.d ∨ w.c = w.d)

theorem repeated_length : repeated.length = 7 := by decide +kernel

theorem withoutTwo_slots : ∀ w ∈ withoutTwo,
    0 ∈ [w.a,w.b,w.c,w.d] ∧ 1 ∈ [w.a,w.b,w.c,w.d] ∧
    3 ∈ [w.a,w.b,w.c,w.d] ∧ 4 ∈ [w.a,w.b,w.c,w.d] := by decide +kernel

theorem two_or_four {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    2 ∈ [pos 2,pos 3,pos 5,pos 7] ∨ 4 ∈ [pos 2,pos 3,pos 5,pos 7] := by
  by_cases h : 2 ∈ [pos 2,pos 3,pos 5,pos 7]
  · exact Or.inl h
  have hc : Quad.pack pos ∈ withoutTwo :=
    List.mem_filter.mpr ⟨focused_cover hij hj hbad ht hd, decide_eq_true h⟩
  exact Or.inr (withoutTwo_slots _ hc).2.2.2

end Erdos699.Peaks.Eight
