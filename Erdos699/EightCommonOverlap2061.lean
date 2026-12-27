module

public import Erdos699.EightCommonWeights
public import Erdos699.EightResidualBounds
import all Erdos699.EightResidualBounds

/-!
# Common prime powers within two groups of order 2061

The midpoint estimate supplies a useful split at the level 533316 for
the power of two. In the upper group the level of seven is at most
836232. Complementary subset sums are estimated separately in each
group, using five short box bounds for the sum of levels at 3 and 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.CommonPeaks
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

namespace SixOverlap

private def allACDTree : ProductTree.Branch :=
  (.cut 60 ⟨0,958554,0,727210⟩
    (.tip 1 [])
    (.tip 1 [(1,30),(2,5)])
    (.tip 1 [])
    (.cut 52 ⟨0,924860,398444,0⟩
      (.tip 1 [])
      (.tip 1 [(1,30),(2,21)])
      (.tip 1 [(2,53),(1,52),(2,21)])
      (.tip 1 [])))

private theorem allACDChecked :
    ProductTree.inspect combined ⟨2,68,1,2⟩ 71149136 ⟨676110,999999,704635,999999⟩ allACDTree = true := by
  decide +kernel

private theorem allACDBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (hk : Quad.LE ⟨388473,763120,271845,672235⟩ x)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 1586880 ≤ x.a + x.c + x.d := by
  have h := ProductTree.sound hv hm allACDChecked
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def allABDTree : ProductTree.Branch :=
  (.cut 30 ⟨0,799729,609433,0⟩
    (.tip 1 [])
    (.tip 1 [(16,15),(1,5)])
    (.tip 1 [(16,30),(1,5)])
    (.tip 1 []))

private theorem allABDChecked :
    ProductTree.inspect combined ⟨1,17,39,1⟩ 44592372 ⟨676110,999999,704635,999999⟩ allABDTree = true := by
  decide +kernel

private theorem allABDBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (hk : Quad.LE ⟨388473,763120,271845,672235⟩ x)
    (hl : 258999562 ≤ Quad.dot ⟨90,129,39,99⟩ x) : 2078155 ≤ x.a + x.b + x.d := by
  have h := ProductTree.sound hv hm allABDChecked
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def allADTree : ProductTree.Branch :=
  (.cut 33 ⟨0,867327,506283,0⟩
    (.tip 1 [])
    (.cut 51 ⟨0,801142,585606,0⟩
      (.tip 1 [])
      (.tip 1 [(38,30),(1,5)])
      (.tip 1 [(38,33),(1,5)])
      (.tip 1 []))
    (.cut 52 ⟨0,924860,398369,0⟩
      (.tip 1 [])
      (.tip 1 [(38,55),(1,5)])
      (.tip 1 [(38,52),(1,5)])
      (.tip 1 []))
    (.tip 1 []))

private theorem allADChecked :
    ProductTree.inspect combined ⟨1,68,38,1⟩ 85247251 ⟨676110,999999,704635,999999⟩ allADTree = true := by
  decide +kernel

private theorem allADBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 1223000 ≤ x.a + x.d := by
  have h := ProductTree.sound hv hm allADChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def allBCTree : ProductTree.Branch :=
  (.cut 3 ⟨494545,391918,0,853900⟩
    (.cut 58 ⟨0,874170,0,901392⟩
      (.tip 1 [])
      (.cut 5 ⟨457266,385813,0,962721⟩
        (.tip 1 [(1,35),(28,5)])
        (.tip 1 [(1,35),(28,5)])
        (.tip 1 [])
        (.tip 1 [(1,34),(28,5)]))
      (.tip 1 [])
      (.tip 1 [(1,34),(28,53)]))
    (.cut 57 ⟨0,0,309910,977151⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(1,57),(28,5)])
      (.tip 1 [(1,35),(28,5)]))
    (.tip 1 [])
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.tip 1 [(1,34),(28,53)])
      (.cut 46 ⟨592511,469553,0,798929⟩
        (.tip 1 [(1,34),(28,76)])
        (.tip 1 [(1,34),(28,41)])
        (.tip 1 [])
        (.cut 22 ⟨670083,747391,0,0⟩
          (.tip 1 [(1,34),(28,41)])
          (.tip 1 [(1,34),(28,41)])
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 54 ⟨629838,887623,0,0⟩
        (.tip 1 [(1,34),(28,53)])
        (.tip 1 [(1,34),(28,21)])
        (.tip 1 [])
        (.tip 1 []))))

private theorem allBCChecked :
    ProductTree.inspect combined ⟨68,28,1,68⟩ 123735246 ⟨676110,999999,704635,999999⟩ allBCTree = true := by
  decide +kernel

private theorem allBCBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (hk : Quad.LE ⟨388473,763120,271845,672235⟩ x)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 1127000 ≤ x.b + x.c := by
  have h := ProductTree.sound hv hm allBCChecked
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def allABTree : ProductTree.Branch :=
  (.cut 61 ⟨0,0,463510,889549⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 35 ⟨0,0,391919,959994⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 57 ⟨0,0,312255,974789⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(38,57),(1,5)])
        (.tip 1 [(38,35),(1,5)]))
      (.cut 56 ⟨0,0,423497,924815⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(38,35),(1,53)])
        (.tip 1 [(38,56),(1,53)])))
    (.cut 63 ⟨0,0,570096,843358⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 62 ⟨0,0,529792,883951⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(38,62),(1,53)])
        (.cut 32 ⟨0,827449,539416,0⟩
          (.tip 1 [])
          (.tip 1 [(38,63),(1,47)])
          (.tip 1 [(38,62),(1,53)])
          (.tip 1 [])))
      (.cut 34 ⟨0,0,617178,764490⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(38,34),(1,53)])
        (.tip 1 [(38,34),(1,53)]))))

private theorem allABChecked :
    ProductTree.inspect combined ⟨1,1,38,68⟩ 83037676 ⟨676110,999999,704635,999999⟩ allABTree = true := by
  decide +kernel

private theorem allABBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 1260000 ≤ x.a + x.b := by
  have h := ProductTree.sound hv hm allABChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def allCDTree : ProductTree.Branch :=
  (.cut 8 ⟨569605,932531,0,0⟩
    (.cut 60 ⟨0,958117,0,727642⟩
      (.tip 1 [])
      (.tip 1 [(1,30),(56,8),(11,5)])
      (.tip 1 [])
      (.tip 1 [(11,53),(1,30),(56,8)]))
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.tip 1 [(1,30),(11,5)])
      (.tip 1 [(1,30),(56,10),(11,5)])
      (.tip 1 [])
      (.cut 54 ⟨630521,886941,0,0⟩
        (.cut 52 ⟨0,924860,398370,0⟩
          (.tip 1 [])
          (.tip 1 [(1,30),(67,54)])
          (.cut 75 ⟨613286,928836,0,745982⟩
            (.tip 1 [(1,52),(56,8),(11,73)])
            (.tip 1 [(57,54),(11,71)])
            (.tip 1 [])
            (.cut 54 ⟨629008,888453,0,0⟩
              (.tip 1 [(1,52),(56,8),(11,71)])
              (.tip 1 [(68,54)])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [(1,34),(68,21)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem allCDChecked :
    ProductTree.inspect combined ⟨68,68,1,11⟩ 114726611 ⟨676110,999999,704635,999999⟩ allCDTree = true := by
  decide +kernel

private theorem allCDBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (hk : Quad.LE ⟨388473,763120,271845,672235⟩ x)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 1030000 ≤ x.c + x.d := by
  have h := ProductTree.sound hv hm allCDChecked
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def allACTree : ProductTree.Branch :=
  (.cut 20 ⟨0,890214,0,835254⟩
    (.tip 1 [])
    (.cut 4 ⟨483516,394756,0,883212⟩
      (.cut 58 ⟨0,874169,0,901392⟩
        (.tip 1 [])
        (.cut 57 ⟨0,0,309910,977151⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(1,57),(39,58),(28,5)])
          (.tip 1 [(1,35),(39,58),(28,5)]))
        (.tip 1 [])
        (.tip 1 [(1,34),(39,58),(28,47)]))
      (.tip 1 [(1,35),(28,5)])
      (.tip 1 [])
      (.cut 27 ⟨633557,870616,0,0⟩
        (.tip 1 [(1,34),(39,20),(28,47)])
        (.tip 1 [(1,34),(28,41)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.cut 8 ⟨561718,940419,0,0⟩
      (.tip 1 [(68,53)])
      (.tip 1 [(1,34),(40,59),(28,21)])
      (.tip 1 [])
      (.tip 1 [])))

private theorem allACChecked :
    ProductTree.inspect combined ⟨28,68,1,68⟩ 139615246 ⟨676110,999999,704635,999999⟩ allACTree = true := by
  decide +kernel

private theorem allACBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (hk : Quad.LE ⟨388473,763120,271845,672235⟩ x)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 730000 ≤ x.a + x.c := by
  have h := ProductTree.sound hv hm allACChecked
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def allABCTree : ProductTree.Branch :=
  (.cut 3 ⟨490934,391918,0,857519⟩
    (.cut 58 ⟨0,874170,0,901392⟩
      (.tip 1 [])
      (.cut 57 ⟨0,0,309910,977151⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(1,57),(28,5)])
        (.tip 1 [(1,35),(28,5)]))
      (.tip 1 [])
      (.tip 1 [(1,34),(28,53)]))
    (.tip 1 [(1,35),(28,5)])
    (.tip 1 [])
    (.cut 59 ⟨0,922401,0,825567⟩
      (.tip 1 [])
      (.tip 1 [(1,34),(28,21)])
      (.tip 1 [])
      (.tip 1 [(1,34),(28,53)])))

private theorem allABCChecked :
    ProductTree.inspect combined ⟨28,28,1,68⟩ 104815246 ⟨676110,999999,704635,999999⟩ allABCTree = true := by
  decide +kernel

private theorem allABCBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (hk : Quad.LE ⟨388473,763120,271845,672235⟩ x)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 1600000 ≤ x.a + x.b + x.c := by
  have h := ProductTree.sound hv hm allABCChecked
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def leftCDTree : ProductTree.Branch :=
  (.cut 59 ⟨0,924835,0,823135⟩
    (.tip 1 [])
    (.cut 20 ⟨0,890213,0,835254⟩
      (.tip 1 [])
      (.tip 1 [(1,30),(21,5)])
      (.tip 1 [])
      (.tip 1 [(21,59),(1,30)]))
    (.tip 1 [])
    (.cut 60 ⟨0,958554,0,727206⟩
      (.tip 1 [])
      (.tip 1 [(1,30),(21,77)])
      (.tip 1 [])
      (.cut 53 ⟨0,989799,0,694172⟩
        (.tip 1 [])
        (.tip 1 [(21,53),(1,30)])
        (.tip 1 [])
        (.tip 1 [(21,53),(1,30)]))))

private theorem leftCDChecked :
    ProductTree.inspect combined ⟨68,68,1,21⟩ 119488161 ⟨533315,999999,704635,999999⟩ leftCDTree = true := by
  decide +kernel

private theorem leftCDBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨533315,999999,704635,999999⟩)
    (hk : Quad.LE ⟨388473,763120,271845,672235⟩ x)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 1090000 ≤ x.c + x.d := by
  have h := ProductTree.sound hv hm leftCDChecked
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def leftBDTree : ProductTree.Branch :=
  (.cut 32 ⟨0,827437,539416,0⟩
    (.tip 1 [])
    (.cut 15 ⟨0,748768,627337,0⟩
      (.tip 1 [])
      (.tip 1 [(30,15),(1,5)])
      (.tip 1 [(30,30),(1,5)])
      (.tip 1 []))
    (.cut 55 ⟨0,899803,448681,0⟩
      (.tip 1 [])
      (.tip 1 [(30,33),(1,5)])
      (.tip 1 [(30,55),(1,5)])
      (.tip 1 []))
    (.tip 1 []))

private theorem leftBDChecked :
    ProductTree.inspect combined ⟨90,31,39,1⟩ 100239563 ⟨533315,999999,704635,999999⟩ leftBDTree = true := by
  decide +kernel

private theorem leftBDBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨533315,999999,704635,999999⟩)
    (hl : 258999562 ≤ Quad.dot ⟨90,129,39,99⟩ x) : 1620000 ≤ x.b + x.d := by
  have h := ProductTree.sound hv hm leftBDChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def rightABTree : ProductTree.Branch :=
  (.cut 34 ⟨0,0,617177,764490⟩
    (.tip 1 [])
    (.tip 1 [])
    (.tip 1 [(39,34),(1,53)])
    (.tip 1 [(39,34),(1,53)]))

private theorem rightABChecked :
    ProductTree.inspect combined ⟨1,1,39,99⟩ 109613559 ⟨676110,999999,704635,836232⟩ rightABTree = true := by
  decide +kernel

private theorem rightABBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,836232⟩)
    (hk : Quad.LE ⟨533316,763120,271845,672235⟩ x)
    (hl : 258999562 ≤ Quad.dot ⟨90,129,39,99⟩ x) : 1320000 ≤ x.a + x.b := by
  have h := ProductTree.sound hv hm rightABChecked
  simp only [Quad.dot] at h hl
  simp only [Quad.LE] at hk
  clear * - h hl hk
  omega

private def rightACTree : ProductTree.Branch :=
  (.cut 45 ⟨537427,836146,0,754374⟩
    (.cut 60 ⟨0,958118,0,727642⟩
      (.tip 1 [])
      (.cut 59 ⟨0,924835,0,823132⟩
        (.tip 1 [])
        (.tip 2 [(1,34),(135,59),(1,30)])
        (.tip 1 [])
        (.cut 52 ⟨0,924860,398397,0⟩
          (.tip 1 [])
          (.tip 1 [(1,34),(67,59)])
          (.cut 77 ⟨510724,947982,0,812996⟩
            (.tip 1 [(36,60),(1,52),(31,77)])
            (.cut 77 ⟨510724,942914,0,818064⟩
              (.tip 1 [(36,59),(1,52),(31,77)])
              (.cut 77 ⟨510724,940380,0,820598⟩
                (.tip 1 [(36,59),(1,52),(31,77)])
                (.tip 1 [(36,59),(1,52),(31,77)])
                (.tip 1 [])
                (.tip 1 [(1,52),(31,77)]))
              (.tip 1 [])
              (.cut 77 ⟨510724,945448,0,815530⟩
                (.tip 1 [(1,52),(31,77)])
                (.tip 1 [(1,52),(31,77)])
                (.tip 1 [])
                (.tip 1 [(1,52),(31,77)])))
            (.tip 1 [])
            (.cut 77 ⟨510724,953050,0,807928⟩
              (.tip 1 [(36,60),(1,52),(31,77)])
              (.cut 77 ⟨510724,950516,0,810462⟩
                (.tip 1 [(1,52),(31,77)])
                (.tip 1 [(1,52),(31,77)])
                (.tip 1 [])
                (.tip 1 [(1,52),(31,77)]))
              (.tip 1 [])
              (.cut 77 ⟨510724,955584,0,805394⟩
                (.tip 1 [(36,60),(1,52),(31,77)])
                (.tip 1 [(1,52),(31,77)])
                (.tip 1 [])
                (.tip 1 [(36,60),(1,52),(31,77)]))))
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 [(68,53)]))
    (.tip 1 [(1,34),(31,41)])
    (.tip 1 [])
    (.cut 8 ⟨561718,940419,0,0⟩
      (.tip 1 [(68,53)])
      (.tip 1 [(1,30),(31,21)])
      (.tip 1 [])
      (.tip 1 [])))

private theorem rightACChecked :
    ProductTree.inspect combined ⟨31,68,1,68⟩ 136919711 ⟨676110,999999,704635,836232⟩ rightACTree = true := by
  decide +kernel

private theorem rightACBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,836232⟩)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 840000 ≤ x.a + x.c := by
  have h := ProductTree.sound hv hm rightACChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def leftDTree : ProductTree.Branch :=
  (.cut 32 ⟨0,828470,538385,0⟩
    (.tip 1 [])
    (.cut 15 ⟨0,749392,626714,0⟩
      (.tip 1 [])
      (.tip 1 [(38,19)])
      (.tip 1 [(38,30)])
      (.tip 1 []))
    (.cut 52 ⟨0,922869,400361,0⟩
      (.tip 1 [])
      (.cut 55 ⟨0,899802,448681,0⟩
        (.tip 1 [])
        (.cut 33 ⟨0,867327,506282,0⟩
          (.tip 1 [])
          (.tip 1 [(38,33)])
          (.tip 1 [(38,33)])
          (.tip 1 []))
        (.tip 1 [(38,55)])
        (.tip 1 []))
      (.cut 60 ⟨0,958554,0,727205⟩
        (.tip 1 [])
        (.tip 1 [(30,60),(38,52)])
        (.tip 1 [])
        (.tip 1 [(68,53)]))
      (.tip 1 []))
    (.tip 1 []))

private theorem leftDChecked :
    ProductTree.inspect combined ⟨68,68,38,68⟩ 167999710 ⟨533315,999999,704635,749999⟩ leftDTree = true := by
  decide +kernel

private theorem leftDBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨533315,999999,704635,999999⟩)
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) : 750000 ≤ x.d := by
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ leftDChecked)
  exact ⟨hm.1, hm.2.1, hm.2.2.1, Nat.le_of_lt_succ h⟩

private def rightBD0Tree : ProductTree.Branch :=
  (.cut 15 ⟨0,749392,626713,0⟩
    (.tip 1 [])
    (.tip 1 [(39,19),(90,22)])
    (.tip 1 [(39,15),(90,22)])
    (.tip 1 []))

private theorem rightBD0Checked :
    ProductTree.inspect combined ⟨90,129,39,99⟩ 258999562 ⟨676110,777593,704635,746879⟩ rightBD0Tree = true := by
  decide +kernel

private def rightBD1Tree : ProductTree.Branch :=
  (.cut 15 ⟨0,749392,626714,0⟩
    (.tip 1 [])
    (.tip 1 [(39,15),(90,22)])
    (.tip 1 [(39,15),(90,22)])
    (.tip 1 []))

private theorem rightBD1Checked :
    ProductTree.inspect combined ⟨90,129,39,99⟩ 258999562 ⟨676110,788701,704635,732405⟩ rightBD1Tree = true := by
  decide +kernel

private def rightBD2Tree : ProductTree.Branch :=
  (.cut 15 ⟨0,749392,626714,0⟩
    (.tip 1 [])
    (.tip 1 [(39,15),(90,22)])
    (.tip 1 [(39,15),(90,22)])
    (.tip 1 []))

private theorem rightBD2Checked :
    ProductTree.inspect combined ⟨90,129,39,99⟩ 258999562 ⟨676110,797225,704635,721297⟩ rightBD2Tree = true := by
  decide +kernel

private def rightBD3Tree : ProductTree.Branch :=
  (.cut 15 ⟨0,749392,626713,0⟩
    (.tip 1 [])
    (.tip 1 [(39,15),(90,22)])
    (.cut 51 ⟨0,801914,584834,0⟩
      (.tip 1 [])
      (.tip 1 [(39,30),(90,22)])
      (.cut 40 ⟨0,812620,576123,0⟩
        (.tip 1 [])
        (.tip 1 [(39,40),(90,22)])
        (.tip 1 [(39,40),(90,22)])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 []))

private theorem rightBD3Checked :
    ProductTree.inspect combined ⟨90,129,39,99⟩ 258999562 ⟨676110,819062,704635,712773⟩ rightBD3Tree = true := by
  decide +kernel

private def rightBD4Tree : ProductTree.Branch :=
  (.cut 51 ⟨0,801632,585118,0⟩
    (.tip 1 [])
    (.cut 15 ⟨0,749392,626713,0⟩
      (.tip 1 [])
      (.tip 1 [(39,15),(90,22)])
      (.tip 1 [(39,30),(90,22)])
      (.tip 1 []))
    (.cut 32 ⟨0,827435,539416,0⟩
      (.tip 1 [])
      (.tip 1 [(39,40),(90,10)])
      (.tip 1 [(39,32),(90,10)])
      (.tip 1 []))
    (.tip 1 []))

private theorem rightBD4Checked :
    ProductTree.inspect combined ⟨90,129,39,99⟩ 258999562 ⟨676110,837764,704635,690936⟩ rightBD4Tree = true := by
  decide +kernel

private theorem rightBDBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨676110,999999,704635,836232⟩)
    (hl : 258999562 ≤ Quad.dot ⟨90,129,39,99⟩ x)
    (hb : 763120 ≤ x.b) (hd : 672235 ≤ x.d) : 1510000 ≤ x.b + x.d := by
  apply le_of_not_gt
  intro h
  by_cases hb0 : x.b ≤ 777593
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ rightBD0Checked)
    simp only [Quad.LE]
    exact ⟨hm.1, by omega, hm.2.2.1, by omega⟩
  by_cases hb1 : x.b ≤ 788701
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ rightBD1Checked)
    simp only [Quad.LE]
    exact ⟨hm.1, by omega, hm.2.2.1, by omega⟩
  by_cases hb2 : x.b ≤ 797225
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ rightBD2Checked)
    simp only [Quad.LE]
    exact ⟨hm.1, by omega, hm.2.2.1, by omega⟩
  by_cases hb3 : x.b ≤ 819062
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ rightBD3Checked)
    simp only [Quad.LE]
    exact ⟨hm.1, by omega, hm.2.2.1, by omega⟩
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ rightBD4Checked)
    simp only [Quad.LE]
    exact ⟨hm.1, by omega, hm.2.2.1, by omega⟩

def shared (x : Quad) : Prop :=
  Quad.LE ⟨388473,763120,271845,672235⟩ x ∧
  x.LE ⟨676110,999999,704635,999999⟩ ∧
  167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x ∧
  1586880 ≤ x.a + x.c + x.d ∧
  2078155 ≤ x.a + x.b + x.d ∧
  1223000 ≤ x.a + x.d ∧
  1127000 ≤ x.b + x.c ∧
  1260000 ≤ x.a + x.b ∧
  1030000 ≤ x.c + x.d ∧
  730000 ≤ x.a + x.c ∧
  1600000 ≤ x.a + x.b + x.c

def left (x : Quad) : Prop :=
  shared x ∧ x.a < 533316 ∧ 750000 ≤ x.d ∧
  1090000 ≤ x.c + x.d ∧
  1620000 ≤ x.b + x.d

def right (x : Quad) : Prop :=
  shared x ∧ 533316 ≤ x.a ∧ x.d ≤ 836232 ∧
  1510000 ≤ x.b + x.d ∧
  1320000 ≤ x.a + x.b ∧
  840000 ≤ x.a + x.c

private theorem split_bounds {x : Quad} (hv : ProductTree.Valid combined x)
    (hk : Quad.LE ⟨388473,763120,271845,672235⟩ x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (h80 : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x)
    (h102 : 258999562 ≤ Quad.dot ⟨90,129,39,99⟩ x)
    (hs : x.a < 533316 ∨ x.b < 429196 ∨ x.d < 836233) :
    (x.a < 533316 → left x) ∧ (533316 ≤ x.a → right x) := by
  have hbase : shared x := ⟨hk, hm, h80,
    allACDBound hv hm hk h80,
    allABDBound hv hm hk h102,
    allADBound hv hm h80,
    allBCBound hv hm hk h80,
    allABBound hv hm h80,
    allCDBound hv hm hk h80,
    allACBound hv hm hk h80,
    allABCBound hv hm hk h80⟩
  constructor
  · intro ha
    have hm : x.LE ⟨533315,999999,704635,999999⟩ := ⟨Nat.le_of_lt_succ ha, hm.2⟩
    exact ⟨hbase, ha, leftDBound hv hm h80,
    leftCDBound hv hm hk h80,
    leftBDBound hv hm h102⟩
  · intro ha
    have hd : x.d ≤ 836232 := by
      simp only [Quad.LE] at hk
      omega
    have hm : x.LE ⟨676110,999999,704635,836232⟩ := ⟨hm.1, hm.2.1, hm.2.2.1, hd⟩
    have hk : Quad.LE ⟨533316,763120,271845,672235⟩ x := ⟨ha, hk.2⟩
    exact ⟨hbase, ha, hd, rightBDBound hv hm h102 hk.2.1 hk.2.2.2,
    rightABBound hv hm hk h102,
    rightACBound hv hm h80⟩

theorem profile_of_order {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) :
    ((levels n).a < 533316 → left (levels n)) ∧
      (533316 ≤ (levels n).a → right (levels n)) := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hl := Residual.residual2061 hij hj hbad ht hd hw
  have hle := Residual.vector_le n j pos
  have hh : Quad.LE ⟨388473,763120,271845,672235⟩ (levels n) :=
    ⟨hl.1.trans hle.1, hl.2.1.trans hle.2.1, hl.2.2.1.trans hle.2.2.1, hl.2.2.2.trans hle.2.2.2⟩
  obtain ⟨hn,h102⟩ := (lower_cases hij hj hbad).1 hr
  have h80 : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ (levels n) := by
    obtain ⟨F,hF,hb,hv⟩ := P80.witness hij hj
    have h := numerical (M:=444) (E:=168) (C:=4800) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 168000000 ≤ Quad.dot ⟨68,68,38,68⟩ (levels n) + 242 + 48 at h
    clear * - h
    omega
  have hm : (levels n).LE ⟨676110,999999,704635,999999⟩ := by
    have ha : (levels n).a ≤ 676110 ∨ (levels n).b ≤ 747321 :=
      Grid.edge (p:=2) (q:=3) (large hij hj hbad) (by omega)
        (by decide) (by decide) (by decide +kernel)
    have hc : (levels n).b ≤ 758110 ∨ (levels n).c ≤ 704635 :=
      Grid.edge (p:=3) (q:=5) (large hij hj hbad) (by omega)
        (by decide) (by decide) (by decide +kernel)
    have hmax := levels_max (show 9 ≤ n by omega)
    simp only [Quad.LE] at hh hmax ⊢
    omega
  exact split_bounds (combined_valid hn) hh hm h80 h102 (ReverseSeven.midpoint_split hn)

theorem overlap_left {x y : Quad} (hx : left x) (hy : left y) :
    2350000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d := by
  simp only [left, shared, Quad.LE, Quad.dot] at hx hy
  omega

theorem overlap_right {x y : Quad} (hx : right x) (hy : right y) :
    2350000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d := by
  simp only [right, shared, Quad.LE, Quad.dot] at hx hy
  omega

end SixOverlap

theorem overlap2061 {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩)
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr' : residues m 3 = ⟨2,0,6,1⟩)
    (hside : (levels n).a < 533316 ↔ (levels m).a < 533316) :
    2350000 ≤ min (levels n).a (levels m).a + min (levels n).b (levels m).b +
      min (levels n).c (levels m).c + min (levels n).d (levels m).d := by
  obtain ⟨hn₁,hn₂⟩ := SixOverlap.profile_of_order hij hj hbad hr
  obtain ⟨hm₁,hm₂⟩ := SixOverlap.profile_of_order hik hk hbad' hr'
  rcases lt_or_ge (levels n).a 533316 with hl|hl
  · exact SixOverlap.overlap_left (hn₁ hl) (hm₁ (hside.mp hl))
  · exact SixOverlap.overlap_right (hn₂ hl) (hm₂ (by omega))

end Erdos699.Peaks.Eight.CommonPeaks
