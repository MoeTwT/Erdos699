module

public import Erdos699.EightCommonWeights
public import Erdos699.EightResidualBounds
import all Erdos699.EightResidualBounds

/-!
# Common prime powers of two rows of order 2071

For each complementary pair of subsets of the four prime powers we
bound the sum on each subset separately. The only split needed after
the weighted estimates is at the level of the power of three.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.CommonPeaks
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

namespace SevenOverlap

private def bcdTree : ProductTree.Branch :=
  (.cut 7 ⟨673417,710849,0,0⟩
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.cut 20 ⟨0,890214,0,835254⟩
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.tip 1 [(1,39),(135,5)])
          (.tip 1 [])
          (.tip 1 [(1,39),(135,47)]))
        (.tip 1 [])
        (.cut 60 ⟨0,958117,0,727642⟩
          (.tip 1 [])
          (.tip 1 [(1,39),(135,77)])
          (.tip 1 [])
          (.tip 1 [(135,53),(1,39)])))
      (.cut 2 ⟨534362,429196,0,835194⟩
        (.tip 1 [(1,39),(135,5)])
        (.tip 1 [(135,5)])
        (.tip 1 [])
        (.cut 10 ⟨669713,826406,0,0⟩
          (.tip 1 [(1,39),(17,10),(135,41)])
          (.tip 1 [(1,39),(17,10),(135,41)])
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 8 ⟨569605,932531,0,0⟩
        (.tip 1 [(135,53),(1,39),(17,8)])
        (.cut 54 ⟨630164,887299,0,0⟩
          (.tip 1 [(1,39),(17,54),(135,71)])
          (.tip 1 [(1,65),(153,21)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 29 ⟨738117,0,0,689621⟩
      (.cut 46 ⟨586576,469553,0,804865⟩
        (.tip 1 [(1,39),(135,5)])
        (.tip 1 [(1,37),(135,5)])
        (.tip 1 [])
        (.tip 1 [(1,39),(17,22),(135,41)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 24 ⟨886643,592306,0,0⟩
        (.tip 1 [(1,39),(17,23),(135,50)])
        (.tip 1 [(1,39),(17,25),(135,43)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem bcdChecked :
    ProductTree.inspect combined ⟨160,153,1,135⟩ 347045007 ⟨999999,999999,999999,999999⟩ bcdTree = true := by
  decide +kernel

private theorem bcdBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ x) : 1940280 ≤ x.b + x.c + x.d := by
  have h := ProductTree.sound hv hm bcdChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def acdTree : ProductTree.Branch :=
  (.cut 7 ⟨672712,711560,0,0⟩
    (.cut 20 ⟨0,890731,0,834737⟩
      (.tip 1 [])
      (.cut 27 ⟨633557,870616,0,0⟩
        (.tip 1 [(1,39),(69,5)])
        (.tip 1 [(1,39),(69,5)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 8 ⟨561718,940419,0,0⟩
        (.tip 1 [(69,53),(1,39),(66,8)])
        (.tip 1 [(1,65),(67,59),(69,21)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [(1,39),(69,5)])
    (.tip 1 [])
    (.tip 1 []))

private theorem acdChecked :
    ProductTree.inspect combined ⟨69,136,1,69⟩ 232759464 ⟨999999,999999,999999,999999⟩ acdTree = true := by
  decide +kernel

private theorem acdBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 167999714 ≤ Quad.dot ⟨68,68,34,68⟩ x) : 1540895 ≤ x.a + x.c + x.d := by
  have h := ProductTree.sound hv hm acdChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def abTree : ProductTree.Branch :=
  (.cut 34 ⟨0,0,617179,764490⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 61 ⟨0,0,462991,890067⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 57 ⟨0,0,312255,974789⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(68,57),(1,5)])
        (.cut 56 ⟨0,0,423498,924815⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 35 ⟨0,0,392581,959331⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(68,35),(1,53),(1,29)])
            (.cut 47 ⟨478655,398495,0,891578⟩
              (.cut 35 ⟨0,0,394807,957105⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(68,35),(1,53)])
                (.tip 1 [(68,56),(1,53)]))
              (.tip 1 [(68,35),(1,43)])
              (.tip 1 [])
              (.tip 1 [(1,53),(1,29)])))
          (.tip 1 [(68,56),(1,53),(1,29)])))
      (.cut 63 ⟨0,0,563874,849580⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 62 ⟨0,0,529792,883951⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(68,62),(1,53),(1,29)])
          (.cut 22 ⟨707326,710181,0,0⟩
            (.tip 1 [(68,62),(1,22)])
            (.tip 1 [(68,62),(1,50)])
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [(68,63),(1,53),(1,29)])))
    (.cut 65 ⟨0,0,827536,645734⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 67 ⟨0,0,735031,704804⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(68,34),(1,53),(1,29)])
        (.tip 1 [(68,64),(1,53),(1,29)]))
      (.tip 1 [(68,65),(1,22)])))

private theorem abChecked :
    ProductTree.inspect combined ⟨1,1,68,136⟩ 160499429 ⟨999999,999999,999999,999999⟩ abTree = true := by
  decide +kernel

private theorem abBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 167999714 ≤ Quad.dot ⟨68,68,34,68⟩ x) : 1300000 ≤ x.a + x.b := by
  have h := ProductTree.sound hv hm abChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def cdTree : ProductTree.Branch :=
  (.cut 7 ⟨673417,710849,0,0⟩
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.cut 59 ⟨0,915170,0,832798⟩
        (.tip 1 [])
        (.tip 1 [(1,39),(69,5)])
        (.tip 1 [])
        (.tip 1 [(69,53),(1,39)]))
      (.cut 2 ⟨541586,429196,0,827968⟩
        (.tip 1 [(1,39),(69,5)])
        (.tip 1 [(69,5)])
        (.tip 1 [])
        (.tip 1 [(1,39),(66,10),(69,41)]))
      (.tip 1 [])
      (.cut 8 ⟨569605,932531,0,0⟩
        (.tip 1 [(69,53),(1,39),(66,8)])
        (.cut 54 ⟨629174,888288,0,0⟩
          (.tip 1 [(1,39),(66,54),(69,71)])
          (.tip 1 [(1,65),(136,21)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 29 ⟨750184,0,0,677552⟩
      (.tip 1 [(1,39),(66,22),(69,5)])
      (.tip 1 [])
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.tip 1 [(1,39),(66,23),(69,50)])
        (.tip 1 [(1,39),(66,25),(69,43)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem cdChecked :
    ProductTree.inspect combined ⟨136,136,1,69⟩ 265649429 ⟨999999,999999,999999,999999⟩ cdTree = true := by
  decide +kernel

private theorem cdBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 167999714 ≤ Quad.dot ⟨68,68,34,68⟩ x) : 1050000 ≤ x.c + x.d := by
  have h := ProductTree.sound hv hm cdChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def abdTree : ProductTree.Branch :=
  (.cut 14 ⟨0,701052,722469,0⟩
    (.tip 1 [])
    (.tip 1 [(8,35),(44,39),(1,5)])
    (.tip 1 [(17,35),(9,53),(35,30),(1,5)])
    (.tip 1 []))

private theorem abdChecked :
    ProductTree.inspect combined ⟨1,45,52,27⟩ 120657780 ⟨999999,999999,999999,999999⟩ abdTree = true := by
  decide +kernel

private theorem abdBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ x) : 2046173 ≤ x.a + x.b + x.d := by
  have h := ProductTree.sound hv hm abdChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def acTree : ProductTree.Branch :=
  (.cut 7 ⟨672708,711560,0,0⟩
    (.cut 20 ⟨0,890214,0,835254⟩
      (.tip 1 [])
      (.cut 3 ⟨490929,391918,0,857519⟩
        (.cut 61 ⟨0,0,462996,890067⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 58 ⟨0,874169,0,901392⟩
            (.tip 1 [])
            (.cut 57 ⟨0,0,309894,977151⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 5 ⟨447476,385813,0,972522⟩
                (.tip 1 [(9,57),(16,58),(43,5)])
                (.tip 1 [(9,57),(43,5)])
                (.tip 1 [])
                (.tip 1 [(25,58),(43,5)]))
              (.cut 56 ⟨0,0,423497,924815⟩
                (.tip 1 [])
                (.tip 1 [])
                (.cut 5 ⟨461473,385813,0,958525⟩
                  (.cut 35 ⟨0,0,380459,971455⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(9,35),(16,58),(43,5)])
                    (.cut 35 ⟨0,0,385489,966425⟩
                      (.tip 1 [])
                      (.tip 1 [])
                      (.tip 1 [(9,35),(16,58),(43,5)])
                      (.tip 1 [(9,35),(16,58),(43,5)])))
                  (.tip 1 [(9,35),(43,5)])
                  (.tip 1 [])
                  (.cut 35 ⟨0,0,394807,957105⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(9,35),(16,58),(43,5)])
                    (.tip 1 [(25,58),(43,5)])))
                (.tip 1 [(9,56),(16,58),(43,47)])))
            (.tip 1 [])
            (.tip 1 [(25,58),(43,47)]))
          (.cut 32 ⟨0,828470,538387,0⟩
            (.tip 1 [])
            (.tip 1 [(9,39),(43,47)])
            (.tip 1 [(9,62),(16,20),(43,47)])
            (.tip 1 [])))
        (.tip 1 [(9,35),(43,5)])
        (.tip 1 [])
        (.cut 51 ⟨0,801914,584841,0⟩
          (.tip 1 [])
          (.cut 34 ⟨0,0,617180,764490⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(9,63),(43,41)])
            (.tip 1 [(9,39),(43,22)]))
          (.cut 45 ⟨537427,836146,0,754374⟩
            (.tip 1 [(9,63),(16,20),(43,2)])
            (.cut 32 ⟨0,828470,538381,0⟩
              (.tip 1 [])
              (.tip 1 [(9,63),(43,41)])
              (.tip 1 [(9,32),(43,41)])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [(9,33),(43,21)]))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 32 ⟨0,828470,538399,0⟩
        (.tip 1 [])
        (.cut 34 ⟨0,0,617178,764490⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(9,30),(43,41)])
          (.tip 1 [(9,39),(43,10)]))
        (.cut 45 ⟨537427,836146,0,754374⟩
          (.cut 60 ⟨0,958117,0,727642⟩
            (.tip 1 [])
            (.cut 52 ⟨0,924860,398368,0⟩
              (.tip 1 [])
              (.tip 1 [(68,59)])
              (.tip 1 [(25,59),(43,77)])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [(68,53)]))
          (.tip 1 [(9,32),(43,41)])
          (.tip 1 [])
          (.cut 8 ⟨568214,933923,0,0⟩
            (.tip 1 [(68,53)])
            (.tip 1 [(9,55),(43,21)])
            (.tip 1 [])
            (.tip 1 [])))
        (.tip 1 [])))
    (.cut 42 ⟨635795,264191,0,786003⟩
      (.cut 56 ⟨0,0,424489,923830⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(9,35),(43,5)])
        (.tip 1 [(9,39),(43,47)]))
      (.tip 1 [(9,35),(43,29)])
      (.tip 1 [])
      (.cut 29 ⟨750184,0,0,677548⟩
        (.tip 1 [(9,39),(43,29)])
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(9,39),(43,50)])))
    (.tip 1 [])
    (.tip 1 []))

private theorem acChecked :
    ProductTree.inspect combined ⟨43,68,9,68⟩ 148424715 ⟨999999,999999,999999,999999⟩ acTree = true := by
  decide +kernel

private theorem acBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 167999714 ≤ Quad.dot ⟨68,68,34,68⟩ x) : 783000 ≤ x.a + x.c := by
  have h := ProductTree.sound hv hm acChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def bcTree : ProductTree.Branch :=
  (.cut 29 ⟨725721,0,0,702011⟩
    (.cut 2 ⟨541586,429196,0,827968⟩
      (.cut 20 ⟨0,890214,0,835254⟩
        (.tip 1 [])
        (.cut 47 ⟨478609,398495,0,891578⟩
          (.tip 1 [(1,35),(69,5)])
          (.tip 1 [(1,35),(69,5)])
          (.tip 1 [])
          (.tip 1 [(1,65),(69,47)]))
        (.tip 1 [])
        (.tip 1 [(1,65),(69,53)]))
      (.cut 6 ⟨582682,246733,0,842835⟩
        (.tip 1 [(1,35),(69,5)])
        (.tip 1 [(1,35),(135,29)])
        (.tip 1 [])
        (.tip 1 [(1,65),(66,29),(69,41)]))
      (.tip 1 [])
      (.cut 45 ⟨537427,836146,0,754374⟩
        (.tip 1 [(1,65),(69,53)])
        (.cut 41 ⟨666744,264191,0,770531⟩
          (.cut 42 ⟨634799,264191,0,787001⟩
            (.tip 1 [(1,65),(69,1)])
            (.tip 1 [(1,65),(69,41)])
            (.tip 1 [])
            (.tip 1 [(1,65),(69,41)]))
          (.tip 1 [(1,65),(66,29),(69,41)])
          (.tip 1 [])
          (.tip 1 [(1,65),(67,29),(69,22)]))
        (.tip 1 [])
        (.cut 27 ⟨633805,870368,0,0⟩
          (.tip 1 [(1,65),(69,53)])
          (.cut 22 ⟨670083,747391,0,0⟩
            (.tip 1 [(1,65),(69,21)])
            (.tip 1 [(1,65),(67,29),(69,22)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 22 ⟨707326,710148,0,0⟩
      (.tip 1 [(1,65),(69,22)])
      (.cut 44 ⟨909023,371232,0,612448⟩
        (.cut 48 ⟨792456,620448,0,629633⟩
          (.tip 1 [(1,39),(68,29),(68,50)])
          (.tip 1 [(1,39),(68,29),(68,43)])
          (.tip 1 [])
          (.tip 1 [(1,11),(69,49)]))
        (.tip 2 [(1,65),(133,29),(1,11),(138,43)])
        (.tip 1 [])
        (.cut 25 ⟨939027,547309,0,0⟩
          (.tip 1 [(1,11),(69,49)])
          (.tip 1 [(1,11),(69,25)])
          (.tip 1 [])
          (.tip 1 [])))
      (.tip 1 [])
      (.tip 1 [])))

private theorem bcChecked :
    ProductTree.inspect combined ⟨136,69,1,136⟩ 259753429 ⟨999999,999999,999999,999999⟩ bcTree = true := by
  decide +kernel

private theorem bcBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 167999714 ≤ Quad.dot ⟨68,68,34,68⟩ x) : 1138000 ≤ x.b + x.c := by
  have h := ProductTree.sound hv hm bcChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def adTree : ProductTree.Branch :=
  (.cut 33 ⟨0,867327,506284,0⟩
    (.tip 1 [])
    (.cut 15 ⟨0,749392,626718,0⟩
      (.tip 1 [])
      (.tip 1 [(52,39),(1,5)])
      (.tip 1 [(26,35),(26,30),(1,5)])
      (.tip 1 []))
    (.cut 60 ⟨0,958554,0,727205⟩
      (.tip 1 [])
      (.tip 1 [(26,35),(26,55),(1,5)])
      (.tip 1 [])
      (.tip 1 [(27,53),(52,55),(1,22)]))
    (.tip 1 []))

private theorem adChecked :
    ProductTree.inspect combined ⟨1,204,52,27⟩ 253291287 ⟨999999,999999,999999,999999⟩ adTree = true := by
  decide +kernel

private theorem adBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ x) : 1212000 ≤ x.a + x.d := by
  have h := ProductTree.sound hv hm adChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def abcTree : ProductTree.Branch :=
  (.cut 42 ⟨634803,264191,0,787001⟩
    (.cut 3 ⟨490931,391918,0,857519⟩
      (.cut 58 ⟨0,874169,0,901392⟩
        (.tip 1 [])
        (.tip 1 [(1,35),(69,5)])
        (.tip 1 [])
        (.tip 1 [(1,65),(69,53)]))
      (.tip 1 [(1,35),(69,5)])
      (.tip 1 [])
      (.cut 59 ⟨0,924835,0,823132⟩
        (.tip 1 [])
        (.tip 1 [(1,65),(69,59)])
        (.tip 1 [])
        (.tip 1 [(1,65),(69,53)])))
    (.tip 1 [(1,35),(69,29)])
    (.tip 1 [])
    (.cut 22 ⟨707326,710150,0,0⟩
      (.tip 1 [(1,65),(69,22)])
      (.tip 1 [(1,65),(69,50)])
      (.tip 1 [])
      (.tip 1 [])))

private theorem abcChecked :
    ProductTree.inspect combined ⟨69,69,1,136⟩ 226965036 ⟨999999,999999,999999,999999⟩ abcTree = true := by
  decide +kernel

private theorem abcBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 167999714 ≤ Quad.dot ⟨68,68,34,68⟩ x) : 1627379 ≤ x.a + x.b + x.c := by
  have h := ProductTree.sound hv hm abcChecked
  simp only [Quad.dot] at h hl
  clear * - h hl
  omega

private def bdTree0 : ProductTree.Branch :=
  (.cut 7 ⟨673417,710847,0,0⟩
    (.cut 15 ⟨0,748768,627337,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,678375,752804,0⟩
        (.tip 1 [])
        (.tip 1 [(26,39),(76,0)])
        (.tip 1 [(26,34),(80,22)])
        (.tip 1 []))
      (.cut 40 ⟨0,812620,576123,0⟩
        (.tip 1 [])
        (.tip 1 [(26,30),(76,22)])
        (.cut 31 ⟨0,820744,560246,0⟩
          (.tip 1 [])
          (.tip 1 [(22,31),(80,22)])
          (.tip 1 [(22,31),(80,10)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 29 ⟨750184,0,0,677549⟩
      (.cut 69 ⟨0,654567,779208,0⟩
        (.tip 1 [])
        (.tip 1 [(26,39),(80,29)])
        (.tip 1 [(13,34),(13,69),(80,29)])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 24 ⟨885457,593491,0,0⟩
        (.cut 36 ⟨792612,0,716122,0⟩
          (.tip 1 [(4,65),(22,39),(80,50)])
          (.tip 1 [])
          (.tip 1 [(80,50)])
          (.tip 1 []))
        (.cut 28 ⟨883972,0,642642,0⟩
          (.tip 1 [(4,65),(22,39),(80,43)])
          (.tip 1 [])
          (.tip 1 [(80,43)])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem bdChecked0 :
    ProductTree.inspect combined ⟨80,102,26,93⟩ 222999643 ⟨999999,827179,999999,757894⟩ bdTree0 = true := by
  decide +kernel

private def bdTree1 : ProductTree.Branch :=
  (.cut 7 ⟨673417,710848,0,0⟩
    (.cut 15 ⟨0,749262,626849,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,678375,752806,0⟩
        (.tip 1 [])
        (.tip 1 [(26,39)])
        (.tip 1 [(4,67),(22,14),(80,22)])
        (.tip 1 []))
      (.cut 32 ⟨0,827435,539416,0⟩
        (.tip 1 [])
        (.tip 1 [(26,30),(76,10)])
        (.tip 1 [(22,32),(80,10)])
        (.tip 1 []))
      (.tip 1 []))
    (.cut 24 ⟨885456,593491,0,0⟩
      (.cut 29 ⟨750184,0,0,677548⟩
        (.cut 69 ⟨0,654567,779204,0⟩
          (.tip 1 [])
          (.tip 1 [(26,39),(80,29)])
          (.tip 1 [(26,69),(80,29)])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])
        (.cut 36 ⟨792612,0,716119,0⟩
          (.tip 1 [(4,65),(22,39),(80,50)])
          (.tip 1 [])
          (.tip 1 [(80,50)])
          (.tip 1 [])))
      (.cut 28 ⟨883972,0,642642,0⟩
        (.cut 36 ⟨791934,0,716804,0⟩
          (.tip 1 [(26,39),(80,29)])
          (.tip 1 [])
          (.tip 1 [(13,19),(80,43)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 9 ⟨857456,0,0,671357⟩
          (.tip 1 [(80,29)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(80,43)]))
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem bdChecked1 :
    ProductTree.inspect combined ⟨80,102,26,93⟩ 222999643 ⟨999999,844378,999999,739819⟩ bdTree1 = true := by
  decide +kernel

private theorem bdBound {x : Quad} (hv : ProductTree.Valid combined x)
    (hm : x.LE ⟨999999,999999,999999,999999⟩)
    (hl : 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ x)
    (hb : 809105 ≤ x.b) (hd : 722621 ≤ x.d) : 1567000 ≤ x.b + x.d := by
  apply le_of_not_gt
  intro h
  rcases lt_or_ge x.b 827180 with h₀|h₀
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ bdChecked0)
    simp only [Quad.LE]
    exact ⟨hm.1, by omega, hm.2.2.1, by omega⟩
  · refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ bdChecked1)
    simp only [Quad.LE]
    exact ⟨hm.1, by omega, hm.2.2.1, by omega⟩

def profile (x : Quad) : Prop :=
  Quad.LE ⟨409720,809105,303827,722621⟩ x ∧
  2350000 ≤ x.a + x.b + x.c + x.d ∧
  1940280 ≤ x.b + x.c + x.d ∧
  1540895 ≤ x.a + x.c + x.d ∧
  1300000 ≤ x.a + x.b ∧
  1050000 ≤ x.c + x.d ∧
  2046173 ≤ x.a + x.b + x.d ∧
  783000 ≤ x.a + x.c ∧
  1138000 ≤ x.b + x.c ∧
  1212000 ≤ x.a + x.d ∧
  1627379 ≤ x.a + x.b + x.c ∧
  1567000 ≤ x.b + x.d

theorem profile_of_order {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,7,1⟩) : profile (levels n) := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hl := Residual.residual2071 hij hj hbad ht hd hw
  have hle := Residual.vector_le n j pos
  have hh : Quad.LE ⟨409720,809105,303827,722621⟩ (levels n) :=
    ⟨hl.1.trans hle.1, hl.2.1.trans hle.2.1, hl.2.2.1.trans hle.2.2.1, hl.2.2.2.trans hle.2.2.2⟩
  obtain ⟨hn,h75⟩ := (lower_cases hij hj hbad).2 hr
  have h80 : 167999714 ≤ Quad.dot ⟨68,68,34,68⟩ (levels n) := by
    obtain ⟨F,hF,hb,hv⟩ := P80.witness hij hj
    have h := numerical (M:=444) (E:=168) (C:=4800) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 168000000 ≤ Quad.dot ⟨68,68,34,68⟩ (levels n) + 238 + 48 at h
    clear * - h
    omega
  have hm := levels_max (show 9 ≤ n by omega)
  have hv := combined_valid hn
  refine ⟨hh, ?_,
    bcdBound hv hm h75,
    acdBound hv hm h80,
    abBound hv hm h80,
    cdBound hv hm h80,
    abdBound hv hm h75,
    acBound hv hm h80,
    bcBound hv hm h80,
    adBound hv hm h75,
    abcBound hv hm h80,
    bdBound hv hm h75 hh.2.1 hh.2.2.2⟩
  simp only [Quad.dot] at h80
  clear * - h80
  omega

theorem overlap {x y : Quad} (hx : profile x) (hy : profile y) :
    2350000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d := by
  simp only [profile, Quad.LE] at hx hy
  omega

end SevenOverlap

theorem overlap2071 {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,7,1⟩)
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr' : residues m 3 = ⟨2,0,7,1⟩) :
    2350000 ≤ min (levels n).a (levels m).a + min (levels n).b (levels m).b +
      min (levels n).c (levels m).c + min (levels n).d (levels m).d :=
  SevenOverlap.overlap (SevenOverlap.profile_of_order hij hj hbad hr)
    (SevenOverlap.profile_of_order hik hk hbad' hr')

end Erdos699.Peaks.Eight.CommonPeaks
