module

public import Erdos699.EightReverseSevenFamily
public import Erdos699.EightEarlySevenPoly75
public import Erdos699.EightFirst

/-!
# Four necessary lower bounds for the position vector 2071

A failed bound places the levels in a smaller box. The tree for that box
makes the degree-75 interpolation inequality impossible.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ReverseSeven
open Slots Nine Nine.Combine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,7,1⟩) :
    222999643 ≤ Quad.dot ⟨80,102,26,93⟩ (levels n) := by
  obtain ⟨F,hF,hb,hv⟩ := LastSeven.P75.witness hij hj
  have h := numerical (M:=542) (E:=223) (C:=5669) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 223000000 ≤ Quad.dot ⟨80,102,26,93⟩ (levels n) + 301 + 56 at h
  clear * - h
  omega

private def treeA : ProductTree.Branch :=
  (.cut 15 ⟨0,749392,626714,0⟩
    (.tip 1 [])
    (.cut 34 ⟨0,0,617186,764490⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(26,35)])
      (.tip 1 [(26,39)]))
    (.cut 20 ⟨0,890213,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,423499,924815⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 57 ⟨0,0,312255,974789⟩
          (.tip 1 [])
          (.tip 1 [])
          (.cut 58 ⟨0,874169,0,901392⟩
            (.tip 1 [])
            (.cut 58 ⟨0,874168,0,901392⟩
              (.tip 1 [])
              (.tip 1 [(26,57)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [(93,58)]))
          (.cut 58 ⟨0,874169,0,901392⟩
            (.tip 1 [])
            (.cut 35 ⟨0,0,387255,964657⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(26,35),(67,58)])
              (.tip 1 [(26,35),(67,58)]))
            (.tip 1 [])
            (.tip 1 [(93,58)])))
        (.cut 33 ⟨0,863820,509789,0⟩
          (.tip 1 [])
          (.tip 1 [(26,30)])
          (.tip 1 [(76,58),(26,33)])
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 52 ⟨0,924860,398372,0⟩
        (.tip 1 [])
        (.tip 2 [(17,34),(169,59),(35,30)])
        (.tip 1 [(93,53),(9,52)])
        (.tip 1 [])))
    (.tip 1 []))

private theorem checkedA :
    ProductTree.inspect family ⟨80,102,26,93⟩ 222999643 ⟨409719,999999,999999,999999⟩ treeA = true := by
  decide +kernel

private def treeB : ProductTree.Branch :=
  (.cut 29 ⟨725722,0,0,702011⟩
    (.cut 3 ⟨494545,391918,0,853899⟩
      (.cut 34 ⟨0,0,617186,764490⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 56 ⟨0,0,423500,924815⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(13,35),(80,5)])
          (.tip 1 [(4,56),(22,30),(80,47)]))
        (.tip 1 [(26,39)]))
      (.tip 1 [(13,35),(80,5)])
      (.tip 1 [])
      (.cut 34 ⟨0,0,630944,750722⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 46 ⟨592511,469553,0,798931⟩
          (.cut 2 ⟨541586,429196,0,827966⟩
            (.tip 1 [(13,34),(13,30),(80,2)])
            (.tip 1 [(26,34),(67,2)])
            (.tip 1 [])
            (.tip 1 [(13,34),(13,30),(80,46)]))
          (.tip 1 [(13,34),(80,41)])
          (.tip 1 [])
          (.cut 22 ⟨670084,747391,0,0⟩
            (.cut 42 ⟨635795,264191,0,786004⟩
              (.cut 51 ⟨0,801142,585606,0⟩
                (.tip 1 [])
                (.tip 1 [(26,34),(67,42)])
                (.tip 1 [(22,51),(80,42)])
                (.tip 1 []))
              (.tip 1 [(13,34),(80,41)])
              (.tip 1 [])
              (.cut 51 ⟨0,801142,585606,0⟩
                (.tip 1 [])
                (.cut 34 ⟨0,0,617176,764490⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.cut 30 ⟨0,799727,609433,0⟩
                    (.tip 1 [])
                    (.cut 41 ⟨659976,264191,0,777309⟩
                      (.tip 1 [(4,34),(22,30),(80,41)])
                      (.tip 1 [(13,34),(80,41)])
                      (.tip 1 [])
                      (.tip 1 [(4,34),(22,30),(80,41)]))
                    (.tip 1 [(22,30),(80,41)])
                    (.tip 1 []))
                  (.tip 1 [(26,34),(80,22)]))
                (.cut 41 ⟨659978,264191,0,777311⟩
                  (.tip 1 [(22,51),(80,41)])
                  (.tip 1 [(80,41)])
                  (.tip 1 [])
                  (.cut 41 ⟨664643,264191,0,772630⟩
                    (.tip 1 [(22,51),(80,41)])
                    (.tip 1 [(80,41)])
                    (.tip 1 [])
                    (.cut 41 ⟨666744,264191,0,770534⟩
                      (.tip 1 [(22,51),(80,41)])
                      (.tip 1 [(80,41)])
                      (.tip 1 [])
                      (.cut 22 ⟨670083,747391,0,0⟩
                        (.cut 22 ⟨670082,747391,0,0⟩
                          (.cut 51 ⟨0,801914,584834,0⟩
                            (.tip 1 [])
                            (.tip 1 [(26,51),(76,41)])
                            (.cut 41 ⟨666744,264191,0,770533⟩
                              (.tip 1 [(22,51),(80,41)])
                              (.tip 1 [(80,41)])
                              (.tip 1 [])
                              (.cut 41 ⟨666744,264191,0,770532⟩
                                (.tip 1 [(22,51),(80,41)])
                                (.tip 1 [(80,41)])
                                (.tip 1 [])
                                (.cut 41 ⟨666744,264191,0,770531⟩
                                  (.tip 1 [(22,51),(80,41)])
                                  (.tip 1 [(80,41)])
                                  (.tip 1 [])
                                  (.cut 41 ⟨666744,264191,0,770530⟩
                                    (.tip 1 [(22,51),(80,41)])
                                    (.tip 1 [(80,41)])
                                    (.tip 1 [])
                                    (.cut 41 ⟨666744,264191,0,770529⟩
                                      (.tip 1 [(22,51),(80,41)])
                                      (.tip 1 [(80,41)])
                                      (.tip 1 [])
                                      (.cut 41 ⟨666744,264191,0,770528⟩
                                        (.tip 1 [(22,51),(80,41)])
                                        (.tip 1 [(80,41)])
                                        (.tip 1 [])
                                        (.cut 41 ⟨666744,264191,0,770527⟩
                                          (.tip 1 [(26,51)])
                                          (.tip 1 [])
                                          (.tip 1 [])
                                          (.tip 1 [(26,51)]))))))))
                            (.tip 1 []))
                          (.tip 1 [(80,41)])
                          (.tip 1 [])
                          (.tip 1 []))
                        (.tip 1 [(80,41)])
                        (.tip 1 [])
                        (.tip 1 [])))))
                (.tip 1 [])))
            (.tip 1 [(26,34),(80,22)])
            (.tip 1 [])
            (.tip 1 [])))
        (.cut 14 ⟨0,703212,720308,0⟩
          (.tip 1 [])
          (.cut 16 ⟨0,673996,757182,0⟩
            (.tip 1 [])
            (.tip 1 [(26,39),(4,29),(76,0)])
            (.tip 1 [(26,16),(4,29),(76,0)])
            (.tip 1 []))
          (.cut 15 ⟨0,749392,626713,0⟩
            (.tip 1 [])
            (.tip 1 [(26,34),(80,22)])
            (.cut 22 ⟨670084,747391,0,0⟩
              (.tip 1 [(26,30),(76,22)])
              (.tip 1 [(80,22)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 []))))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 22 ⟨707326,710149,0,0⟩
      (.cut 14 ⟨0,703212,720308,0⟩
        (.tip 1 [])
        (.tip 1 [(26,39)])
        (.tip 1 [(22,30),(80,22)])
        (.tip 1 []))
      (.cut 24 ⟨885455,593491,0,0⟩
        (.cut 36 ⟨792612,0,716122,0⟩
          (.cut 37 ⟨718405,0,802463,0⟩
            (.tip 1 [(26,39),(76,22)])
            (.tip 1 [])
            (.tip 1 [(26,16),(4,29),(76,50)])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 23 ⟨842031,676137,0,0⟩
            (.tip 1 [(80,50)])
            (.tip 1 [(80,50)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 28 ⟨883972,0,642642,0⟩
          (.tip 1 [(26,39),(4,29),(76,43)])
          (.tip 1 [])
          (.tip 1 [(80,43)])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])))

private theorem checkedB :
    ProductTree.inspect family ⟨80,102,26,93⟩ 222999643 ⟨999999,809104,999999,999999⟩ treeB = true := by
  decide +kernel

private def treeC : ProductTree.Branch :=
  (.cut 7 ⟨672705,711560,0,0⟩
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.cut 20 ⟨0,890213,0,835254⟩
        (.tip 1 [])
        (.cut 47 ⟨478615,398495,0,891578⟩
          (.cut 58 ⟨0,874169,0,901392⟩
            (.tip 1 [])
            (.tip 1 [(13,58),(80,5)])
            (.tip 1 [])
            (.tip 1 [(93,58)]))
          (.tip 1 [(80,5)])
          (.tip 1 [])
          (.tip 1 [(13,20),(80,47)]))
        (.tip 1 [])
        (.cut 60 ⟨0,958117,0,727642⟩
          (.tip 1 [])
          (.cut 60 ⟨0,958116,0,727642⟩
            (.tip 1 [])
            (.tip 1 [(93,59)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(93,53)])))
      (.cut 3 ⟨494545,391918,0,853901⟩
        (.tip 1 [(80,5)])
        (.tip 1 [(80,5)])
        (.tip 1 [])
        (.tip 1 [(80,41)]))
      (.tip 1 [])
      (.cut 8 ⟨569605,932531,0,0⟩
        (.tip 1 [(93,53),(9,8)])
        (.cut 54 ⟨629008,888453,0,0⟩
          (.tip 1 [(80,8)])
          (.tip 1 [(80,21)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 29 ⟨725722,0,0,702011⟩
      (.cut 2 ⟨534258,429196,0,835299⟩
        (.tip 1 [(80,5)])
        (.tip 1 [(80,5)])
        (.tip 1 [])
        (.tip 1 [(80,41)]))
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(80,50)]))
    (.tip 1 [])
    (.tip 1 []))

private theorem checkedC :
    ProductTree.inspect family ⟨80,102,26,93⟩ 222999643 ⟨999999,999999,220259,999999⟩ treeC = true := by
  decide +kernel

private def treeD : ProductTree.Branch :=
  (.cut 7 ⟨672705,711560,0,0⟩
    (.cut 51 ⟨0,801914,584837,0⟩
      (.tip 1 [])
      (.cut 14 ⟨0,703212,720312,0⟩
        (.tip 1 [])
        (.tip 1 [(26,39)])
        (.tip 1 [(22,30),(80,22)])
        (.tip 1 []))
      (.cut 8 ⟨569605,932531,0,0⟩
        (.cut 52 ⟨0,924860,398372,0⟩
          (.tip 1 [])
          (.tip 1 [(26,55)])
          (.tip 1 [(93,53),(9,8)])
          (.tip 1 []))
        (.cut 55 ⟨0,899802,448681,0⟩
          (.tip 1 [])
          (.cut 33 ⟨0,867327,506284,0⟩
            (.tip 1 [])
            (.cut 32 ⟨0,828470,538383,0⟩
              (.tip 1 [])
              (.tip 1 [(22,40),(80,10)])
              (.tip 1 [(22,33),(80,21)])
              (.tip 1 []))
            (.cut 27 ⟨633805,870368,0,0⟩
              (.tip 1 [(22,33),(80,54)])
              (.tip 1 [(22,33),(80,21)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.cut 54 ⟨629008,888453,0,0⟩
            (.cut 52 ⟨0,920753,402475,0⟩
              (.tip 1 [])
              (.tip 1 [(26,55),(76,54)])
              (.cut 8 ⟨569605,932530,0,0⟩
                (.tip 1 [(26,52)])
                (.tip 1 [(26,52),(76,54)])
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 [(80,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.cut 24 ⟨885455,593491,0,0⟩
      (.cut 36 ⟨792612,0,716122,0⟩
        (.cut 37 ⟨718405,0,802463,0⟩
          (.tip 1 [(26,39),(76,22)])
          (.tip 1 [])
          (.tip 1 [(26,16),(4,29),(76,50)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 29 ⟨750184,0,0,677548⟩
          (.tip 1 [(80,29)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(80,50)]))
        (.tip 1 []))
      (.cut 28 ⟨883972,0,642642,0⟩
        (.tip 1 [(26,39),(4,29),(76,43)])
        (.tip 1 [])
        (.tip 1 [(80,43)])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem checkedD :
    ProductTree.inspect family ⟨80,102,26,93⟩ 222999643 ⟨999999,999999,999999,722620⟩ treeD = true := by
  decide +kernel

theorem bounds_of_lower {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    (hl : 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ (levels n)) :
    Quad.LE ⟨409720,809105,220260,722621⟩ (levels n) := by
  have hv := family_valid hn
  obtain ⟨ha,hb,hc,hd⟩ := levels_max ((show 9 ≤ 14 by decide).trans hn.hn14)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checkedA)
    exact ⟨Nat.le_of_lt_succ h, hb, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checkedB)
    exact ⟨ha, Nat.le_of_lt_succ h, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checkedC)
    exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checkedD)
    exact ⟨ha, hb, hc, Nat.le_of_lt_succ h⟩

theorem bounds2071 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,7,1⟩) :
    409720 ≤ low 9 1000000 n 2 ∧ 809105 ≤ low 9 1000000 n 3 ∧
      220260 ≤ low 9 1000000 n 5 ∧ 722621 ≤ low 9 1000000 n 7 :=
  bounds_of_lower (of_pack hij hj hbad ht hd hw) (lower hij hj hbad ht hd hw)

end Erdos699.Peaks.Eight.ReverseSeven
