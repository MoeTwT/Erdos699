module

public import Erdos699.EightReverseSevenBounds
import all Erdos699.EightReverseSevenBounds

/-!
# Lower bounds for effective exponents in the order 2,0,t,1

Each capped upper bound remains valid if any coordinate of the levels
is decreased. An interpolation lower bound for the decreased coordinates
then forces four separate lower bounds on those coordinates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ReverseSeven
open Slots Nine Nine.Combine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem valid_sublevels {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n)) : ProductTree.Valid family x := by
  intro r hr
  apply lt_of_le_of_lt _ (family_valid hn r hr)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (min_le_min (Nat.mul_le_mul_left _ hx.1) le_rfl)
    (min_le_min (Nat.mul_le_mul_left _ hx.2.1) le_rfl))
    (min_le_min (Nat.mul_le_mul_left _ hx.2.2.1) le_rfl))
    (min_le_min (Nat.mul_le_mul_left _ hx.2.2.2) le_rfl)

theorem max_sublevels {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n)) : x.LE ⟨999999,999999,999999,999999⟩ := by
  obtain ⟨ha,hb,hc,hd⟩ := levels_max ((show 9 ≤ 14 by decide).trans hn.hn14)
  exact ⟨hx.1.trans ha, hx.2.1.trans hb, hx.2.2.1.trans hc, hx.2.2.2.trans hd⟩

theorem bounds2071_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ x) :
    Quad.LE ⟨409720,809105,220260,722621⟩ x := by
  have hv := valid_sublevels hn hx
  obtain ⟨ha,hb,hc,hd⟩ := max_sublevels hn hx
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

private def tree2061A : ProductTree.Branch :=
  (.cut 15 ⟨0,749392,626724,0⟩
    (.tip 1 [])
    (.cut 34 ⟨0,0,617181,764490⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(39,35)])
      (.tip 1 [(39,39)]))
    (.cut 20 ⟨0,890213,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,424946,923366⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.cut 57 ⟨0,0,312255,974789⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(39,57),(60,58)])
            (.cut 35 ⟨0,0,390638,961274⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(39,35),(60,58)])
              (.cut 35 ⟨0,0,394807,957105⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(39,35),(60,58)])
                (.cut 35 ⟨0,0,394807,957104⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(99,58)])
                  (.cut 58 ⟨0,874168,0,901392⟩
                    (.tip 1 [])
                    (.tip 1 [(39,56)])
                    (.tip 1 [])
                    (.tip 1 []))))))
          (.tip 1 [])
          (.tip 1 [(99,58)]))
        (.cut 32 ⟨0,828470,538382,0⟩
          (.tip 1 [])
          (.tip 1 [(39,30)])
          (.cut 58 ⟨0,874169,0,901392⟩
            (.tip 1 [])
            (.cut 33 ⟨0,865129,508480,0⟩
              (.tip 1 [])
              (.tip 1 [(39,33)])
              (.tip 1 [(90,58),(39,33)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 33 ⟨0,867327,506282,0⟩
              (.tip 1 [])
              (.tip 1 [(39,33)])
              (.tip 1 [(99,58),(30,33)])
              (.tip 1 [])))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 52 ⟨0,924860,398371,0⟩
        (.tip 1 [])
        (.cut 33 ⟨0,867327,506283,0⟩
          (.tip 1 [])
          (.tip 1 [(39,30)])
          (.tip 1 [(99,59),(30,55)])
          (.tip 1 []))
        (.cut 60 ⟨0,958117,0,727642⟩
          (.tip 1 [])
          (.tip 1 [(99,59),(30,52)])
          (.tip 1 [])
          (.tip 1 [(99,53),(30,52)]))
        (.tip 1 [])))
    (.tip 1 []))

private theorem checked2061A :
    ProductTree.inspect family ⟨90,129,39,99⟩ 258999562 ⟨388472,999999,999999,999999⟩ tree2061A = true := by
  decide +kernel

private def tree2061B : ProductTree.Branch :=
  (.cut 29 ⟨725723,0,0,702011⟩
    (.cut 34 ⟨0,0,617181,764490⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 2 ⟨539158,429196,0,830395⟩
        (.cut 47 ⟨478609,398495,0,891578⟩
          (.cut 56 ⟨0,0,424299,924017⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(9,35),(90,5)])
            (.tip 1 [(39,56),(60,47)]))
          (.tip 1 [(9,35),(90,5)])
          (.tip 1 [])
          (.tip 1 [(9,34),(90,47)]))
        (.tip 1 [(9,35),(90,5)])
        (.tip 1 [])
        (.cut 42 ⟨635795,264191,0,786005⟩
          (.cut 46 ⟨592511,469553,0,798929⟩
            (.tip 1 [(9,34),(90,46)])
            (.tip 1 [(9,34),(90,46)])
            (.tip 1 [])
            (.tip 1 [(9,34),(90,42)]))
          (.tip 1 [(9,34),(90,41)])
          (.tip 1 [])
          (.cut 7 ⟨672704,711560,0,0⟩
            (.cut 22 ⟨670083,747391,0,0⟩
              (.cut 41 ⟨660232,264191,0,777050⟩
                (.tip 1 [(9,34),(90,41)])
                (.tip 1 [(9,34),(90,41)])
                (.tip 1 [])
                (.cut 41 ⟨664918,264191,0,772355⟩
                  (.tip 1 [(9,34),(90,41)])
                  (.tip 1 [(9,34),(90,41)])
                  (.tip 1 [])
                  (.cut 41 ⟨666744,264191,0,770536⟩
                    (.tip 1 [(9,34),(90,41)])
                    (.tip 1 [(9,34),(90,41)])
                    (.tip 1 [])
                    (.cut 34 ⟨0,0,617176,764490⟩
                      (.tip 1 [])
                      (.tip 1 [])
                      (.cut 22 ⟨670082,747391,0,0⟩
                        (.cut 34 ⟨0,0,617175,764490⟩
                          (.tip 1 [])
                          (.tip 1 [])
                          (.tip 1 [(90,41)])
                          (.tip 1 []))
                        (.tip 1 [(9,34),(90,41)])
                        (.tip 1 [])
                        (.tip 1 []))
                      (.tip 1 [(39,34),(90,22)])))))
              (.tip 1 [(9,34),(90,41)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [(9,34),(90,41)])
            (.tip 1 [])
            (.tip 1 []))))
      (.cut 16 ⟨0,678375,752803,0⟩
        (.tip 1 [])
        (.cut 18 ⟨0,0,722032,723608⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(39,34),(60,0)])
          (.cut 39 ⟨0,578714,914912,0⟩
            (.tip 1 [])
            (.tip 1 [(39,39),(90,29)])
            (.cut 37 ⟨708488,0,812379,0⟩
              (.tip 1 [(39,16)])
              (.tip 1 [])
              (.tip 1 [(51,29),(39,37)])
              (.tip 1 []))
            (.tip 1 [])))
        (.cut 15 ⟨0,748768,627337,0⟩
          (.tip 1 [])
          (.cut 19 ⟨0,0,698230,734441⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 7 ⟨672704,711560,0,0⟩
              (.cut 34 ⟨0,0,632300,749366⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(39,34),(90,22)])
                (.tip 1 [(39,15),(90,22)]))
              (.cut 34 ⟨0,0,632300,749366⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(39,34),(90,22)])
                (.tip 1 [(39,19),(90,22)]))
              (.tip 1 [])
              (.tip 1 []))
            (.cut 7 ⟨672704,711560,0,0⟩
              (.tip 1 [(39,14),(90,22)])
              (.tip 1 [(39,14),(90,22)])
              (.tip 1 [])
              (.tip 1 [])))
          (.cut 7 ⟨672704,711560,0,0⟩
            (.tip 1 [(39,34),(90,22)])
            (.tip 1 [(39,34),(90,22)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 24 ⟨885455,593491,0,0⟩
      (.cut 22 ⟨707326,710149,0,0⟩
        (.cut 16 ⟨0,678375,752803,0⟩
          (.tip 1 [])
          (.tip 1 [(39,39)])
          (.tip 1 [(39,14),(90,22)])
          (.tip 1 []))
        (.cut 37 ⟨718405,0,802464,0⟩
          (.cut 16 ⟨0,673996,757182,0⟩
            (.tip 1 [])
            (.cut 39 ⟨0,578714,914911,0⟩
              (.tip 1 [])
              (.tip 1 [(39,39)])
              (.tip 1 [(39,37)])
              (.tip 1 []))
            (.tip 1 [(39,16),(90,22)])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 49 ⟨811821,658669,0,604936⟩
            (.cut 29 ⟨750184,0,0,677547⟩
              (.tip 1 [(39,16),(90,29)])
              (.tip 1 [])
              (.tip 1 [])
              (.cut 16 ⟨0,678375,752804,0⟩
                (.tip 1 [])
                (.tip 1 [(39,16),(90,50)])
                (.tip 1 [(39,14),(90,50)])
                (.tip 1 [])))
            (.cut 11 ⟨838682,0,694526,0⟩
              (.tip 1 [(90,50)])
              (.tip 1 [])
              (.tip 1 [(90,50)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 11 ⟨838682,0,694526,0⟩
              (.tip 1 [(39,16),(90,49)])
              (.tip 1 [])
              (.tip 1 [(90,49)])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 13 ⟨858780,0,673465,0⟩
        (.cut 37 ⟨718405,0,802465,0⟩
          (.tip 1 [(39,39)])
          (.tip 1 [])
          (.tip 1 [(90,29)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 25 ⟨939027,547309,0,0⟩
          (.tip 1 [(90,43)])
          (.tip 1 [(90,43)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])))

private theorem checked2061B :
    ProductTree.inspect family ⟨90,129,39,99⟩ 258999562 ⟨999999,762328,999999,999999⟩ tree2061B = true := by
  decide +kernel

private def tree2061C : ProductTree.Branch :=
  (.cut 7 ⟨672705,711560,0,0⟩
    (.cut 45 ⟨537427,836146,0,754374⟩
      (.cut 20 ⟨0,890213,0,835254⟩
        (.tip 1 [])
        (.cut 47 ⟨478613,398495,0,891578⟩
          (.tip 1 [(9,58),(90,5)])
          (.tip 1 [(90,5)])
          (.tip 1 [])
          (.tip 1 [(9,20),(90,47)]))
        (.tip 1 [])
        (.cut 60 ⟨0,958117,0,727642⟩
          (.tip 1 [])
          (.cut 60 ⟨0,958116,0,727642⟩
            (.tip 1 [])
            (.tip 1 [(99,59)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(99,53)])))
      (.cut 3 ⟨494545,391918,0,853905⟩
        (.tip 1 [(90,5)])
        (.tip 1 [(90,5)])
        (.tip 1 [])
        (.tip 1 [(90,41)]))
      (.tip 1 [])
      (.cut 8 ⟨569605,932531,0,0⟩
        (.tip 1 [(99,53),(30,8)])
        (.cut 54 ⟨629008,888453,0,0⟩
          (.tip 1 [(90,8)])
          (.tip 1 [(90,21)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 [])))
    (.cut 29 ⟨725723,0,0,702011⟩
      (.tip 1 [(90,5)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(90,50)]))
    (.tip 1 [])
    (.tip 1 []))

private theorem checked2061C :
    ProductTree.inspect family ⟨90,129,39,99⟩ 258999562 ⟨999999,999999,142167,999999⟩ tree2061C = true := by
  decide +kernel

private def tree2061D : ProductTree.Branch :=
  (.cut 7 ⟨672705,711560,0,0⟩
    (.cut 15 ⟨0,749392,626724,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,675522,755659,0⟩
        (.tip 1 [])
        (.tip 1 [(39,39)])
        (.tip 1 [(39,16),(90,22)])
        (.tip 1 []))
      (.cut 52 ⟨0,924860,398371,0⟩
        (.tip 1 [])
        (.cut 33 ⟨0,867327,506283,0⟩
          (.tip 1 [])
          (.cut 32 ⟨0,828470,538382,0⟩
            (.tip 1 [])
            (.tip 1 [(39,30),(90,10)])
            (.tip 1 [(39,33),(90,21)])
            (.tip 1 []))
          (.cut 55 ⟨0,905616,442867,0⟩
            (.tip 1 [])
            (.cut 27 ⟨633557,870616,0,0⟩
              (.tip 1 [(39,55),(90,54)])
              (.tip 1 [(39,33),(90,21)])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 54 ⟨629008,888453,0,0⟩
              (.tip 1 [(39,17),(90,54)])
              (.tip 1 [(90,21)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 []))
        (.cut 8 ⟨569605,932531,0,0⟩
          (.tip 1 [(39,52),(90,8)])
          (.tip 1 [(39,52),(90,21)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 36 ⟨792612,0,716125,0⟩
      (.cut 37 ⟨710458,0,810413,0⟩
        (.tip 1 [(39,39),(90,22)])
        (.tip 1 [])
        (.tip 1 [(39,16),(90,48)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.cut 23 ⟨839011,679157,0,0⟩
          (.tip 1 [(90,49)])
          (.tip 1 [(90,49)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [(39,11),(51,43)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem checked2061D :
    ProductTree.inspect family ⟨90,129,39,99⟩ 258999562 ⟨999999,999999,999999,645546⟩ tree2061D = true := by
  decide +kernel

theorem bounds2061_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 258999562 ≤ Quad.dot ⟨90,129,39,99⟩ x) :
    Quad.LE ⟨388473,762329,142168,645547⟩ x := by
  have hv := valid_sublevels hn hx
  obtain ⟨ha,hb,hc,hd⟩ := max_sublevels hn hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2061A)
    exact ⟨Nat.le_of_lt_succ h, hb, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2061B)
    exact ⟨ha, Nat.le_of_lt_succ h, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2061C)
    exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2061D)
    exact ⟨ha, hb, hc, Nat.le_of_lt_succ h⟩

end Erdos699.Peaks.Eight.ReverseSeven
