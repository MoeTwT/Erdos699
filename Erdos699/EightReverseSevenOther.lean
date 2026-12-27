module

public import Erdos699.EightReverseSevenTransfer

/-!
# Further bounds for the orders 2,0,t,1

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

private def tree2051A : ProductTree.Branch :=
  (.cut 15 ⟨0,749392,626717,0⟩
    (.tip 1 [])
    (.cut 34 ⟨0,0,617408,764262⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(61,35)])
      (.tip 1 [(61,39)]))
    (.cut 20 ⟨0,890213,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,424946,923367⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 57 ⟨0,0,312255,974789⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(61,57),(38,58)])
          (.cut 58 ⟨0,874169,0,901392⟩
            (.tip 1 [])
            (.tip 1 [(61,35),(38,58)])
            (.tip 1 [])
            (.tip 1 [(99,58)])))
        (.cut 32 ⟨0,828470,538381,0⟩
          (.tip 1 [])
          (.cut 51 ⟨0,801914,584834,0⟩
            (.tip 1 [])
            (.tip 1 [(61,34)])
            (.tip 1 [(61,40)])
            (.tip 1 []))
          (.cut 33 ⟨0,867327,506282,0⟩
            (.tip 1 [])
            (.cut 33 ⟨0,863820,509789,0⟩
              (.tip 1 [])
              (.cut 33 ⟨0,863819,509789,0⟩
                (.tip 1 [])
                (.cut 32 ⟨0,828470,538380,0⟩
                  (.tip 1 [])
                  (.tip 1 [(61,56)])
                  (.cut 56 ⟨0,0,424946,923366⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(61,56)])
                    (.tip 1 [(61,56)]))
                  (.tip 1 []))
                (.tip 1 [(61,56)])
                (.tip 1 []))
              (.tip 1 [(61,33)])
              (.tip 1 []))
            (.cut 58 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.tip 2 [(31,56),(167,58),(91,33)])
              (.tip 1 [])
              (.tip 1 [(99,58),(30,33)]))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 55 ⟨0,905616,442867,0⟩
        (.tip 1 [])
        (.cut 33 ⟨0,863820,509789,0⟩
          (.tip 1 [])
          (.tip 1 [(61,30)])
          (.tip 1 [(68,20),(61,55)])
          (.tip 1 []))
        (.cut 60 ⟨0,958117,0,727642⟩
          (.tip 1 [])
          (.tip 1 [(99,59),(30,17)])
          (.tip 1 [])
          (.tip 1 [(99,53),(30,17)]))
        (.tip 1 [])))
    (.tip 1 []))

private theorem checked2051A :
    ProductTree.inspect family ⟨90,129,61,99⟩ 258999540 ⟨259031,999999,999999,999999⟩ tree2051A = true := by
  decide +kernel

private def tree2051B : ProductTree.Branch :=
  (.cut 29 ⟨725723,0,0,702011⟩
    (.cut 34 ⟨0,0,617408,764262⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(9,35),(90,5)])
      (.cut 18 ⟨0,0,722032,723609⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(61,34),(38,29)])
        (.cut 37 ⟨708489,0,812379,0⟩
          (.cut 18 ⟨0,0,722032,723608⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(61,18)])
            (.cut 18 ⟨0,0,722032,723607⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(61,37)])))
          (.tip 1 [])
          (.tip 1 [(29,29),(61,37)])
          (.tip 1 []))))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 36 ⟨792612,0,716123,0⟩
      (.cut 37 ⟨708488,0,812379,0⟩
        (.tip 1 [(61,37)])
        (.tip 1 [])
        (.tip 1 [(90,29)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 12 ⟨926219,0,607266,0⟩
        (.tip 1 [(90,43)])
        (.tip 1 [])
        (.tip 1 [(90,43)])
        (.tip 1 []))
      (.tip 1 [])))

private theorem checked2051B :
    ProductTree.inspect family ⟨90,129,61,99⟩ 258999540 ⟨999999,485262,999999,999999⟩ tree2051B = true := by
  decide +kernel

private def tree2051C : ProductTree.Branch :=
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

private theorem checked2051C :
    ProductTree.inspect family ⟨90,129,61,99⟩ 258999540 ⟨999999,999999,90893,999999⟩ tree2051C = true := by
  decide +kernel

private def tree2051D : ProductTree.Branch :=
  (.cut 7 ⟨672705,711560,0,0⟩
    (.cut 15 ⟨0,749392,626717,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,673997,757182,0⟩
        (.tip 1 [])
        (.tip 1 [(61,39)])
        (.tip 1 [(61,16),(68,22)])
        (.tip 1 []))
      (.cut 55 ⟨0,905616,442867,0⟩
        (.tip 1 [])
        (.cut 33 ⟨0,863820,509789,0⟩
          (.tip 1 [])
          (.tip 1 [(61,30),(68,21)])
          (.tip 1 [(39,55),(90,21)])
          (.tip 1 []))
        (.cut 8 ⟨569605,932531,0,0⟩
          (.tip 1 [(39,17),(90,8)])
          (.tip 1 [(39,17),(90,21)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 36 ⟨792612,0,716123,0⟩
      (.cut 37 ⟨708488,0,812379,0⟩
        (.cut 16 ⟨0,673996,757182,0⟩
          (.tip 1 [])
          (.cut 39 ⟨0,578714,914908,0⟩
            (.tip 1 [])
            (.tip 1 [(61,39)])
            (.tip 1 [(61,37)])
            (.tip 1 []))
          (.tip 1 [(61,16),(68,22)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 16 ⟨0,678375,752803,0⟩
          (.tip 1 [])
          (.tip 1 [(61,37)])
          (.tip 1 [(61,36),(29,22)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.cut 23 ⟨839011,679157,0,0⟩
          (.cut 11 ⟨830187,0,703020,0⟩
            (.cut 22 ⟨707326,710149,0,0⟩
              (.tip 1 [(90,22)])
              (.cut 22 ⟨707326,710148,0,0⟩
                (.tip 1 [(90,22)])
                (.cut 22 ⟨707326,710147,0,0⟩
                  (.tip 1 [])
                  (.cut 11 ⟨830186,0,703020,0⟩
                    (.tip 1 [(61,36)])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 []))
                  (.tip 1 [])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [(61,11),(29,23)])
            (.tip 1 []))
          (.cut 13 ⟨858780,0,673465,0⟩
            (.tip 1 [(61,11),(29,23)])
            (.tip 1 [])
            (.tip 1 [(61,38),(29,23)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [(61,11),(29,25)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem checked2051D :
    ProductTree.inspect family ⟨90,129,61,99⟩ 258999540 ⟨999999,999999,999999,494857⟩ tree2051D = true := by
  decide +kernel

theorem bounds2051_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 258999540 ≤ Quad.dot ⟨90,129,61,99⟩ x) :
    Quad.LE ⟨259032,485263,90894,494858⟩ x := by
  have hv := valid_sublevels hn hx
  obtain ⟨ha,hb,hc,hd⟩ := max_sublevels hn hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2051A)
    exact ⟨Nat.le_of_lt_succ h, hb, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2051B)
    exact ⟨ha, Nat.le_of_lt_succ h, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2051C)
    exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2051D)
    exact ⟨ha, hb, hc, Nat.le_of_lt_succ h⟩

private def tree2041A : ProductTree.Branch :=
  (.cut 15 ⟨0,749392,626716,0⟩
    (.tip 1 [])
    (.cut 34 ⟨0,0,632300,749366⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(74,35)])
      (.cut 16 ⟨0,673997,757182,0⟩
        (.tip 1 [])
        (.tip 1 [(74,39)])
        (.tip 1 [(74,16)])
        (.tip 1 [])))
    (.cut 20 ⟨0,890213,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,424946,923367⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 35 ⟨0,0,383153,968761⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(74,35),(25,58)])
          (.tip 1 [(74,35),(25,58)]))
        (.cut 32 ⟨0,828470,538382,0⟩
          (.tip 1 [])
          (.cut 51 ⟨0,801914,584834,0⟩
            (.tip 1 [])
            (.tip 1 [(74,34)])
            (.tip 1 [(74,40)])
            (.tip 1 []))
          (.cut 33 ⟨0,867327,506282,0⟩
            (.tip 1 [])
            (.cut 33 ⟨0,863820,509789,0⟩
              (.tip 1 [])
              (.cut 33 ⟨0,863819,509789,0⟩
                (.tip 1 [])
                (.cut 56 ⟨0,0,424946,923366⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(74,56)])
                  (.cut 56 ⟨0,0,424946,923365⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(74,32)])))
                (.tip 1 [(74,56)])
                (.tip 1 []))
              (.tip 1 [(74,33)])
              (.tip 1 []))
            (.cut 58 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.tip 1 [(22,56),(77,58),(52,33)])
              (.tip 1 [])
              (.tip 1 [(99,58),(30,33)]))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 55 ⟨0,899802,448681,0⟩
        (.tip 1 [])
        (.cut 32 ⟨0,828470,538381,0⟩
          (.tip 1 [])
          (.tip 1 [(74,30)])
          (.tip 1 [(55,20),(74,33)])
          (.tip 1 []))
        (.tip 1 [(99,53),(30,55)])
        (.tip 1 [])))
    (.tip 1 []))

private theorem checked2041A :
    ProductTree.inspect family ⟨90,129,74,99⟩ 258999527 ⟨181265,999999,999999,999999⟩ tree2041A = true := by
  decide +kernel

private def tree2041B : ProductTree.Branch :=
  (.cut 29 ⟨725723,0,0,702011⟩
    (.cut 19 ⟨0,0,698232,734441⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 56 ⟨0,0,424946,923369⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(9,35),(90,5)])
        (.tip 1 [(9,34),(90,41)]))
      (.cut 18 ⟨0,0,722032,723608⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(74,19),(25,29)])
        (.cut 37 ⟨708489,0,812379,0⟩
          (.cut 18 ⟨0,0,722032,723607⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(74,37)]))
          (.tip 1 [])
          (.tip 1 [(16,29),(74,37)])
          (.tip 1 []))))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 36 ⟨783094,0,725638,0⟩
      (.cut 37 ⟨708489,0,812379,0⟩
        (.tip 1 [(74,37)])
        (.tip 1 [])
        (.tip 1 [(90,29)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 12 ⟨925494,0,607991,0⟩
        (.tip 1 [(90,43)])
        (.tip 1 [])
        (.tip 1 [(90,43)])
        (.tip 1 []))
      (.tip 1 [])))

private theorem checked2041B :
    ProductTree.inspect family ⟨90,129,74,99⟩ 258999527 ⟨999999,384487,999999,999999⟩ tree2041B = true := by
  decide +kernel

private def tree2041C : ProductTree.Branch :=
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

private theorem checked2041C :
    ProductTree.inspect family ⟨90,129,74,99⟩ 258999527 ⟨999999,999999,74925,999999⟩ tree2041C = true := by
  decide +kernel

private def tree2041D : ProductTree.Branch :=
  (.cut 7 ⟨672705,711560,0,0⟩
    (.cut 15 ⟨0,749392,626716,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,673997,757182,0⟩
        (.tip 1 [])
        (.cut 39 ⟨0,578714,914911,0⟩
          (.tip 1 [])
          (.tip 1 [(74,39)])
          (.tip 1 [(74,39)])
          (.tip 1 []))
        (.tip 1 [(74,16),(55,22)])
        (.tip 1 []))
      (.cut 55 ⟨0,899802,448681,0⟩
        (.tip 1 [])
        (.cut 32 ⟨0,828470,538381,0⟩
          (.tip 1 [])
          (.tip 1 [(74,30),(55,10)])
          (.tip 1 [(39,33),(90,21)])
          (.tip 1 []))
        (.cut 8 ⟨569605,932531,0,0⟩
          (.tip 1 [(39,55),(90,8)])
          (.tip 1 [(39,55),(90,21)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 36 ⟨783094,0,725638,0⟩
      (.cut 37 ⟨708489,0,812379,0⟩
        (.cut 39 ⟨0,578714,914909,0⟩
          (.tip 1 [])
          (.tip 1 [(74,39)])
          (.cut 16 ⟨0,673997,757182,0⟩
            (.tip 1 [])
            (.tip 1 [(74,37)])
            (.tip 1 [(74,16),(55,22)])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])
        (.cut 16 ⟨0,677746,753432,0⟩
          (.tip 1 [])
          (.tip 1 [(74,37)])
          (.tip 1 [(74,14),(55,22)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.cut 23 ⟨839011,679157,0,0⟩
          (.cut 11 ⟨830187,0,703020,0⟩
            (.cut 22 ⟨707326,710149,0,0⟩
              (.tip 1 [(74,14),(55,22)])
              (.cut 36 ⟨792612,0,716119,0⟩
                (.tip 1 [(74,36),(16,22)])
                (.tip 1 [])
                (.cut 11 ⟨830186,0,703020,0⟩
                  (.cut 36 ⟨792612,0,716118,0⟩
                    (.tip 1 [(90,22)])
                    (.tip 1 [])
                    (.cut 22 ⟨707326,710148,0,0⟩
                      (.tip 1 [(90,22)])
                      (.cut 22 ⟨707326,710147,0,0⟩
                        (.tip 1 [])
                        (.tip 1 [])
                        (.tip 1 [])
                        (.tip 1 []))
                      (.tip 1 [])
                      (.tip 1 []))
                    (.tip 1 []))
                  (.tip 1 [])
                  (.tip 1 [(90,22)])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [])
            (.tip 1 [(74,11),(16,23)])
            (.tip 1 []))
          (.cut 11 ⟨841039,0,692168,0⟩
            (.tip 1 [(74,11),(16,23)])
            (.tip 1 [])
            (.tip 1 [(74,38),(16,23)])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.cut 12 ⟨925494,0,607991,0⟩
          (.tip 1 [(74,11),(16,24)])
          (.tip 1 [])
          (.tip 1 [(90,25)])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem checked2041D :
    ProductTree.inspect family ⟨90,129,74,99⟩ 258999527 ⟨999999,999999,999999,400822⟩ tree2041D = true := by
  decide +kernel

theorem bounds2041_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 258999527 ≤ Quad.dot ⟨90,129,74,99⟩ x) :
    Quad.LE ⟨181266,384488,74926,400823⟩ x := by
  have hv := valid_sublevels hn hx
  obtain ⟨ha,hb,hc,hd⟩ := max_sublevels hn hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2041A)
    exact ⟨Nat.le_of_lt_succ h, hb, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2041B)
    exact ⟨ha, Nat.le_of_lt_succ h, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2041C)
    exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2041D)
    exact ⟨ha, hb, hc, Nat.le_of_lt_succ h⟩

private def tree2031A : ProductTree.Branch :=
  (.cut 15 ⟨0,748769,627337,0⟩
    (.tip 1 [])
    (.cut 34 ⟨0,0,632300,749369⟩
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(91,35)])
      (.cut 16 ⟨0,673997,757182,0⟩
        (.tip 1 [])
        (.tip 1 [(91,39)])
        (.tip 1 [(91,16)])
        (.tip 1 [])))
    (.cut 20 ⟨0,890213,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,424946,923366⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(91,35),(8,58)])
        (.cut 32 ⟨0,827879,538974,0⟩
          (.tip 1 [])
          (.cut 51 ⟨0,801142,585606,0⟩
            (.tip 1 [])
            (.tip 1 [(91,34)])
            (.tip 1 [(91,40)])
            (.tip 1 []))
          (.cut 33 ⟨0,867224,506385,0⟩
            (.tip 1 [])
            (.cut 33 ⟨0,863820,509789,0⟩
              (.tip 1 [])
              (.cut 33 ⟨0,863819,509789,0⟩
                (.tip 1 [])
                (.cut 56 ⟨0,0,424946,923365⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(91,32)]))
                (.tip 1 [(91,56)])
                (.tip 1 []))
              (.tip 1 [(91,33)])
              (.tip 1 []))
            (.cut 58 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.tip 1 [(38,58),(91,33)])
              (.tip 1 [])
              (.tip 1 [(99,58),(30,33)]))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 55 ⟨0,899802,448681,0⟩
        (.tip 1 [])
        (.cut 32 ⟨0,828470,538381,0⟩
          (.tip 1 [])
          (.tip 1 [(91,30)])
          (.tip 1 [(38,20),(91,33)])
          (.tip 1 []))
        (.tip 1 [(99,53),(30,55)])
        (.tip 1 [])))
    (.tip 1 []))

private theorem checked2031A :
    ProductTree.inspect family ⟨90,129,91,99⟩ 258999510 ⟨79571,999999,999999,999999⟩ tree2031A = true := by
  decide +kernel

private def tree2031B : ProductTree.Branch :=
  (.cut 34 ⟨0,0,632300,749369⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 29 ⟨725723,0,0,702011⟩
      (.tip 1 [(91,35),(8,41)])
      (.tip 1 [])
      (.tip 1 [])
      (.tip 1 [(90,29)]))
    (.cut 36 ⟨783094,0,725638,0⟩
      (.cut 37 ⟨708488,0,812379,0⟩
        (.cut 18 ⟨0,0,722032,723610⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(91,19)])
          (.cut 37 ⟨708487,0,812379,0⟩
            (.tip 1 [(91,18)])
            (.tip 1 [])
            (.tip 1 [(91,18)])
            (.tip 1 [])))
        (.tip 1 [])
        (.tip 1 [(9,19),(90,29)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 28 ⟨887973,0,638642,0⟩
        (.tip 1 [(9,19),(90,29)])
        (.tip 1 [])
        (.tip 1 [(9,34),(90,29)])
        (.tip 1 []))
      (.tip 1 [])))

private theorem checked2031B :
    ProductTree.inspect family ⟨90,129,91,99⟩ 258999510 ⟨999999,252704,999999,999999⟩ tree2031B = true := by
  decide +kernel

private def tree2031C : ProductTree.Branch :=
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

private theorem checked2031C :
    ProductTree.inspect family ⟨90,129,91,99⟩ 258999510 ⟨999999,999999,60928,999999⟩ tree2031C = true := by
  decide +kernel

private def tree2031D : ProductTree.Branch :=
  (.cut 15 ⟨0,748769,627337,0⟩
    (.tip 1 [])
    (.cut 36 ⟨783094,0,725638,0⟩
      (.cut 16 ⟨0,673997,757182,0⟩
        (.tip 1 [])
        (.cut 37 ⟨708488,0,812379,0⟩
          (.cut 39 ⟨0,578714,914908,0⟩
            (.tip 1 [])
            (.tip 1 [(91,39)])
            (.cut 39 ⟨0,578714,914907,0⟩
              (.tip 1 [])
              (.tip 1 [(90,37)])
              (.cut 37 ⟨708487,0,812379,0⟩
                (.cut 16 ⟨0,673996,757182,0⟩
                  (.tip 1 [])
                  (.tip 1 [(91,16)])
                  (.tip 1 [(91,16)])
                  (.tip 1 []))
                (.tip 1 [])
                (.tip 1 [(91,16)])
                (.tip 1 []))
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 [(1,16),(90,37)])
          (.tip 1 []))
        (.tip 1 [(39,16),(90,22)])
        (.tip 1 []))
      (.tip 1 [])
      (.cut 24 ⟨885457,593491,0,0⟩
        (.cut 23 ⟨833766,684403,0,0⟩
          (.cut 22 ⟨707326,710148,0,0⟩
            (.tip 1 [(39,14),(90,22)])
            (.tip 1 [(1,14),(90,36)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [(90,11)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [(90,11)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.cut 7 ⟨672705,711560,0,0⟩
      (.cut 55 ⟨0,899802,448681,0⟩
        (.tip 1 [])
        (.tip 1 [(39,30),(90,21)])
        (.tip 1 [(39,55),(90,21)])
        (.tip 1 []))
      (.cut 24 ⟨885455,593491,0,0⟩
        (.tip 1 [(90,23)])
        (.tip 1 [(90,25)])
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem checked2031D :
    ProductTree.inspect family ⟨90,129,91,99⟩ 258999510 ⟨999999,999999,999999,252869⟩ tree2031D = true := by
  decide +kernel

theorem bounds2031_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 258999510 ≤ Quad.dot ⟨90,129,91,99⟩ x) :
    Quad.LE ⟨79572,252705,60929,252870⟩ x := by
  have hv := valid_sublevels hn hx
  obtain ⟨ha,hb,hc,hd⟩ := max_sublevels hn hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2031A)
    exact ⟨Nat.le_of_lt_succ h, hb, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2031B)
    exact ⟨ha, Nat.le_of_lt_succ h, hc, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2031C)
    exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩
  · apply le_of_not_gt
    intro h
    refine (not_lt_of_ge hl) (ProductTree.sound hv ?_ checked2031D)
    exact ⟨ha, hb, hc, Nat.le_of_lt_succ h⟩

private def treep80_2071_c : ProductTree.Branch :=
  (.cut 7 ⟨673417,710849,0,0⟩
    (.cut 3 ⟨494545,391918,0,853907⟩
      (.cut 20 ⟨0,890214,0,835254⟩
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.tip 1 [(68,5)])
          (.tip 1 [])
          (.tip 1 [(68,47)]))
        (.tip 1 [])
        (.tip 1 [(68,53)]))
      (.tip 1 [(68,5)])
      (.tip 1 [])
      (.cut 45 ⟨537427,836146,0,754374⟩
        (.cut 59 ⟨0,924835,0,823133⟩
          (.tip 1 [])
          (.tip 1 [(68,59)])
          (.tip 1 [])
          (.cut 60 ⟨0,958118,0,727642⟩
            (.tip 1 [])
            (.cut 59 ⟨0,924835,0,823132⟩
              (.tip 1 [])
              (.tip 1 [(68,59)])
              (.tip 1 [])
              (.cut 59 ⟨0,924835,0,823131⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(68,60)])))
            (.tip 1 [])
            (.tip 1 [(68,53)])))
        (.cut 46 ⟨592511,469553,0,798928⟩
          (.tip 1 [(68,2)])
          (.tip 1 [(68,41)])
          (.tip 1 [])
          (.tip 1 [(68,41)]))
        (.tip 1 [])
        (.cut 8 ⟨569605,932531,0,0⟩
          (.tip 1 [(68,53)])
          (.cut 54 ⟨629174,888288,0,0⟩
            (.tip 1 [(68,54)])
            (.tip 1 [(68,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))))
    (.cut 29 ⟨725721,0,0,702011⟩
      (.cut 2 ⟨541586,429196,0,827965⟩
        (.tip 1 [(68,5)])
        (.tip 1 [(68,5)])
        (.tip 1 [])
        (.tip 1 [(68,41)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.tip 1 [(68,50)])
        (.tip 1 [(68,43)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem checkedp80_2071_c :
    ProductTree.inspect family ⟨68,68,34,68⟩ 167999714 ⟨999999,999999,303826,999999⟩ treep80_2071_c = true := by
  decide +kernel

theorem p80_2071_c_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 167999714 ≤ Quad.dot ⟨68,68,34,68⟩ x) :
    303827 ≤ x.c := by
  obtain ⟨ha,hb,_,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp80_2071_c)
  exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩

private def treep80_2061_c : ProductTree.Branch :=
  (.cut 7 ⟨673417,710849,0,0⟩
    (.cut 3 ⟨494545,391918,0,853907⟩
      (.cut 20 ⟨0,890214,0,835254⟩
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.tip 1 [(68,5)])
          (.tip 1 [])
          (.tip 1 [(68,47)]))
        (.tip 1 [])
        (.tip 1 [(68,53)]))
      (.tip 1 [(68,5)])
      (.tip 1 [])
      (.cut 45 ⟨537427,836146,0,754374⟩
        (.cut 59 ⟨0,924835,0,823133⟩
          (.tip 1 [])
          (.tip 1 [(68,59)])
          (.tip 1 [])
          (.cut 60 ⟨0,958118,0,727642⟩
            (.tip 1 [])
            (.cut 59 ⟨0,924835,0,823132⟩
              (.tip 1 [])
              (.tip 1 [(68,59)])
              (.tip 1 [])
              (.cut 59 ⟨0,924835,0,823131⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(68,60)])))
            (.tip 1 [])
            (.tip 1 [(68,53)])))
        (.cut 46 ⟨592511,469553,0,798928⟩
          (.tip 1 [(68,2)])
          (.tip 1 [(68,41)])
          (.tip 1 [])
          (.tip 1 [(68,41)]))
        (.tip 1 [])
        (.cut 8 ⟨569605,932531,0,0⟩
          (.tip 1 [(68,53)])
          (.cut 54 ⟨629174,888288,0,0⟩
            (.tip 1 [(68,54)])
            (.tip 1 [(68,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))))
    (.cut 29 ⟨725721,0,0,702011⟩
      (.cut 2 ⟨541586,429196,0,827965⟩
        (.tip 1 [(68,5)])
        (.tip 1 [(68,5)])
        (.tip 1 [])
        (.tip 1 [(68,41)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.tip 1 [(68,50)])
        (.tip 1 [(68,43)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem checkedp80_2061_c :
    ProductTree.inspect family ⟨68,68,38,68⟩ 167999710 ⟨999999,999999,271844,999999⟩ treep80_2061_c = true := by
  decide +kernel

theorem p80_2061_c_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ x) :
    271845 ≤ x.c := by
  obtain ⟨ha,hb,_,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp80_2061_c)
  exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩

private def treep61_2061_d : ProductTree.Branch :=
  (.cut 7 ⟨672704,711560,0,0⟩
    (.cut 15 ⟨0,749392,626713,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,673996,757182,0⟩
        (.tip 1 [])
        (.tip 1 [(27,39)])
        (.tip 1 [(27,16),(52,22)])
        (.tip 1 []))
      (.cut 52 ⟨0,922697,400531,0⟩
        (.tip 1 [])
        (.cut 33 ⟨0,867327,506284,0⟩
          (.tip 1 [])
          (.cut 32 ⟨0,828470,538382,0⟩
            (.tip 1 [])
            (.tip 1 [(27,30),(52,10)])
            (.tip 1 [(17,33),(62,21)])
            (.tip 1 []))
          (.cut 54 ⟨629036,888426,0,0⟩
            (.cut 55 ⟨0,902193,446291,0⟩
              (.tip 1 [])
              (.tip 1 [(27,55),(52,54)])
              (.tip 1 [(27,17),(52,54)])
              (.tip 1 []))
            (.tip 1 [(17,33),(62,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 8 ⟨569605,932532,0,0⟩
          (.cut 8 ⟨561718,940419,0,0⟩
            (.tip 1 [(27,52),(52,8)])
            (.tip 1 [(17,52),(62,8)])
            (.tip 1 [])
            (.tip 1 []))
          (.cut 54 ⟨629008,888453,0,0⟩
            (.tip 1 [(27,52),(52,8)])
            (.tip 1 [(62,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 []))
    (.cut 36 ⟨792612,0,716125,0⟩
      (.cut 37 ⟨710173,0,810695,0⟩
        (.cut 16 ⟨0,673997,757182,0⟩
          (.tip 1 [])
          (.tip 1 [(27,39)])
          (.tip 1 [(27,16),(52,22)])
          (.tip 1 []))
        (.tip 1 [])
        (.cut 16 ⟨0,678375,752803,0⟩
          (.tip 1 [])
          (.tip 1 [(17,16),(62,50)])
          (.tip 1 [(17,14),(62,50)])
          (.tip 1 []))
        (.tip 1 []))
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.cut 49 ⟨814567,655926,0,604936⟩
          (.tip 1 [(62,50)])
          (.tip 1 [(62,50)])
          (.tip 1 [])
          (.tip 1 [(62,49)]))
        (.cut 25 ⟨939964,546374,0,0⟩
          (.tip 1 [(62,43)])
          (.tip 1 [(62,43)])
          (.tip 1 [])
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.tip 1 []))
    (.tip 1 [])
    (.tip 1 []))

private theorem checkedp61_2061_d :
    ProductTree.inspect family ⟨62,79,27,75⟩ 174999712 ⟨999999,999999,999999,672234⟩ treep61_2061_d = true := by
  decide +kernel

theorem p61_2061_d_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 174999712 ≤ Quad.dot ⟨62,79,27,75⟩ x) :
    672235 ≤ x.d := by
  obtain ⟨ha,hb,hc,_⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp61_2061_d)
  exact ⟨ha, hb, hc, Nat.le_of_lt_succ h⟩

private def treep136_2061_b : ProductTree.Branch :=
  (.cut 29 ⟨725722,0,0,702011⟩
    (.cut 34 ⟨0,0,617179,764490⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 2 ⟨537076,429196,0,832482⟩
        (.cut 47 ⟨478616,398495,0,891578⟩
          (.cut 56 ⟨0,0,423499,924815⟩
            (.tip 1 [])
            (.tip 1 [])
            (.tip 1 [(14,35),(111,5)])
            (.tip 1 [(46,56),(79,47)]))
          (.tip 1 [(14,35),(111,5)])
          (.tip 1 [])
          (.tip 1 [(14,34),(111,47)]))
        (.tip 1 [(14,35),(111,5)])
        (.tip 1 [])
        (.cut 42 ⟨635795,264191,0,786002⟩
          (.cut 46 ⟨592511,469553,0,798930⟩
            (.tip 1 [(14,34),(111,46)])
            (.tip 1 [(14,34),(111,46)])
            (.tip 1 [])
            (.tip 1 [(14,34),(111,42)]))
          (.tip 1 [(14,34),(111,41)])
          (.tip 1 [])
          (.cut 7 ⟨672704,711560,0,0⟩
            (.cut 22 ⟨670083,747391,0,0⟩
              (.cut 41 ⟨660119,264191,0,777154⟩
                (.tip 1 [(14,34),(111,41)])
                (.tip 1 [(14,34),(111,41)])
                (.tip 1 [])
                (.cut 41 ⟨664809,264191,0,772470⟩
                  (.tip 1 [(14,34),(111,41)])
                  (.tip 1 [(14,34),(111,41)])
                  (.tip 1 [])
                  (.cut 41 ⟨666744,264191,0,770534⟩
                    (.tip 1 [(14,34),(111,41)])
                    (.tip 1 [(14,34),(111,41)])
                    (.tip 1 [])
                    (.cut 22 ⟨670082,747391,0,0⟩
                      (.cut 34 ⟨0,0,617176,764490⟩
                        (.tip 1 [])
                        (.tip 1 [])
                        (.cut 34 ⟨0,0,617175,764490⟩
                          (.tip 1 [])
                          (.tip 1 [])
                          (.cut 41 ⟨666744,264191,0,770533⟩
                            (.tip 1 [(111,41)])
                            (.tip 1 [(111,41)])
                            (.tip 1 [])
                            (.cut 41 ⟨666744,264191,0,770532⟩
                              (.tip 1 [(111,41)])
                              (.tip 1 [(111,41)])
                              (.tip 1 [])
                              (.cut 41 ⟨666744,264191,0,770531⟩
                                (.tip 1 [(111,41)])
                                (.tip 1 [(111,41)])
                                (.tip 1 [])
                                (.cut 41 ⟨666744,264191,0,770530⟩
                                  (.tip 1 [(111,41)])
                                  (.tip 1 [(111,41)])
                                  (.tip 1 [])
                                  (.cut 41 ⟨666744,264191,0,770529⟩
                                    (.tip 1 [(111,41)])
                                    (.tip 1 [(111,41)])
                                    (.tip 1 [])
                                    (.tip 1 [(111,41)]))))))
                          (.tip 1 []))
                        (.tip 1 [(46,34)]))
                      (.tip 1 [(14,34),(111,41)])
                      (.tip 1 [])
                      (.tip 1 [])))))
              (.tip 1 [(14,34),(111,41)])
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 [(14,34),(111,41)])
            (.tip 1 [])
            (.tip 1 []))))
      (.cut 16 ⟨0,678375,752806,0⟩
        (.tip 1 [])
        (.cut 18 ⟨0,0,722032,723609⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(46,34),(79,0)])
          (.cut 39 ⟨0,578714,914910,0⟩
            (.tip 1 [])
            (.tip 1 [(46,39),(111,29)])
            (.tip 1 [(65,29),(46,37)])
            (.tip 1 [])))
        (.cut 15 ⟨0,748768,627337,0⟩
          (.tip 1 [])
          (.cut 19 ⟨0,0,698230,734441⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 7 ⟨672704,711560,0,0⟩
              (.tip 1 [(46,34),(111,22)])
              (.tip 1 [(46,34),(111,22)])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 7 ⟨672704,711560,0,0⟩
              (.tip 1 [(46,14),(111,22)])
              (.tip 1 [(46,14),(111,22)])
              (.tip 1 [])
              (.tip 1 [])))
          (.cut 7 ⟨672704,711560,0,0⟩
            (.tip 1 [(46,34),(111,22)])
            (.tip 1 [(46,34),(111,22)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 [])
    (.cut 24 ⟨885458,593491,0,0⟩
      (.cut 22 ⟨707326,710148,0,0⟩
        (.cut 16 ⟨0,678375,752806,0⟩
          (.tip 1 [])
          (.tip 1 [(46,39)])
          (.tip 1 [(46,14),(111,22)])
          (.tip 1 []))
        (.cut 37 ⟨718405,0,802468,0⟩
          (.cut 16 ⟨0,673996,757182,0⟩
            (.tip 1 [])
            (.tip 1 [(46,39)])
            (.tip 1 [(46,16),(111,22)])
            (.tip 1 []))
          (.tip 1 [])
          (.cut 49 ⟨811821,658669,0,604936⟩
            (.cut 29 ⟨750184,0,0,677547⟩
              (.tip 1 [(46,16),(111,29)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(46,16),(111,50)]))
            (.cut 11 ⟨840127,0,693081,0⟩
              (.tip 1 [(111,50)])
              (.tip 1 [])
              (.tip 1 [(111,50)])
              (.tip 1 []))
            (.tip 1 [])
            (.cut 23 ⟨839164,679005,0,0⟩
              (.tip 1 [(46,16),(111,49)])
              (.tip 1 [(46,16),(111,49)])
              (.tip 1 [])
              (.tip 1 [])))
          (.tip 1 []))
        (.tip 1 [])
        (.tip 1 []))
      (.cut 13 ⟨861347,0,670902,0⟩
        (.tip 1 [(46,39),(111,29)])
        (.tip 1 [])
        (.tip 1 [(111,43)])
        (.tip 1 []))
      (.tip 1 [])
      (.tip 1 [])))

private theorem checkedp136_2061_b :
    ProductTree.inspect family ⟨111,165,46,125⟩ 324999419 ⟨999999,763119,999999,999999⟩ treep136_2061_b = true := by
  decide +kernel

theorem p136_2061_b_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 324999419 ≤ Quad.dot ⟨111,165,46,125⟩ x) :
    763120 ≤ x.b := by
  obtain ⟨ha,_,hc,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp136_2061_b)
  exact ⟨ha, Nat.le_of_lt_succ h, hc, hd⟩

private def treep80_2051_c : ProductTree.Branch :=
  (.cut 7 ⟨673417,710849,0,0⟩
    (.cut 3 ⟨494545,391918,0,853907⟩
      (.cut 20 ⟨0,890214,0,835254⟩
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.tip 1 [(68,5)])
          (.tip 1 [])
          (.tip 1 [(68,47)]))
        (.tip 1 [])
        (.tip 1 [(68,53)]))
      (.tip 1 [(68,5)])
      (.tip 1 [])
      (.cut 45 ⟨537427,836146,0,754374⟩
        (.cut 59 ⟨0,924835,0,823133⟩
          (.tip 1 [])
          (.tip 1 [(68,59)])
          (.tip 1 [])
          (.cut 60 ⟨0,958118,0,727642⟩
            (.tip 1 [])
            (.cut 59 ⟨0,924835,0,823132⟩
              (.tip 1 [])
              (.tip 1 [(68,59)])
              (.tip 1 [])
              (.cut 59 ⟨0,924835,0,823131⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(68,60)])))
            (.tip 1 [])
            (.tip 1 [(68,53)])))
        (.cut 46 ⟨592511,469553,0,798928⟩
          (.tip 1 [(68,2)])
          (.tip 1 [(68,41)])
          (.tip 1 [])
          (.tip 1 [(68,41)]))
        (.tip 1 [])
        (.cut 8 ⟨569605,932531,0,0⟩
          (.tip 1 [(68,53)])
          (.cut 54 ⟨629174,888288,0,0⟩
            (.tip 1 [(68,54)])
            (.tip 1 [(68,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))))
    (.cut 29 ⟨725721,0,0,702011⟩
      (.cut 2 ⟨541586,429196,0,827965⟩
        (.tip 1 [(68,5)])
        (.tip 1 [(68,5)])
        (.tip 1 [])
        (.tip 1 [(68,41)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.tip 1 [(68,50)])
        (.tip 1 [(68,43)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem checkedp80_2051_c :
    ProductTree.inspect family ⟨68,68,45,68⟩ 167999703 ⟨999999,999999,229557,999999⟩ treep80_2051_c = true := by
  decide +kernel

theorem p80_2051_c_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 167999703 ≤ Quad.dot ⟨68,68,45,68⟩ x) :
    229558 ≤ x.c := by
  obtain ⟨ha,hb,_,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp80_2051_c)
  exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩

private def treep80_2051_a : ProductTree.Branch :=
  (.cut 34 ⟨0,0,627907,753762⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 20 ⟨0,890214,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,424946,923367⟩
        (.tip 1 [])
        (.tip 1 [])
        (.cut 35 ⟨0,0,380997,970916⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(45,35),(23,58)])
          (.tip 1 [(45,35),(23,58)]))
        (.cut 32 ⟨0,828470,538381,0⟩
          (.tip 1 [])
          (.cut 51 ⟨0,801142,585606,0⟩
            (.tip 1 [])
            (.tip 1 [(45,34)])
            (.tip 1 [(45,40)])
            (.tip 1 []))
          (.cut 33 ⟨0,867327,506282,0⟩
            (.tip 1 [])
            (.cut 33 ⟨0,863820,509789,0⟩
              (.tip 1 [])
              (.cut 33 ⟨0,863819,509789,0⟩
                (.tip 1 [])
                (.cut 32 ⟨0,828470,538380,0⟩
                  (.tip 1 [])
                  (.tip 1 [(45,56)])
                  (.cut 56 ⟨0,0,424946,923366⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.tip 1 [(45,56)])
                    (.tip 1 [(45,56)]))
                  (.tip 1 []))
                (.tip 1 [(45,56)])
                (.tip 1 []))
              (.tip 1 [(45,33)])
              (.tip 1 []))
            (.cut 58 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.tip 2 [(45,56),(91,58),(45,33)])
              (.tip 1 [])
              (.tip 1 [(68,58)]))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 55 ⟨0,899803,448681,0⟩
        (.tip 1 [])
        (.tip 1 [(23,20),(45,30)])
        (.tip 1 [(68,53)])
        (.tip 1 [])))
    (.cut 15 ⟨0,749392,626714,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,673996,757182,0⟩
        (.tip 1 [])
        (.tip 1 [(45,39)])
        (.tip 1 [(45,34)])
        (.tip 1 []))
      (.tip 1 [(68,53)])
      (.tip 1 [])))

private theorem checkedp80_2051_a :
    ProductTree.inspect family ⟨68,68,45,68⟩ 167999703 ⟨327121,999999,999999,999999⟩ treep80_2051_a = true := by
  decide +kernel

theorem p80_2051_a_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 167999703 ≤ Quad.dot ⟨68,68,45,68⟩ x) :
    327122 ≤ x.a := by
  obtain ⟨_,hb,hc,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp80_2051_a)
  exact ⟨Nat.le_of_lt_succ h, hb, hc, hd⟩

private def treep80_2041_c : ProductTree.Branch :=
  (.cut 7 ⟨673417,710849,0,0⟩
    (.cut 3 ⟨494545,391918,0,853907⟩
      (.cut 20 ⟨0,890214,0,835254⟩
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.tip 1 [(68,5)])
          (.tip 1 [])
          (.tip 1 [(68,47)]))
        (.tip 1 [])
        (.tip 1 [(68,53)]))
      (.tip 1 [(68,5)])
      (.tip 1 [])
      (.cut 45 ⟨537427,836146,0,754374⟩
        (.cut 59 ⟨0,924835,0,823133⟩
          (.tip 1 [])
          (.tip 1 [(68,59)])
          (.tip 1 [])
          (.cut 60 ⟨0,958118,0,727642⟩
            (.tip 1 [])
            (.cut 59 ⟨0,924835,0,823132⟩
              (.tip 1 [])
              (.tip 1 [(68,59)])
              (.tip 1 [])
              (.cut 59 ⟨0,924835,0,823131⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(68,60)])))
            (.tip 1 [])
            (.tip 1 [(68,53)])))
        (.cut 46 ⟨592511,469553,0,798928⟩
          (.tip 1 [(68,2)])
          (.tip 1 [(68,41)])
          (.tip 1 [])
          (.tip 1 [(68,41)]))
        (.tip 1 [])
        (.cut 8 ⟨569605,932531,0,0⟩
          (.tip 1 [(68,53)])
          (.cut 54 ⟨629174,888288,0,0⟩
            (.tip 1 [(68,54)])
            (.tip 1 [(68,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))))
    (.cut 29 ⟨725721,0,0,702011⟩
      (.cut 2 ⟨541586,429196,0,827965⟩
        (.tip 1 [(68,5)])
        (.tip 1 [(68,5)])
        (.tip 1 [])
        (.tip 1 [(68,41)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.tip 1 [(68,50)])
        (.tip 1 [(68,43)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem checkedp80_2041_c :
    ProductTree.inspect family ⟨68,68,55,68⟩ 167999693 ⟨999999,999999,187819,999999⟩ treep80_2041_c = true := by
  decide +kernel

theorem p80_2041_c_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 167999693 ≤ Quad.dot ⟨68,68,55,68⟩ x) :
    187820 ≤ x.c := by
  obtain ⟨ha,hb,_,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp80_2041_c)
  exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩

private def treep80_2041_a : ProductTree.Branch :=
  (.cut 34 ⟨0,0,632300,749366⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 20 ⟨0,890214,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,424946,923367⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(55,35),(13,58)])
        (.cut 32 ⟨0,827435,539416,0⟩
          (.tip 1 [])
          (.cut 51 ⟨0,801142,585606,0⟩
            (.tip 1 [])
            (.cut 34 ⟨0,0,617178,764490⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(55,30)])
              (.tip 1 [(55,34)]))
            (.tip 1 [(55,40)])
            (.tip 1 []))
          (.cut 33 ⟨0,865164,508445,0⟩
            (.tip 1 [])
            (.cut 33 ⟨0,863820,509789,0⟩
              (.tip 1 [])
              (.cut 32 ⟨0,828470,538381,0⟩
                (.tip 1 [])
                (.tip 1 [(55,32)])
                (.cut 33 ⟨0,863819,509789,0⟩
                  (.tip 1 [])
                  (.cut 32 ⟨0,828470,538380,0⟩
                    (.tip 1 [])
                    (.tip 1 [(55,56)])
                    (.cut 56 ⟨0,0,424946,923366⟩
                      (.tip 1 [])
                      (.tip 1 [])
                      (.tip 1 [(55,56)])
                      (.cut 56 ⟨0,0,424946,923365⟩
                        (.tip 1 [])
                        (.tip 1 [])
                        (.tip 1 [])
                        (.tip 1 [])))
                    (.tip 1 []))
                  (.tip 1 [(55,56)])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [(55,33)])
              (.tip 1 []))
            (.cut 58 ⟨0,874169,0,901392⟩
              (.tip 1 [])
              (.tip 1 [(13,58),(55,33)])
              (.tip 1 [])
              (.tip 1 [(13,58),(55,33)]))
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 33 ⟨0,867327,506283,0⟩
        (.tip 1 [])
        (.tip 1 [(55,34)])
        (.tip 1 [(68,53)])
        (.tip 1 [])))
    (.cut 15 ⟨0,748769,627337,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,673996,757182,0⟩
        (.tip 1 [])
        (.tip 1 [(55,39)])
        (.tip 1 [(55,16)])
        (.tip 1 []))
      (.cut 55 ⟨0,899803,448681,0⟩
        (.tip 1 [])
        (.tip 1 [(55,30)])
        (.tip 1 [(68,53)])
        (.tip 1 []))
      (.tip 1 [])))

private theorem checkedp80_2041_a :
    ProductTree.inspect family ⟨68,68,55,68⟩ 167999693 ⟨247948,999999,999999,999999⟩ treep80_2041_a = true := by
  decide +kernel

theorem p80_2041_a_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 167999693 ≤ Quad.dot ⟨68,68,55,68⟩ x) :
    247949 ≤ x.a := by
  obtain ⟨_,hb,hc,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp80_2041_a)
  exact ⟨Nat.le_of_lt_succ h, hb, hc, hd⟩

private def treep80_2031_c : ProductTree.Branch :=
  (.cut 7 ⟨673417,710849,0,0⟩
    (.cut 3 ⟨494545,391918,0,853907⟩
      (.cut 20 ⟨0,890214,0,835254⟩
        (.tip 1 [])
        (.cut 58 ⟨0,874169,0,901392⟩
          (.tip 1 [])
          (.tip 1 [(68,5)])
          (.tip 1 [])
          (.tip 1 [(68,47)]))
        (.tip 1 [])
        (.tip 1 [(68,53)]))
      (.tip 1 [(68,5)])
      (.tip 1 [])
      (.cut 45 ⟨537427,836146,0,754374⟩
        (.cut 59 ⟨0,924835,0,823133⟩
          (.tip 1 [])
          (.tip 1 [(68,59)])
          (.tip 1 [])
          (.cut 60 ⟨0,958118,0,727642⟩
            (.tip 1 [])
            (.cut 59 ⟨0,924835,0,823132⟩
              (.tip 1 [])
              (.tip 1 [(68,59)])
              (.tip 1 [])
              (.cut 59 ⟨0,924835,0,823131⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(68,60)])))
            (.tip 1 [])
            (.tip 1 [(68,53)])))
        (.cut 46 ⟨592511,469553,0,798928⟩
          (.tip 1 [(68,2)])
          (.tip 1 [(68,41)])
          (.tip 1 [])
          (.tip 1 [(68,41)]))
        (.tip 1 [])
        (.cut 8 ⟨569605,932531,0,0⟩
          (.tip 1 [(68,53)])
          (.cut 54 ⟨629174,888288,0,0⟩
            (.tip 1 [(68,54)])
            (.tip 1 [(68,21)])
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 [])
          (.tip 1 []))))
    (.cut 29 ⟨725721,0,0,702011⟩
      (.cut 2 ⟨541586,429196,0,827965⟩
        (.tip 1 [(68,5)])
        (.tip 1 [(68,5)])
        (.tip 1 [])
        (.tip 1 [(68,41)]))
      (.tip 1 [])
      (.tip 1 [])
      (.cut 24 ⟨885455,593491,0,0⟩
        (.tip 1 [(68,50)])
        (.tip 1 [(68,43)])
        (.tip 1 [])
        (.tip 1 [])))
    (.tip 1 [])
    (.tip 1 []))

private theorem checkedp80_2031_c :
    ProductTree.inspect family ⟨68,68,68,68⟩ 167999680 ⟨999999,999999,151912,999999⟩ treep80_2031_c = true := by
  decide +kernel

theorem p80_2031_c_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 167999680 ≤ Quad.dot ⟨68,68,68,68⟩ x) :
    151913 ≤ x.c := by
  obtain ⟨ha,hb,_,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp80_2031_c)
  exact ⟨ha, hb, Nat.le_of_lt_succ h, hd⟩

private def treep80_2031_a : ProductTree.Branch :=
  (.cut 34 ⟨0,0,632300,749367⟩
    (.tip 1 [])
    (.tip 1 [])
    (.cut 20 ⟨0,890214,0,835254⟩
      (.tip 1 [])
      (.cut 56 ⟨0,0,424946,923369⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(68,35)])
        (.cut 32 ⟨0,827436,539416,0⟩
          (.tip 1 [])
          (.cut 51 ⟨0,801142,585606,0⟩
            (.tip 1 [])
            (.cut 34 ⟨0,0,617177,764490⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 30 ⟨0,799727,609433,0⟩
                (.tip 1 [])
                (.cut 30 ⟨0,799726,609433,0⟩
                  (.tip 1 [])
                  (.cut 34 ⟨0,0,617176,764490⟩
                    (.tip 1 [])
                    (.tip 1 [])
                    (.cut 34 ⟨0,0,617175,764490⟩
                      (.tip 1 [])
                      (.tip 1 [])
                      (.tip 1 [(68,56)])
                      (.tip 1 []))
                    (.tip 1 [(68,34)]))
                  (.tip 1 [(68,56)])
                  (.tip 1 []))
                (.tip 1 [(68,30)])
                (.tip 1 []))
              (.tip 1 [(68,34)]))
            (.tip 1 [(68,40)])
            (.tip 1 []))
          (.cut 33 ⟨0,863820,509789,0⟩
            (.tip 1 [])
            (.tip 1 [(68,32)])
            (.tip 1 [(68,33)])
            (.tip 1 []))
          (.tip 1 [])))
      (.tip 1 [])
      (.cut 33 ⟨0,867327,506283,0⟩
        (.tip 1 [])
        (.tip 1 [(68,34)])
        (.tip 1 [(68,53)])
        (.tip 1 [])))
    (.cut 15 ⟨0,748770,627337,0⟩
      (.tip 1 [])
      (.cut 16 ⟨0,673996,757182,0⟩
        (.tip 1 [])
        (.cut 39 ⟨0,578714,914909,0⟩
          (.tip 1 [])
          (.tip 1 [(68,39)])
          (.tip 1 [(68,19)])
          (.tip 1 []))
        (.tip 1 [(68,16)])
        (.tip 1 []))
      (.cut 33 ⟨0,867327,506282,0⟩
        (.tip 1 [])
        (.tip 1 [(68,30)])
        (.tip 1 [(68,53)])
        (.tip 1 []))
      (.tip 1 [])))

private theorem checkedp80_2031_a :
    ProductTree.inspect family ⟨68,68,68,68⟩ 167999680 ⟨130320,999999,999999,999999⟩ treep80_2031_a = true := by
  decide +kernel

theorem p80_2031_a_mono {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩)
    {x : Quad} (hx : x.LE (levels n))
    (hl : 167999680 ≤ Quad.dot ⟨68,68,68,68⟩ x) :
    130321 ≤ x.a := by
  obtain ⟨_,hb,hc,hd⟩ := max_sublevels hn hx
  apply le_of_not_gt
  intro h
  refine (not_lt_of_ge hl) (ProductTree.sound (valid_sublevels hn hx) ?_ checkedp80_2031_a)
  exact ⟨Nat.le_of_lt_succ h, hb, hc, hd⟩

end Erdos699.Peaks.Eight.ReverseSeven
