module

public import Erdos699.EightEarlySixBoth
public import Erdos699.EightPair37First
public import Erdos699.EightCuts237First
public import Erdos699.EightCuts237Second
public import Erdos699.EightStrongerPairs
public import Erdos699.EightStrongerCross
public import Erdos699.EightCuts237Third
public import Erdos699.EightStrongerExtra
public import Erdos699.EightStrongerEnd
public import Erdos699.EightCuts237Fourth
public import Erdos699.EightStrongerNext

/-!
# Weighted upper bounds for 5031 and 5130 at the primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.For5130
open Nine LastSix

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def success (B : Box) (ax atot cx ctot h : Cut) : Bool :=
  let H := min 1878018 (min (B.u+B.v) (h.pair B))
  let TA := min 2425000 (min (H+ax.cap B) (atot.total B))
  let TC := min 2372000 (min (H+cx.cap B) (ctot.total B))
  let S := min 2928084 (min (TA+cx.cap B) (TC+ax.cap B))
  decide (h.k ≤ min B.l h.b + min B.r h.d ∨ 37*S+19*TC+14*H+12*max B.u B.v ≤ 181998800)

def Result (w : Quad) : Prop :=
  37*w.a + 82*w.b + 56*w.c + 70*w.d ≤ 181998800 ∧
  37*w.a + 70*w.b + 56*w.c + 82*w.d ≤ 181998800

private theorem leaf {w : Quad} {B : Box} {ax atot cx ctot h : Cut}
    (hw : Limits w) (hi : B.inside w.b w.d)
    (ha : ax.holds w.a w.b w.d) (hta : atot.holds w.a w.b w.d)
    (hc : cx.holds w.c w.b w.d) (htc : ctot.holds w.c w.b w.d)
    (hh : h.holds 0 w.b w.d) (hv : success B ax atot cx ctot h = true) :
    Result w := by
  obtain ⟨⟨ma,mb,mc,md⟩,mh,mta,mtc,ms⟩ := hw
  have ha' := (Cut.limits ha hi ma mb md).1
  have hta' := (Cut.limits hta hi ma mb md).2
  have hc' := (Cut.limits hc hi mc mb md).1
  have htc' := (Cut.limits htc hi mc mb md).2
  obtain ⟨hk,hbd⟩ := Cut.pair_bound hh hi
  simp only [success, decide_eq_true_eq] at hv
  have hv' := hv.resolve_left (not_le_of_gt hk)
  let H := min 1878018 (min (B.u+B.v) (h.pair B))
  let TA := min 2425000 (min (H+ax.cap B) (atot.total B))
  let TC := min 2372000 (min (H+cx.cap B) (ctot.total B))
  let S := min 2928084 (min (TA+cx.cap B) (TC+ax.cap B))
  have hu : w.b+w.d ≤ H :=
    le_min mh (le_min (Nat.add_le_add hi.2.2.1 hi.2.2.2) hbd)
  have hua : w.a+w.b+w.d ≤ TA := le_min mta (le_min (by omega) hta')
  have huc : w.c+w.b+w.d ≤ TC := le_min mtc (le_min (by omega) htc')
  have hus : w.sum ≤ S := le_min ms (le_min (by unfold Quad.sum; omega) (by unfold Quad.sum; omega))
  have hsum : 37*S+19*TC+14*H+12*max B.u B.v ≤ 181998800 := hv'
  have hb := hi.2.2.1.trans (le_max_left B.u B.v)
  have hd := hi.2.2.2.trans (le_max_right B.u B.v)
  clear * - hu huc hus hsum hb hd
  unfold Result
  unfold Quad.sum at hus
  constructor <;> omega

def check (A C H : List Cut) : Proof → Box → Bool
  | .tip a t c s h, B =>
    success B (fetch A a) (fetch A t) (fetch C c) (fetch C s) (fetch H h)
  | .left k p q, B => check A C H p {B with u := k} && check A C H q {B with l := k+1}
  | .right k p q, B => check A C H p {B with v := k} && check A C H q {B with r := k+1}

theorem sound {w : Quad} {A C H : List Cut} {e : Proof} {B : Box}
    (hw : Limits w) (ha : Valid A w.a w.b w.d) (hc : Valid C w.c w.b w.d)
    (hh : Valid H 0 w.b w.d) (hi : B.inside w.b w.d)
    (hv : check A C H e B = true) : Result w := by
  induction e generalizing B with
  | tip a t c s h =>
    exact leaf hw hi (valid_fetch ha a) (valid_fetch ha t) (valid_fetch hc c)
      (valid_fetch hc s) (valid_fetch hh h) hv
  | left k p q ihp ihq =>
    simp only [check, Bool.and_eq_true] at hv
    rcases le_or_gt w.b k with h|h
    · exact ihp (B:={B with u := k}) ⟨hi.1,hi.2.1,h,hi.2.2.2⟩ hv.1
    · exact ihq (B:={B with l := k+1}) ⟨h,hi.2⟩ hv.2
  | right k p q ihp ihq =>
    simp only [check, Bool.and_eq_true] at hv
    rcases le_or_gt w.d k with h|h
    · exact ihp (B:={B with v := k}) ⟨hi.1,hi.2.1,hi.2.2.1,h⟩ hv.1
    · exact ihq (B:={B with r := k+1}) ⟨hi.1,h,hi.2.2⟩ hv.2

private def extra37 : List Cut :=
  [⟨0,898713,835716,1733656⟩, ⟨0,924835,837255,1747966⟩]

private theorem valid37 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Valid extra37 0 (levels n).b (levels n).d := by
  unfold Valid extra37
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, by simp⟩⟩
  · simp only [Cut.holds, min_self, Nat.zero_add]
    exact Pair37.cut8813_min hn hn14
  · simp only [Cut.holds, min_self, Nat.zero_add]
    exact Pair37.cut9914_min hn hn14

private def proof : Proof :=
  (.left 500000
    (.right 500000 (.tip 999 999 999 999 999)
      (.right 750000 (.tip 999 999 999 999 999)
        (.right 875000 (.tip 29 29 28 28 999) (.tip 19 19 25 25 999))))
    (.right 500000
      (.left 750000 (.tip 999 999 999 999 999) (.tip 1 1 8 8 999))
      (.right 750000
        (.left 750000
          (.left 625000 (.tip 999 999 999 999 999)
            (.left 687500 (.tip 22 22 19 19 999) (.tip 15 15 32 32 999)))
          (.left 875000
            (.left 812500 (.tip 1 1 8 8 999)
              (.left 843750 (.tip 1 1 9 9 999) (.tip 16 16 35 3 999)))
            (.left 937500 (.tip 31 31 42 42 999) (.tip 18 999 20 999 11))))
        (.left 750000
          (.right 875000
            (.right 812500
              (.right 781250 (.tip 29 29 28 28 999) (.tip 29 29 21 21 999))
              (.right 843750 (.tip 29 29 15 36 999)
                (.right 859375 (.tip 32 32 6 6 999) (.tip 19 19 11 11 999))))
            (.right 937500
              (.right 906250
                (.right 890625 (.tip 19 19 25 25 999) (.tip 23 23 54 54 999)) (.tip 23 23 54 54 999)) (.tip 23 23 48 48 999)))
          (.left 875000
            (.right 875000
              (.right 812500
                (.left 812500
                  (.right 781250
                    (.right 765625
                      (.right 757813 (.tip 1 1 8 8 999) (.tip 1 1 21 21 999)) (.tip 1 1 21 21 999))
                    (.right 796875
                      (.right 789063 (.tip 1 1 21 21 999) (.tip 1 1 0 0 999)) (.tip 1 1 0 0 999)))
                  (.left 843750
                    (.left 828125
                      (.left 820313
                        (.right 781250 (.tip 1 1 9 9 999)
                          (.right 796875 (.tip 1 1 9 9 999)
                            (.right 804688 (.tip 1 1 0 0 999)
                              (.left 816407 (.tip 1 1 0 0 999) (.tip 74 73 0 0 999))))) (.tip 1 1 51 51 999)) (.tip 1 16 53 53 999))
                    (.left 859375 (.tip 16 16 35 3 999) (.tip 9 9 44 44 999))))
                (.left 812500
                  (.right 843750
                    (.left 781250 (.tip 1 1 15 36 999)
                      (.right 828125
                        (.right 820313 (.tip 1 1 15 36 999)
                          (.left 796875 (.tip 1 1 36 16 999) (.tip 44 44 36 16 999)))
                        (.left 796875
                          (.left 789063 (.tip 1 1 16 16 999)
                            (.right 835938 (.tip 1 1 16 16 999)
                              (.left 792969
                                (.right 839844 (.tip 1 1 16 16 999)
                                  (.right 841797
                                    (.right 840821 (.tip 1 1 16 16 999) (.tip 1 1 6 6 999)) (.tip 1 1 6 6 999))) (.tip 7 7 16 16 999)))) (.tip 44 26 16 16 999))))
                    (.left 781250
                      (.right 859375 (.tip 1 1 6 6 999)
                        (.left 765625 (.tip 1 1 11 11 999) (.tip 28 28 11 11 999)))
                      (.right 859375 (.tip 28 28 6 6 999) (.tip 28 13 11 11 999))))
                  (.left 843750
                    (.right 843750
                      (.left 828125
                        (.right 828125
                          (.left 820313 (.tip 74 73 15 36 999) (.tip 73 0 51 51 999))
                          (.left 820313
                            (.right 835938 (.tip 26 7 16 16 999)
                              (.left 816407 (.tip 7 0 16 16 999)
                                (.right 839844 (.tip 7 0 16 16 999)
                                  (.right 841797
                                    (.right 840821 (.tip 7 0 16 16 999) (.tip 7 0 6 6 999)) (.tip 7 0 6 6 999))))) (.tip 26 0 51 51 999))) (.tip 73 0 53 53 999))
                      (.left 828125
                        (.right 859375
                          (.left 820313
                            (.right 851563 (.tip 28 28 6 6 999) (.tip 28 28 11 11 999))
                            (.right 851563 (.tip 28 28 51 51 999) (.tip 28 28 51 11 999)))
                          (.right 867188
                            (.right 863282
                              (.right 861329
                                (.right 860352 (.tip 28 28 11 11 999) (.tip 28 28 37 37 999)) (.tip 28 28 37 37 999)) (.tip 28 28 37 37 999))
                            (.right 871094
                              (.left 820313 (.tip 28 13 37 37 999)
                                (.left 824219 (.tip 28 13 37 37 999)
                                  (.left 826172 (.tip 28 13 37 37 999)
                                    (.left 827149
                                      (.right 869141 (.tip 28 28 37 37 999)
                                        (.right 870118 (.tip 28 13 37 37 999) (.tip 13 13 25 25 999)))
                                      (.right 869141
                                        (.left 827637
                                          (.right 868165 (.tip 28 28 37 37 999) (.tip 35 35 37 37 999)) (.tip 28 28 53 53 999)) (.tip 35 35 37 37 999)))))) (.tip 13 13 25 25 999))))
                        (.right 859375 (.tip 28 3 53 53 999)
                          (.left 835938
                            (.right 867188 (.tip 28 28 53 53 999) (.tip 35 35 53 53 999)) (.tip 35 35 50 50 999)))))
                    (.right 843750
                      (.left 859375 (.tip 73 0 35 3 999)
                        (.right 828125 (.tip 73 0 44 44 999) (.tip 3 3 44 44 999)))
                      (.right 859375
                        (.left 859375
                          (.left 851563 (.tip 3 3 35 3 999) (.tip 3 3 52 52 999))
                          (.right 851563
                            (.left 867188 (.tip 3 3 44 44 999) (.tip 3 3 43 43 999)) (.tip 35 35 44 44 999)))
                        (.left 859375
                          (.left 851563 (.tip 35 35 35 3 999) (.tip 35 35 52 52 999))
                          (.left 867188 (.tip 35 35 44 44 999) (.tip 102 99 43 43 999))))))))
              (.right 937500
                (.right 906250
                  (.right 890625
                    (.left 812500
                      (.left 781250
                        (.left 765625 (.tip 1 1 25 25 999) (.tip 28 28 25 25 999))
                        (.right 882813 (.tip 28 13 25 25 999) (.tip 28 13 24 24 999)))
                      (.left 843750
                        (.left 828125
                          (.right 882813 (.tip 46 46 25 25 999) (.tip 46 46 24 24 999))
                          (.right 882813
                            (.left 835938 (.tip 85 85 53 53 999) (.tip 85 84 50 50 999))
                            (.right 886719 (.tip 85 83 24 24 999) (.tip 85 83 55 55 999))))
                        (.left 859375
                          (.left 851563
                            (.right 882813 (.tip 114 111 35 3 999)
                              (.right 886719
                                (.left 847657 (.tip 114 113 35 35 999) (.tip 113 111 45 45 999))
                                (.left 847657
                                  (.right 888672 (.tip 83 82 55 55 999)
                                    (.left 845704 (.tip 83 82 55 55 999) (.tip 82 82 55 55 999)))
                                  (.right 888672
                                    (.left 849610 (.tip 113 112 45 45 999)
                                      (.left 850587 (.tip 112 112 45 45 999) (.tip 107 107 45 45 999)))
                                    (.right 889649
                                      (.left 849610 (.tip 82 112 45 45 999)
                                        (.left 850587
                                          (.left 850099
                                            (.right 889161 (.tip 112 112 45 45 999)
                                              (.left 849855 (.tip 112 112 45 45 999)
                                                (.right 889405 (.tip 112 112 45 45 999)
                                                  (.right 889527 (.tip 112 112 45 45 999)
                                                    (.right 889588
                                                      (.right 889558
                                                        (.left 849977 (.tip 112 112 45 45 999)
                                                          (.left 850038 (.tip 112 112 45 45 999) (.tip 106 106 45 45 999))) (.tip 112 112 54 54 999)) (.tip 112 112 54 54 999)))))) (.tip 106 106 45 45 999))
                                          (.right 889161 (.tip 107 107 45 45 999)
                                            (.left 851075 (.tip 107 107 45 45 999)
                                              (.left 851319
                                                (.left 851197
                                                  (.left 851136
                                                    (.right 889405 (.tip 107 107 45 45 999)
                                                      (.right 889527 (.tip 107 107 45 45 999)
                                                        (.right 889588 (.tip 107 107 45 45 999) (.tip 107 107 54 54 999)))) (.tip 107 107 52 52 999)) (.tip 107 107 52 52 999)) (.tip 107 107 52 52 999)))))) (.tip 82 111 54 54 999))))))
                            (.right 882813 (.tip 113 110 52 52 999)
                              (.right 886719 (.tip 107 104 52 52 999)
                                (.left 855469
                                  (.left 853516 (.tip 107 106 52 52 999)
                                    (.right 888672 (.tip 106 105 52 52 999)
                                      (.right 889649 (.tip 106 105 52 52 999) (.tip 106 105 54 54 999))))
                                  (.right 888672
                                    (.left 857422 (.tip 105 105 52 46 999) (.tip 105 104 46 46 999))
                                    (.right 889649
                                      (.left 857422
                                        (.left 856446 (.tip 105 105 52 46 999) (.tip 105 105 46 46 999))
                                        (.left 858399
                                          (.left 857911 (.tip 105 105 46 46 999)
                                            (.left 858155 (.tip 105 105 46 46 999)
                                              (.right 889161 (.tip 105 104 46 46 999)
                                                (.right 889405 (.tip 105 104 46 46 999)
                                                  (.left 858277 (.tip 105 105 46 46 999)
                                                    (.right 889527 (.tip 105 104 46 46 999)
                                                      (.right 889588
                                                        (.right 889558 (.tip 105 104 46 46 999) (.tip 105 104 54 54 999)) (.tip 105 104 54 54 999))))))))
                                          (.left 858887
                                            (.left 858643
                                              (.left 858521
                                                (.left 858460
                                                  (.right 889161 (.tip 104 104 46 46 999)
                                                    (.left 858430
                                                      (.right 889405 (.tip 104 104 46 46 999)
                                                        (.left 858415
                                                          (.right 889527 (.tip 104 104 46 46 999)
                                                            (.right 889588
                                                              (.right 889558 (.tip 104 104 46 46 999) (.tip 104 104 54 54 999)) (.tip 104 104 54 54 999))) (.tip 104 104 44 44 999))) (.tip 104 104 44 44 999))) (.tip 104 104 44 44 999)) (.tip 104 104 44 44 999)) (.tip 104 104 44 44 999)) (.tip 104 104 44 44 999)))) (.tip 105 104 54 54 999)))))))
                          (.left 867188
                            (.right 882813 (.tip 102 99 44 44 999)
                              (.right 886719 (.tip 102 99 44 44 999)
                                (.left 863282
                                  (.left 861329 (.tip 104 102 44 44 999)
                                    (.right 888672 (.tip 102 103 44 44 999)
                                      (.right 889649 (.tip 102 103 44 44 999) (.tip 102 103 54 54 999))))
                                  (.left 865235
                                    (.left 864259
                                      (.right 888672 (.tip 101 100 44 44 999)
                                        (.right 889649 (.tip 103 100 44 44 999) (.tip 103 100 54 54 999))) (.tip 100 100 43 43 999)) (.tip 100 99 43 43 999)))))
                            (.right 882813 (.tip 99 97 43 43 999)
                              (.right 886719 (.tip 99 97 43 43 999)
                                (.left 871094
                                  (.left 869141 (.tip 99 98 43 43 999)
                                    (.right 888672 (.tip 98 98 43 43 999)
                                      (.right 889649
                                        (.left 870118 (.tip 98 98 43 43 999)
                                          (.right 889161 (.tip 98 98 43 43 999)
                                            (.left 870606 (.tip 98 98 43 43 999)
                                              (.left 870850 (.tip 98 98 43 43 999) (.tip 91 91 43 43 999))))) (.tip 98 98 54 54 999))))
                                  (.right 888672
                                    (.left 873047
                                      (.left 872071 (.tip 98 98 43 43 999)
                                        (.right 887696 (.tip 98 97 43 43 999)
                                          (.right 888184 (.tip 98 97 43 43 999) (.tip 91 91 43 43 999))))
                                      (.right 887696
                                        (.left 874024 (.tip 97 97 43 43 999) (.tip 97 97 42 42 999))
                                        (.left 874024 (.tip 91 91 43 43 999) (.tip 91 91 42 42 999))))
                                    (.right 889649
                                      (.left 873047
                                        (.left 872071
                                          (.right 889161
                                            (.left 871583 (.tip 98 98 43 43 999) (.tip 91 91 43 43 999)) (.tip 91 91 43 43 999)) (.tip 91 91 43 43 999))
                                        (.left 874024 (.tip 91 91 43 43 999) (.tip 91 91 42 42 999))) (.tip 91 91 54 54 999))))))))))
                    (.left 812500 (.tip 23 23 54 54 999)
                      (.left 843750 (.tip 46 46 54 54 999) (.tip 83 109 54 54 999))))
                  (.left 812500
                    (.left 781250 (.tip 23 23 54 54 999) (.tip 28 13 54 54 999))
                    (.left 843750 (.tip 46 37 54 54 999)
                      (.right 921875
                        (.left 859375 (.tip 83 78 54 54 999)
                          (.left 867188
                            (.right 914063 (.tip 104 99 54 54 999)
                              (.right 917969 (.tip 104 99 54 54 999) (.tip 104 99 47 47 999)))
                            (.right 914063 (.tip 99 87 54 54 999)
                              (.right 917969 (.tip 99 87 54 54 999) (.tip 99 87 47 47 999)))))
                        (.left 859375 (.tip 83 14 47 47 999)
                          (.right 929688 (.tip 104 97 47 47 999)
                            (.right 933594
                              (.right 931641
                                (.left 867188 (.tip 104 99 47 47 999) (.tip 99 87 47 47 999)) (.tip 104 97 48 48 999)) (.tip 104 97 48 48 999))))))))
                (.right 968750
                  (.left 812500 (.tip 23 38 48 48 999)
                    (.right 953125
                      (.right 945313
                        (.left 843750 (.tip 46 37 48 48 999) (.tip 37 108 48 48 999)) (.tip 46 36 18 18 999))
                      (.right 960938
                        (.left 843750 (.tip 46 37 18 18 999)
                          (.left 859375 (.tip 37 36 18 18 999)
                            (.left 867188 (.tip 36 36 18 18 999) (.tip 62 62 18 18 999)))) (.tip 46 2 7 7 999))))
                  (.left 812500 (.tip 20 20 7 7 999)
                    (.right 984375
                      (.right 976563
                        (.right 972657 (.tip 20 2 7 7 999) (.tip 20 2 7 7 999)) (.tip 20 2 13 13 999))
                      (.right 992188
                        (.right 988282 (.tip 20 2 13 34 999)
                          (.left 843750 (.tip 20 37 34 34 999)
                            (.right 990235
                              (.left 859375 (.tip 37 36 34 34 999)
                                (.left 867188 (.tip 36 36 34 34 999) (.tip 62 62 34 34 999)))
                              (.left 859375 (.tip 37 36 34 34 999)
                                (.left 867188 (.tip 36 36 34 34 999) (.tip 62 62 34 34 999))))))
                        (.left 843750 (.tip 20 37 34 34 999)
                          (.left 859375 (.tip 37 36 34 34 999)
                            (.left 867188
                              (.left 863282 (.tip 36 36 34 34 999)
                                (.right 996094 (.tip 36 36 34 34 999)
                                  (.left 865235 (.tip 36 36 34 34 999)
                                    (.right 998047 (.tip 36 36 34 34 999)
                                      (.left 866212 (.tip 36 36 34 34 999)
                                        (.left 866700 (.tip 36 36 34 34 999) (.tip 61 61 34 34 999)))))))
                              (.left 871094
                                (.left 869141
                                  (.left 868165 (.tip 62 62 34 34 999) (.tip 65 65 34 34 999)) (.tip 68 67 34 34 999))
                                (.left 873047 (.tip 67 66 34 34 999)
                                  (.left 874024 (.tip 66 66 34 34 999)
                                    (.right 996094 (.tip 66 65 34 34 999) (.tip 72 72 34 34 999))))))))))))))
            (.left 937500
              (.right 875000
                (.right 812500
                  (.left 906250 (.tip 31 31 42 42 999)
                    (.right 781250 (.tip 10 10 49 49 999)
                      (.right 796875 (.tip 10 10 49 49 999) (.tip 4 4 49 49 999))))
                  (.left 906250
                    (.right 843750
                      (.left 890625
                        (.right 828125 (.tip 31 0 42 42 999) (.tip 3 3 42 42 999))
                        (.left 898438
                          (.right 828125 (.tip 10 10 39 39 999) (.tip 56 999 39 999 18)) (.tip 4 4 49 999 18)))
                      (.left 890625
                        (.right 859375
                          (.left 882813 (.tip 3 3 42 42 999) (.tip 49 48 39 39 999)) (.tip 42 5 42 42 999)) (.tip 48 5 39 999 18)))
                    (.right 843750 (.tip 4 999 49 999 19) (.tip 999 999 999 999 18))))
                (.left 906250
                  (.right 937500
                    (.right 906250
                      (.right 890625
                        (.left 890625
                          (.left 882813 (.tip 98 95 42 42 999) (.tip 33 94 39 39 999))
                          (.left 898438
                            (.left 894532 (.tip 5 94 39 39 999) (.tip 5 94 49 999 18)) (.tip 999 999 999 999 18)))
                        (.left 890625 (.tip 91 89 54 999 20)
                          (.left 898438
                            (.left 894532 (.tip 54 86 54 999 20) (.tip 54 86 49 999 20)) (.tip 999 999 999 999 18))))
                      (.left 890625
                        (.right 921875
                          (.right 914063
                            (.left 882813 (.tip 90 87 54 999 20)
                              (.right 910157 (.tip 87 999 54 999 20) (.tip 999 999 999 999 20)))
                            (.left 882813
                              (.right 917969
                                (.right 916016
                                  (.left 878907 (.tip 90 88 54 54 999) (.tip 88 999 54 999 20))
                                  (.right 916993
                                    (.right 916505
                                      (.left 878907 (.tip 90 88 54 54 999)
                                        (.right 916261 (.tip 88 999 54 999 20) (.tip 88 999 47 999 20))) (.tip 90 87 47 999 20)) (.tip 90 87 47 999 20))) (.tip 90 87 47 999 20)) (.tip 999 999 999 999 20)))
                          (.left 882813
                            (.right 929688 (.tip 90 87 47 999 20)
                              (.right 933594
                                (.right 931641 (.tip 66 999 47 999 20) (.tip 65 999 48 999 20)) (.tip 65 62 48 999 20))) (.tip 999 999 999 999 20))) (.tip 999 999 999 999 8)))
                    (.left 890625
                      (.right 968750
                        (.left 882813
                          (.right 953125
                            (.right 945313 (.tip 65 62 48 999 20) (.tip 65 62 18 18 20))
                            (.right 960938
                              (.right 957032 (.tip 65 62 18 999 20)
                                (.right 958985 (.tip 65 62 18 999 20) (.tip 65 62 7 999 20))) (.tip 65 62 7 7 20))) (.tip 999 999 999 999 20))
                        (.left 882813
                          (.right 984375
                            (.right 976563 (.tip 65 999 7 7 10) (.tip 65 999 13 999 10))
                            (.left 878907
                              (.right 992188 (.tip 65 63 13 34 10)
                                (.right 996094
                                  (.left 876954 (.tip 65 64 34 34 999)
                                    (.left 877931 (.tip 64 64 34 34 999) (.tip 64 999 34 34 10))) (.tip 72 999 34 34 999))) (.tip 999 999 999 999 4))) (.tip 999 999 999 999 7))) (.tip 999 999 999 999 0))) (.tip 999 999 999 999 18)))
              (.right 875000
                (.left 968750
                  (.right 812500
                    (.left 953125 (.tip 18 18 20 20 999)
                      (.left 960938 (.tip 18 999 20 999 3) (.tip 999 999 999 999 3)))
                    (.right 843750
                      (.right 828125 (.tip 39 39 20 999 19) (.tip 999 999 999 999 19)) (.tip 999 999 999 999 18))) (.tip 999 999 999 999 3)) (.tip 999 999 999 999 2))))))))

private theorem checked : check
    (rowsA ++ extraA ++ StrongerFirst.rows ++ StrongerSecond.rows ++ StrongerThird.rows ++ StrongerFourth.rows)
    (rowsC ++ extraC ++ StrongerPairs.rowsC ++ StrongerCross.rowsC ++ StrongerExtra.rowsC ++ StrongerEnd.rowsC ++ StrongerNext.rowsC)
    (rowsH ++ extraH ++ extra37 ++ StrongerPairs.rowsH)
    proof ⟨0,0,1000000,1000000⟩ = true := by decide +kernel

private theorem append {A B : List Cut} {x b d : ℕ} (ha : Valid A x b d)
    (hb : Valid B x b d) : Valid (A ++ B) x b d := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : Result (levels n) := by
  have hw := initial hn hn14
  have hn9 := (show 9 ≤ 14 by decide).trans hn14
  exact sound hw
    (append (append (append (append (append (validA hn hn14) (validExtraA hn hn14)) (StrongerFirst.valid hn hn9)) (StrongerSecond.valid hn hn9)) (StrongerThird.valid hn hn9)) (StrongerFourth.valid hn hn9))
    (append (append (append (append (append (append (validC hn hn14) (validExtraC hn hn14)) (StrongerPairs.validC hn hn9)) (StrongerCross.validC hn hn9)) (StrongerExtra.validC hn hn9)) (StrongerEnd.validC hn hn9)) (StrongerNext.validC hn hn9))
    (append (append (append (validH hn hn14) (validExtraH hn hn14)) (valid37 hn hn14)) (StrongerPairs.validH hn hn9))
    (B:=⟨0,0,1000000,1000000⟩)
    ⟨Nat.zero_le _, Nat.zero_le _, hw.point.2.1, hw.point.2.2.2⟩ checked

end Erdos699.Peaks.Eight.Grid.For5130
