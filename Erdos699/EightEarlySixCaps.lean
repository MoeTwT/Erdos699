module

public import Erdos699.EightEarlySixBoth

/-!
# Two simultaneous weighted estimates for the positions 0, 1, 3 and 6

Split the rectangle of exponents at 3 and 7 and retain the better
of the two bounds on the sum at each leaf. The bound holds for either
assignment of 2 and 5 to the remaining two positions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.LastSix
open Nine

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def success (B : Box) (ax atot cx ctot h : Cut) : Bool :=
  let H := min 1878018 (min (B.u+B.v) (h.pair B))
  let TA := min 2425000 (min (H+ax.cap B) (atot.total B))
  let TC := min 2372000 (min (H+cx.cap B) (ctot.total B))
  let S := min 2928084 (min (TA+cx.cap B) (TC+ax.cap B))
  decide (h.k ≤ min B.l h.b + min B.r h.d ∨ 30*S+21*max TA TC+9*H ≤ 149994000)

def Result (w : Quad) : Prop :=
  51*w.a + 60*w.b + 30*w.c + 60*w.d ≤ 149994000 ∧
  30*w.a + 60*w.b + 51*w.c + 60*w.d ≤ 149994000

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
  have hsum : 30*S+21*max TA TC+9*H ≤ 149994000 := hv'
  have h1 := hua.trans (le_max_left TA TC)
  have h2 := huc.trans (le_max_right TA TC)
  clear * - hu hus hsum h1 h2
  unfold Result
  unfold Quad.sum at hus
  omega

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

private def proof : Proof :=
  (.left 500000
    (.right 500000 (.tip 99 99 99 99 99)
      (.right 750000 (.tip 99 99 99 99 99) (.tip 29 99 28 99 99)))
    (.right 500000
      (.left 750000 (.tip 99 99 99 99 99) (.tip 1 99 8 8 99))
      (.right 750000
        (.left 750000
          (.left 625000
            (.right 625000 (.tip 99 99 99 99 99) (.tip 47 99 29 99 99))
            (.left 687500 (.tip 22 99 19 99 99)
              (.left 718750 (.tip 15 99 32 99 99) (.tip 1 1 31 99 99))))
          (.left 875000
            (.left 812500 (.tip 1 99 8 8 99) (.tip 1 99 9 99 99))
            (.left 937500 (.tip 31 99 4 99 99) (.tip 18 99 20 99 11))))
        (.left 750000
          (.left 625000
            (.right 875000 (.tip 29 99 28 99 99) (.tip 19 99 25 99 99))
            (.right 875000
              (.left 687500 (.tip 29 99 28 99 99)
                (.right 812500 (.tip 29 99 28 99 99)
                  (.left 718750
                    (.right 843750 (.tip 29 99 15 36 99) (.tip 32 99 6 6 99)) (.tip 1 1 15 36 99))))
              (.right 937500
                (.right 906250
                  (.right 890625
                    (.left 687500 (.tip 19 99 25 99 99)
                      (.left 718750 (.tip 19 99 25 99 99) (.tip 1 1 25 99 99))) (.tip 23 99 24 99 99)) (.tip 23 99 2 99 99)) (.tip 23 99 17 17 99))))
          (.right 875000
            (.left 875000
              (.left 812500
                (.right 812500
                  (.right 781250 (.tip 1 99 8 8 99)
                    (.right 796875 (.tip 1 99 21 99 99) (.tip 1 99 0 99 99)))
                  (.left 781250
                    (.right 843750 (.tip 1 99 15 36 99)
                      (.right 859375 (.tip 1 99 6 6 99)
                        (.left 765625 (.tip 1 99 11 99 99) (.tip 28 28 11 99 99))))
                    (.right 843750
                      (.right 828125
                        (.right 820313 (.tip 1 99 15 36 99)
                          (.left 796875 (.tip 1 99 36 16 99) (.tip 44 44 36 16 99)))
                        (.left 796875
                          (.left 789063 (.tip 1 99 16 99 99)
                            (.right 835938 (.tip 1 99 16 99 99)
                              (.left 792969 (.tip 1 99 16 99 99) (.tip 7 7 16 99 99)))) (.tip 44 26 16 99 99))) (.tip 28 28 6 6 99))))
                (.right 812500
                  (.left 843750
                    (.left 828125
                      (.right 781250 (.tip 1 99 9 99 99)
                        (.right 796875 (.tip 1 99 9 99 99)
                          (.left 820313
                            (.right 804688 (.tip 1 99 0 99 99)
                              (.left 816407 (.tip 1 99 0 99 99)
                                (.right 808594 (.tip 1 99 0 99 99)
                                  (.right 810547 (.tip 1 99 0 99 99) (.tip 1 99 15 15 99)))))
                            (.left 824219
                              (.left 822266
                                (.left 821290
                                  (.right 804688 (.tip 1 99 0 99 99)
                                    (.left 820802
                                      (.right 808594 (.tip 1 99 0 99 99)
                                        (.right 810547 (.tip 1 99 0 99 99) (.tip 1 99 15 15 99))) (.tip 1 99 5 5 99))) (.tip 1 99 5 5 99)) (.tip 1 99 5 5 99)) (.tip 1 99 5 5 99)))))
                      (.left 835938 (.tip 1 8 5 99 99) (.tip 8 16 14 14 99)))
                    (.left 859375 (.tip 16 99 35 3 99)
                      (.left 867188 (.tip 9 9 3 99 99) (.tip 17 17 10 4 99))))
                  (.left 843750
                    (.right 843750
                      (.left 828125
                        (.right 828125
                          (.left 820313
                            (.right 820313
                              (.right 816407 (.tip 1 99 15 36 99) (.tip 26 26 36 36 99)) (.tip 44 26 36 16 99)) (.tip 0 0 15 36 99)) (.tip 26 0 16 99 99)) (.tip 0 0 5 99 99))
                      (.right 859375 (.tip 28 28 6 6 99)
                        (.right 867188 (.tip 28 28 11 99 99) (.tip 28 13 37 37 99))))
                    (.right 843750
                      (.left 859375 (.tip 0 0 35 3 99)
                        (.left 867188 (.tip 0 0 3 99 99)
                          (.right 828125 (.tip 0 0 10 4 99) (.tip 3 3 10 4 99))))
                      (.right 859375
                        (.right 851563 (.tip 3 3 35 3 99) (.tip 35 35 35 3 99)) (.tip 35 35 35 3 99))))))
              (.left 937500
                (.right 812500
                  (.left 906250
                    (.left 890625 (.tip 31 99 4 99 99) (.tip 10 99 1 1 99))
                    (.right 781250 (.tip 10 99 1 99 99)
                      (.right 796875
                        (.left 921875 (.tip 10 99 1 99 99)
                          (.left 929688
                            (.right 789063 (.tip 10 99 1 99 99)
                              (.left 925782 (.tip 10 99 1 99 99) (.tip 39 39 1 99 99))) (.tip 10 99 20 99 99))) (.tip 4 4 1 99 99))))
                  (.left 906250
                    (.right 843750
                      (.left 890625
                        (.right 828125
                          (.right 820313
                            (.right 816407
                              (.left 882813 (.tip 31 99 4 99 99)
                                (.left 886719 (.tip 31 99 4 99 99) (.tip 31 99 1 1 99)))
                              (.left 882813 (.tip 31 26 4 99 99)
                                (.left 886719 (.tip 31 26 4 99 99) (.tip 31 26 1 1 99))))
                            (.right 824219
                              (.left 882813 (.tip 44 44 4 99 99)
                                (.left 886719 (.tip 44 44 4 99 99) (.tip 44 44 1 1 99))) (.tip 3 3 4 99 99)))
                          (.left 882813 (.tip 3 3 4 99 99)
                            (.left 886719 (.tip 3 3 4 99 99) (.tip 3 3 1 1 99))))
                        (.left 898438
                          (.right 828125
                            (.right 820313 (.tip 10 99 1 1 99) (.tip 44 26 1 1 99)) (.tip 3 3 1 1 99)) (.tip 4 4 1 1 99)))
                      (.left 890625
                        (.right 859375
                          (.right 851563
                            (.right 847657
                              (.right 845704
                                (.left 882813 (.tip 3 3 4 99 99)
                                  (.left 886719 (.tip 3 3 4 99 99) (.tip 34 34 1 1 99))) (.tip 42 42 4 99 99)) (.tip 42 30 4 99 99)) (.tip 42 25 4 99 99)) (.tip 42 5 4 99 99)) (.tip 34 5 1 1 99))) (.tip 4 39 1 99 17)))
                (.right 812500 (.tip 18 99 20 99 11)
                  (.left 968750 (.tip 39 45 20 99 15) (.tip 99 99 99 99 3)))))
            (.right 937500
              (.left 875000
                (.left 812500
                  (.right 906250
                    (.left 781250
                      (.left 765625
                        (.right 890625 (.tip 1 99 25 99 99) (.tip 23 99 24 99 99)) (.tip 28 28 25 99 99)) (.tip 28 13 25 99 99))
                    (.left 781250 (.tip 23 99 2 99 99) (.tip 28 13 2 99 99)))
                  (.right 906250
                    (.left 843750 (.tip 46 46 25 99 99)
                      (.right 890625 (.tip 35 43 35 3 99)
                        (.right 898438
                          (.left 859375 (.tip 35 43 35 3 99)
                            (.left 867188 (.tip 43 12 3 99 99) (.tip 43 11 10 4 99))) (.tip 46 11 2 2 99))))
                    (.left 843750 (.tip 46 37 2 99 99)
                      (.left 859375 (.tip 46 14 2 99 99)
                        (.right 921875 (.tip 46 11 2 99 99)
                          (.right 929688
                            (.right 925782 (.tip 37 11 2 99 99)
                              (.right 927735 (.tip 37 11 33 33 99) (.tip 37 37 38 99 99)))
                            (.right 933594 (.tip 37 37 38 33 99) (.tip 37 14 33 12 99))))))))
                (.left 937500
                  (.left 906250
                    (.right 906250
                      (.left 890625
                        (.right 890625 (.tip 42 5 4 99 99)
                          (.right 898438 (.tip 42 5 4 99 99) (.tip 42 5 2 2 13))) (.tip 5 41 1 1 12))
                      (.left 890625
                        (.right 921875 (.tip 42 5 2 99 12)
                          (.right 929688
                            (.left 882813 (.tip 42 33 2 99 99) (.tip 33 99 2 99 12))
                            (.left 882813
                              (.left 878907 (.tip 42 30 38 12 99)
                                (.left 880860 (.tip 30 25 38 12 99)
                                  (.left 881837 (.tip 25 25 38 12 99)
                                    (.left 882325 (.tip 25 25 38 12 99) (.tip 25 33 38 12 99)))))
                              (.left 886719
                                (.left 884766
                                  (.left 883790
                                    (.left 883302
                                      (.right 933594 (.tip 33 33 38 33 99)
                                        (.left 883058
                                          (.right 935547 (.tip 33 33 33 33 99)
                                            (.right 936524 (.tip 33 33 33 33 99) (.tip 33 33 30 99 99)))
                                          (.right 935547 (.tip 33 33 33 33 99)
                                            (.right 936524 (.tip 33 33 33 33 99) (.tip 33 33 30 99 99)))))
                                      (.right 933594 (.tip 33 99 38 33 12)
                                        (.right 935547 (.tip 33 99 33 33 12)
                                          (.right 936524 (.tip 33 99 33 33 12) (.tip 33 99 30 99 12))))) (.tip 99 99 99 99 6)) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0))))) (.tip 99 99 99 99 8)))
                    (.right 906250
                      (.right 890625
                        (.left 921875 (.tip 5 41 1 99 99)
                          (.left 929688 (.tip 39 41 1 99 99) (.tip 39 99 20 99 16)))
                        (.left 921875
                          (.right 898438 (.tip 41 41 1 99 99) (.tip 41 41 2 2 14))
                          (.left 929688
                            (.right 898438 (.tip 41 27 1 99 99)
                              (.right 902344 (.tip 41 6 2 2 99)
                                (.right 904297 (.tip 41 6 2 99 14) (.tip 99 99 99 99 9)))) (.tip 41 40 20 99 15)))) (.tip 99 99 99 99 5))) (.tip 99 99 99 99 2)))
              (.right 968750
                (.left 875000
                  (.left 812500 (.tip 23 38 17 17 99)
                    (.right 953125 (.tip 46 36 17 17 99) (.tip 46 2 18 99 99)))
                  (.left 937500
                    (.left 906250
                      (.left 890625
                        (.right 953125
                          (.right 945313 (.tip 42 5 17 99 12) (.tip 42 5 18 99 12))
                          (.right 960938 (.tip 36 99 18 99 12)
                            (.left 882813 (.tip 36 2 7 7 10) (.tip 99 99 99 99 7)))) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0)))
                (.left 875000
                  (.left 812500 (.tip 20 99 7 7 99)
                    (.right 984375 (.tip 20 2 7 7 99)
                      (.right 992188 (.tip 20 2 13 34 99) (.tip 20 2 34 34 99))))
                  (.left 937500
                    (.left 906250
                      (.left 890625
                        (.right 984375
                          (.right 976563 (.tip 2 99 7 99 10) (.tip 2 99 13 99 10))
                          (.left 882813
                            (.left 878907
                              (.left 876954 (.tip 2 2 13 34 99) (.tip 2 99 13 34 99)) (.tip 99 99 99 99 4)) (.tip 99 99 99 99 4))) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0))))))))))

private theorem checked : check (rowsA ++ extraA) (rowsC ++ extraC) (rowsH ++ extraH)
    proof ⟨0,0,1000000,1000000⟩ = true := by decide +kernel

private theorem append {A B : List Cut} {x b d : ℕ} (ha : Valid A x b d)
    (hb : Valid B x b d) : Valid (A ++ B) x b d := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

theorem both {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : Result (levels n) := by
  have hw := initial hn hn14
  exact sound hw (append (validA hn hn14) (validExtraA hn hn14))
    (append (validC hn hn14) (validExtraC hn hn14))
    (append (validH hn hn14) (validExtraH hn hn14))
    (B:=⟨0,0,1000000,1000000⟩)
    ⟨Nat.zero_le _, Nat.zero_le _, hw.point.2.1, hw.point.2.2.2⟩ checked

end Erdos699.Peaks.Eight.Grid.LastSix
