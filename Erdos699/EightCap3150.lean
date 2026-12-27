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
public import Erdos699.EightCuts237Fifth
public import Erdos699.EightStrongerWest
public import Erdos699.EightCuts237Sixth
public import Erdos699.EightStrongerEast

/-!
# Weighted upper bound for the assignment 3, 1, 5, 0 at the primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.For3150
open Nine LastSix

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def success (B : Box) (ax atot cx ctot h : Cut) : Bool :=
  let H := min 1878018 (min (B.u+B.v) (h.pair B))
  let TA := min 2425000 (min (H+ax.cap B) (atot.total B))
  let TC := min 2372000 (min (H+cx.cap B) (ctot.total B))
  let S := min 2928084 (min (TA+cx.cap B) (TC+ax.cap B))
  decide (h.k ≤ min B.l h.b + min B.r h.d ∨ 50*S+23*TA+18*H+11*B.v ≤ 233999000)

def Result (w : Quad) : Prop :=
  73*w.a + 91*w.b + 50*w.c + 102*w.d ≤ 233999000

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
  have hsum : 50*S+23*TA+18*H+11*B.v ≤ 233999000 := hv'
  have hb := hi.2.2.2
  clear * - hu hua hus hsum hb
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
  (.right 500000
    (.left 500000 (.tip 999 999 999 999 999)
      (.left 750000 (.tip 999 999 999 999 999) (.tip 1 1 8 8 999)))
    (.left 500000
      (.right 750000 (.tip 999 999 999 999 999)
        (.right 875000 (.tip 29 29 28 28 999) (.tip 19 19 25 25 999)))
      (.right 750000
        (.left 750000
          (.left 625000
            (.right 625000 (.tip 999 999 999 999 999) (.tip 47 47 29 29 999))
            (.left 687500
              (.right 625000 (.tip 22 22 19 19 999)
                (.right 687500 (.tip 22 22 19 19 999) (.tip 29 29 19 19 999)))
              (.left 718750
                (.right 625000 (.tip 15 15 32 32 999)
                  (.right 687500 (.tip 15 15 32 32 999) (.tip 29 29 32 32 999))) (.tip 1 1 31 31 999))))
          (.left 875000
            (.left 812500 (.tip 1 1 8 8 999)
              (.left 843750 (.tip 1 1 58 58 999) (.tip 16 16 35 3 999)))
            (.left 937500 (.tip 31 31 42 42 999) (.tip 18 999 56 999 11))))
        (.left 750000
          (.right 875000
            (.left 625000
              (.right 812500 (.tip 29 29 28 28 999) (.tip 29 29 82 82 999))
              (.right 812500
                (.right 781250
                  (.right 765625 (.tip 29 29 28 28 999) (.tip 29 29 21 21 999))
                  (.right 796875 (.tip 29 29 21 21 999) (.tip 29 29 0 0 999)))
                (.left 687500 (.tip 29 29 82 82 999)
                  (.left 718750
                    (.right 843750 (.tip 29 29 82 82 999)
                      (.right 859375 (.tip 32 32 6 6 999) (.tip 19 19 69 69 999)))
                    (.right 843750 (.tip 1 1 82 82 999)
                      (.right 859375 (.tip 1 1 6 6 999) (.tip 1 1 69 69 999)))))))
            (.right 937500
              (.right 906250
                (.right 890625
                  (.left 625000 (.tip 19 19 25 25 999)
                    (.left 687500 (.tip 19 19 25 25 999)
                      (.left 718750
                        (.right 882813
                          (.right 878907 (.tip 19 19 25 25 999) (.tip 19 19 24 24 999))
                          (.right 886719
                            (.right 884766 (.tip 19 19 24 24 999) (.tip 23 23 55 55 999)) (.tip 23 23 55 55 999)))
                        (.right 882813
                          (.right 878907 (.tip 1 1 25 25 999) (.tip 1 1 24 24 999))
                          (.right 886719
                            (.right 884766
                              (.left 734375 (.tip 1 1 24 24 999)
                                (.right 883790 (.tip 1 1 24 24 999) (.tip 23 23 24 24 999))) (.tip 23 23 55 55 999)) (.tip 23 23 55 55 999)))))) (.tip 23 23 78 78 999)) (.tip 23 23 70 70 999))
              (.right 968750 (.tip 23 23 72 72 999) (.tip 20 20 71 71 999))))
          (.right 875000
            (.left 875000
              (.right 812500
                (.left 812500
                  (.right 781250
                    (.right 765625
                      (.right 757813 (.tip 1 1 8 8 999) (.tip 1 1 21 21 999)) (.tip 1 1 21 21 999))
                    (.right 796875
                      (.right 789063
                        (.left 781250 (.tip 1 1 21 21 999)
                          (.left 796875 (.tip 1 1 21 21 999)
                            (.left 804688 (.tip 1 1 21 21 999) (.tip 1 1 62 62 999)))) (.tip 1 1 0 0 999))
                      (.left 781250 (.tip 1 1 0 0 999)
                        (.left 796875
                          (.left 789063 (.tip 1 1 0 0 999)
                            (.right 804688 (.tip 1 1 0 0 999)
                              (.left 792969 (.tip 1 1 0 0 999)
                                (.right 808594 (.tip 1 1 0 0 999)
                                  (.right 810547 (.tip 1 1 0 0 999) (.tip 1 1 15 15 999))))))
                          (.left 804688
                            (.right 804688 (.tip 1 1 0 0 999)
                              (.left 800782
                                (.left 798829
                                  (.right 808594 (.tip 1 1 0 0 999)
                                    (.right 810547
                                      (.right 809571 (.tip 1 1 0 0 999) (.tip 1 1 36 36 999)) (.tip 1 1 15 15 999)))
                                  (.right 808594 (.tip 1 1 79 79 999)
                                    (.right 810547 (.tip 1 1 79 79 999)
                                      (.right 811524 (.tip 1 1 79 79 999) (.tip 1 1 82 82 999)))))
                                (.right 808594 (.tip 1 1 79 79 999)
                                  (.left 802735
                                    (.left 801759
                                      (.left 801271
                                        (.right 810547 (.tip 1 1 79 79 999)
                                          (.right 811524 (.tip 1 1 79 79 999) (.tip 1 1 82 82 999)))
                                        (.right 810547 (.tip 1 1 62 62 999)
                                          (.right 811524 (.tip 1 1 62 62 999) (.tip 1 1 82 82 999))))
                                      (.right 810547 (.tip 1 1 62 62 999)
                                        (.right 811524 (.tip 1 1 62 62 999) (.tip 189 189 82 82 999))))
                                    (.right 810547
                                      (.left 803712 (.tip 1 1 62 62 999) (.tip 181 181 62 62 999)) (.tip 189 189 62 62 999))))))
                            (.right 804688
                              (.left 808594 (.tip 1 1 62 62 999) (.tip 1 1 58 58 999))
                              (.right 808594
                                (.left 808594
                                  (.right 806641
                                    (.left 806641 (.tip 1 1 62 62 999)
                                      (.left 807618 (.tip 1 1 62 62 999) (.tip 209 208 58 58 999)))
                                    (.right 807618
                                      (.left 806641 (.tip 1 1 62 62 999)
                                        (.left 807618
                                          (.left 807130 (.tip 1 1 62 62 999) (.tip 209 209 62 62 999)) (.tip 209 208 58 58 999))) (.tip 181 181 62 62 999))) (.tip 209 207 58 58 999)) (.tip 181 180 62 62 999))))))))
                  (.left 843750
                    (.left 828125
                      (.right 781250 (.tip 1 1 58 58 999)
                        (.left 820313
                          (.right 796875 (.tip 1 1 58 58 999)
                            (.right 804688
                              (.right 800782
                                (.left 816407 (.tip 1 1 58 58 999) (.tip 168 167 58 58 999)) (.tip 148 147 58 58 999)) (.tip 209 207 58 58 999)))
                          (.right 796875 (.tip 1 1 51 51 999) (.tip 168 167 51 51 999))))
                      (.right 781250 (.tip 1 16 53 53 999)
                        (.right 796875 (.tip 1 16 53 53 999) (.tip 168 167 53 53 999))))
                    (.right 781250
                      (.left 859375 (.tip 16 16 35 3 999) (.tip 9 9 44 44 999))
                      (.right 796875
                        (.left 859375
                          (.left 851563 (.tip 16 16 35 3 999) (.tip 16 16 52 52 999))
                          (.left 867188 (.tip 9 9 44 44 999) (.tip 17 17 43 43 999)))
                        (.left 859375
                          (.left 851563 (.tip 168 167 35 3 999) (.tip 168 167 52 52 999)) (.tip 119 119 44 44 999))))))
                (.left 812500
                  (.right 843750
                    (.left 781250
                      (.right 828125 (.tip 1 1 82 82 999)
                        (.right 835938
                          (.right 832032 (.tip 1 1 73 73 999) (.tip 1 1 81 81 999))
                          (.left 765625 (.tip 1 1 81 81 999)
                            (.left 773438
                              (.left 769532 (.tip 1 1 81 81 999)
                                (.right 839844 (.tip 1 1 81 81 999)
                                  (.right 841797 (.tip 1 1 81 81 999) (.tip 1 1 6 6 999))))
                              (.right 839844
                                (.left 777344
                                  (.left 775391 (.tip 1 1 81 81 999)
                                    (.right 837891 (.tip 1 1 81 81 999)
                                      (.left 776368 (.tip 1 1 81 81 999)
                                        (.right 838868 (.tip 1 1 81 81 999)
                                          (.left 776856 (.tip 1 1 81 81 999) (.tip 247 247 81 81 999))))))
                                  (.left 779297
                                    (.right 837891 (.tip 1 1 81 81 999)
                                      (.right 838868
                                        (.left 778321
                                          (.left 777833 (.tip 1 1 81 81 999) (.tip 247 247 81 81 999)) (.tip 247 247 81 81 999)) (.tip 247 246 81 81 999))) (.tip 280 280 81 81 999)))
                                (.left 777344
                                  (.right 841797
                                    (.left 775391
                                      (.right 840821 (.tip 1 1 81 81 999)
                                        (.left 774415 (.tip 1 1 81 6 999) (.tip 257 256 81 6 999)))
                                      (.right 840821
                                        (.right 840333
                                          (.left 776368 (.tip 1 1 81 81 999)
                                            (.left 776856
                                              (.left 776612
                                                (.left 776490 (.tip 1 1 81 81 999) (.tip 246 246 81 81 999)) (.tip 246 246 81 81 999)) (.tip 247 247 81 81 999))) (.tip 256 256 81 81 999)) (.tip 257 256 81 6 999))) (.tip 257 256 6 6 999)) (.tip 247 246 81 81 999)))))))
                      (.right 828125
                        (.left 796875
                          (.right 820313
                            (.left 789063 (.tip 1 1 82 82 999)
                              (.right 816407 (.tip 1 1 82 82 999)
                                (.right 818360
                                  (.right 817384 (.tip 1 1 82 82 999) (.tip 1 1 74 74 999))
                                  (.left 792969 (.tip 1 1 74 74 999)
                                    (.left 794922 (.tip 1 1 74 74 999)
                                      (.right 819337
                                        (.left 795899 (.tip 1 1 74 74 999) (.tip 262 262 74 74 999)) (.tip 278 278 74 74 999)))))))
                            (.left 789063
                              (.right 824219 (.tip 1 1 74 74 999)
                                (.left 785157 (.tip 1 1 73 73 999)
                                  (.left 787110 (.tip 1 1 73 73 999)
                                    (.right 826172 (.tip 1 1 73 73 999)
                                      (.right 827149
                                        (.left 788087 (.tip 1 1 73 73 999)
                                          (.right 826661 (.tip 1 1 73 73 999)
                                            (.right 826905
                                              (.left 788575 (.tip 1 1 73 73 999)
                                                (.left 788819 (.tip 1 1 73 73 999) (.tip 265 265 73 73 999))) (.tip 245 245 73 73 999))))
                                        (.left 788087
                                          (.right 827637
                                            (.left 787599 (.tip 1 1 73 73 999)
                                              (.left 787843 (.tip 1 1 73 73 999) (.tip 245 245 73 73 999)))
                                            (.right 827881
                                              (.left 787599 (.tip 1 1 73 73 999)
                                                (.left 787843
                                                  (.left 787721 (.tip 1 1 73 73 999)
                                                    (.right 827759 (.tip 1 1 73 73 999)
                                                      (.left 787782 (.tip 1 1 73 73 999) (.tip 244 244 73 73 999)))) (.tip 245 245 73 73 999))) (.tip 204 204 73 73 999))) (.tip 245 245 73 73 999)))))))
                              (.right 824219
                                (.left 792969
                                  (.right 822266 (.tip 1 1 74 74 999)
                                    (.left 791016 (.tip 1 1 73 73 999)
                                      (.right 823243 (.tip 1 1 73 73 999)
                                        (.left 791993
                                          (.left 791505 (.tip 1 1 73 73 999)
                                            (.right 823731 (.tip 1 1 73 73 999) (.tip 182 182 73 73 999))) (.tip 240 239 73 73 999)))))
                                  (.right 822266
                                    (.left 794922
                                      (.right 821290
                                        (.left 793946 (.tip 1 1 74 74 999) (.tip 278 278 74 74 999)) (.tip 278 278 73 73 999)) (.tip 278 278 74 74 999)) (.tip 240 239 73 73 999)))
                                (.left 792969
                                  (.right 826172
                                    (.left 791016
                                      (.right 825196
                                        (.left 790040 (.tip 1 1 73 73 999)
                                          (.right 824708 (.tip 1 1 73 73 999)
                                            (.left 790528 (.tip 1 1 73 73 999) (.tip 182 182 73 73 999))))
                                        (.left 790040
                                          (.left 789552 (.tip 1 1 73 73 999)
                                            (.right 825684 (.tip 1 1 73 73 999)
                                              (.right 825928
                                                (.left 789796 (.tip 1 1 73 73 999) (.tip 265 265 73 73 999)) (.tip 266 266 73 73 999))))
                                          (.right 825684
                                            (.left 790528
                                              (.right 825440 (.tip 1 1 73 73 999)
                                                (.left 790284
                                                  (.left 790162 (.tip 1 1 73 73 999)
                                                    (.right 825562 (.tip 1 1 73 73 999) (.tip 264 264 73 73 999)))
                                                  (.right 825562
                                                    (.left 790406
                                                      (.left 790345 (.tip 1 1 73 73 999) (.tip 182 182 73 73 999)) (.tip 182 182 73 73 999)) (.tip 264 264 73 73 999)))) (.tip 182 182 73 73 999)) (.tip 265 265 73 73 999)))) (.tip 182 182 73 73 999)) (.tip 266 266 73 73 999)) (.tip 182 182 73 73 999)))))
                          (.right 820313
                            (.left 804688
                              (.right 816407
                                (.left 800782
                                  (.right 814454 (.tip 1 1 82 82 999)
                                    (.left 798829
                                      (.left 797852 (.tip 1 1 82 82 999)
                                        (.right 815431 (.tip 1 1 82 82 999)
                                          (.left 798341 (.tip 1 1 82 82 999) (.tip 205 205 82 82 999)))) (.tip 206 206 82 82 999))) (.tip 189 189 82 82 999)) (.tip 263 263 82 82 999)) (.tip 189 189 82 82 999)) (.tip 278 278 74 74 999)))
                        (.left 796875
                          (.right 835938
                            (.left 789063
                              (.right 832032
                                (.right 830079
                                  (.left 785157 (.tip 1 1 73 73 999)
                                    (.left 787110
                                      (.right 829102
                                        (.right 828614
                                          (.right 828370 (.tip 1 1 73 73 999) (.tip 1 1 81 81 999)) (.tip 1 1 81 81 999)) (.tip 1 1 81 81 999)) (.tip 204 204 73 73 999)))
                                  (.left 785157 (.tip 1 1 81 81 999)
                                    (.left 787110
                                      (.left 786134
                                        (.right 831056 (.tip 1 1 81 81 999)
                                          (.left 785646 (.tip 1 1 81 81 999) (.tip 260 260 81 81 999))) (.tip 261 259 81 81 999)) (.tip 260 258 81 81 999))))
                                (.left 785157
                                  (.left 783204
                                    (.right 833985 (.tip 1 1 81 81 999)
                                      (.right 834962
                                        (.left 782227 (.tip 1 1 81 81 999) (.tip 287 287 81 81 999)) (.tip 281 280 81 81 999))) (.tip 288 288 81 81 999)) (.tip 288 287 81 81 999))) (.tip 204 204 73 73 999)) (.tip 280 279 81 81 999))
                          (.right 835938 (.tip 204 204 73 73 999) (.tip 280 279 81 81 999)))))
                    (.right 859375
                      (.left 781250
                        (.right 851563
                          (.left 765625 (.tip 1 1 6 6 999)
                            (.left 773438
                              (.right 847657
                                (.left 769532 (.tip 1 1 6 6 999)
                                  (.right 845704
                                    (.left 771485 (.tip 1 1 6 6 999) (.tip 249 248 6 6 999)) (.tip 249 248 6 6 999))) (.tip 251 251 6 6 999)) (.tip 249 248 6 6 999)))
                          (.left 765625
                            (.right 855469 (.tip 1 1 11 11 999) (.tip 1 1 80 80 999)) (.tip 251 250 11 11 999))) (.tip 249 28 6 6 999)) (.tip 184 184 69 69 999)))
                  (.left 843750
                    (.right 843750
                      (.left 828125
                        (.left 820313
                          (.right 828125
                            (.right 820313 (.tip 189 189 58 58 999) (.tip 278 26 74 74 999))
                            (.right 835938
                              (.right 832032 (.tip 204 204 73 73 999) (.tip 288 287 81 81 999))
                              (.right 839844 (.tip 280 279 81 81 999)
                                (.right 841797 (.tip 246 246 81 81 999) (.tip 256 256 6 6 999)))))
                          (.right 828125 (.tip 189 189 51 51 999)
                            (.right 835938 (.tip 204 7 51 51 999)
                              (.right 839844 (.tip 280 279 51 51 999) (.tip 154 153 51 51 999)))))
                        (.left 835938
                          (.left 832032 (.tip 189 0 53 53 999)
                            (.left 833985 (.tip 189 0 53 53 999) (.tip 189 0 50 50 999)))
                          (.right 828125
                            (.right 820313 (.tip 189 189 50 50 999) (.tip 278 26 50 50 999))
                            (.right 835938
                              (.right 832032 (.tip 204 204 50 50 999) (.tip 288 3 50 50 999)) (.tip 280 3 50 50 999)))))
                      (.right 859375
                        (.left 828125
                          (.left 820313
                            (.right 851563
                              (.left 816407 (.tip 249 248 6 6 999) (.tip 154 153 6 6 999))
                              (.right 855469 (.tip 250 250 11 11 999) (.tip 250 28 80 80 999)))
                            (.right 851563 (.tip 153 151 51 51 999)
                              (.right 855469
                                (.left 824219 (.tip 153 152 51 51 999)
                                  (.right 853516
                                    (.left 826172 (.tip 152 151 51 51 999)
                                      (.left 827149 (.tip 151 151 51 51 999)
                                        (.left 827637 (.tip 151 151 51 51 999) (.tip 151 151 53 53 999))))
                                    (.right 854493
                                      (.right 854005
                                        (.right 853761
                                          (.left 826172 (.tip 152 151 51 51 999)
                                            (.right 853639
                                              (.left 827149 (.tip 151 151 51 51 999)
                                                (.left 827637 (.tip 151 151 51 51 999) (.tip 151 151 53 53 999))) (.tip 151 151 80 80 999))) (.tip 152 151 80 80 999)) (.tip 152 151 80 80 999)) (.tip 152 151 80 80 999))))
                                (.left 824219 (.tip 153 152 80 80 999)
                                  (.left 826172 (.tip 152 151 80 80 999)
                                    (.left 827149
                                      (.left 826661 (.tip 151 151 80 80 999) (.tip 151 151 80 80 999))
                                      (.left 827637
                                        (.right 857422 (.tip 151 151 80 80 999)
                                          (.right 858399 (.tip 151 151 80 80 999) (.tip 151 183 69 69 999))) (.tip 151 151 53 53 999))))))))
                          (.left 835938 (.tip 153 149 53 53 999)
                            (.right 851563
                              (.right 847657 (.tip 153 3 50 50 999)
                                (.left 839844 (.tip 152 151 50 50 999) (.tip 202 202 50 50 999)))
                              (.left 839844
                                (.right 855469 (.tip 151 150 50 50 999)
                                  (.left 837891 (.tip 150 149 50 50 999)
                                    (.right 857422
                                      (.left 838868 (.tip 150 150 50 50 999) (.tip 200 200 50 50 999)) (.tip 35 35 50 50 999)))) (.tip 202 202 50 50 999)))))
                        (.left 828125
                          (.right 867188
                            (.right 863282 (.tip 184 243 69 69 999) (.tip 243 183 69 69 999))
                            (.right 871094
                              (.left 820313 (.tip 183 242 69 69 999)
                                (.left 824219 (.tip 183 242 69 69 999)
                                  (.right 869141
                                    (.left 826172 (.tip 183 183 69 69 999)
                                      (.left 827149 (.tip 183 183 69 69 999)
                                        (.right 868165
                                          (.left 827637 (.tip 183 183 69 69 999) (.tip 183 183 53 53 999)) (.tip 35 35 69 69 999)))) (.tip 238 238 69 69 999))))
                              (.left 820313 (.tip 242 241 25 25 999)
                                (.left 824219 (.tip 242 241 25 25 999) (.tip 238 237 25 25 999)))))
                          (.left 835938
                            (.right 867188
                              (.left 832032
                                (.left 830079 (.tip 184 183 53 53 999)
                                  (.right 863282 (.tip 184 243 53 53 999)
                                    (.right 865235 (.tip 243 183 53 53 999) (.tip 35 35 53 53 999))))
                                (.right 863282
                                  (.left 833985 (.tip 184 243 53 53 999)
                                    (.right 861329 (.tip 184 243 50 50 999) (.tip 35 35 50 50 999))) (.tip 35 35 53 53 999))) (.tip 35 35 53 53 999)) (.tip 35 35 50 50 999)))))
                    (.right 843750
                      (.left 859375
                        (.right 828125
                          (.right 820313
                            (.left 851563 (.tip 189 189 35 3 999) (.tip 189 189 52 52 999))
                            (.left 851563 (.tip 278 26 35 3 999) (.tip 196 194 52 52 999)))
                          (.left 851563 (.tip 3 3 35 3 999)
                            (.left 855469 (.tip 195 3 52 52 999)
                              (.right 835938 (.tip 194 194 52 46 999) (.tip 159 158 52 46 999)))))
                        (.right 828125 (.tip 119 116 44 44 999) (.tip 159 158 44 44 999)))
                      (.left 859375
                        (.right 859375
                          (.left 851563 (.tip 203 201 35 3 999) (.tip 203 197 52 52 999))
                          (.left 851563
                            (.left 847657 (.tip 35 35 35 35 999) (.tip 35 35 75 75 999))
                            (.right 867188 (.tip 199 35 52 52 999) (.tip 113 113 52 52 999))))
                        (.right 859375
                          (.left 867188 (.tip 158 197 44 44 999)
                            (.left 871094 (.tip 155 197 43 43 999)
                              (.left 873047 (.tip 155 197 43 43 999) (.tip 155 197 66 66 999))))
                          (.left 867188
                            (.right 867188
                              (.left 863282 (.tip 197 35 44 44 999) (.tip 146 145 44 44 999)) (.tip 102 144 44 44 999)) (.tip 146 144 43 43 999))))))))
              (.left 937500
                (.right 812500
                  (.left 906250
                    (.left 890625
                      (.left 882813 (.tip 31 31 42 42 999) (.tip 31 31 39 39 999))
                      (.left 898438 (.tip 10 10 67 67 999) (.tip 10 10 64 64 999)))
                    (.right 781250 (.tip 10 10 64 64 999) (.tip 192 190 64 64 999)))
                  (.left 906250
                    (.right 843750
                      (.right 828125
                        (.left 890625 (.tip 116 115 42 42 999) (.tip 116 192 67 67 999))
                        (.left 890625 (.tip 159 155 42 42 999) (.tip 56 999 67 999 18)))
                      (.left 890625
                        (.right 859375
                          (.left 882813 (.tip 155 197 42 42 999) (.tip 49 48 39 39 999)) (.tip 146 142 42 42 999)) (.tip 48 5 67 999 18)))
                    (.right 843750 (.tip 4 999 64 999 19) (.tip 999 999 999 999 18))))
                (.right 812500 (.tip 18 999 56 999 11)
                  (.left 968750 (.tip 39 45 56 999 19) (.tip 999 999 999 999 3)))))
            (.right 937500
              (.left 875000
                (.left 812500
                  (.right 906250
                    (.right 890625
                      (.right 882813 (.tip 184 241 25 25 999)
                        (.right 886719 (.tip 184 241 24 24 999) (.tip 184 241 55 55 999))) (.tip 184 241 78 78 999))
                    (.right 921875 (.tip 184 241 70 70 999) (.tip 184 241 77 77 999)))
                  (.right 906250
                    (.right 890625
                      (.left 843750
                        (.left 828125
                          (.left 820313
                            (.right 882813 (.tip 241 46 25 25 999) (.tip 46 46 24 24 999))
                            (.left 824219
                              (.right 882813
                                (.right 878907
                                  (.right 876954
                                    (.left 822266 (.tip 241 46 25 25 999)
                                      (.left 823243 (.tip 241 46 25 25 999)
                                        (.right 875977
                                          (.right 875489 (.tip 241 241 25 25 999)
                                            (.left 823731 (.tip 241 241 25 25 999)
                                              (.left 823975 (.tip 241 241 25 25 999) (.tip 237 237 25 25 999))))
                                          (.right 876466
                                            (.right 876222
                                              (.left 823731 (.tip 241 241 25 25 999)
                                                (.left 823975
                                                  (.right 876100 (.tip 241 241 25 25 999) (.tip 236 236 25 25 999)) (.tip 237 237 25 25 999))) (.tip 241 241 24 24 999)) (.tip 241 46 24 24 999))))) (.tip 46 46 24 24 999)) (.tip 46 46 24 24 999))
                                (.right 886719 (.tip 46 46 24 24 999) (.tip 46 46 55 55 999))) (.tip 238 237 25 25 999)))
                          (.right 882813
                            (.left 835938 (.tip 237 236 53 53 999) (.tip 85 84 50 50 999))
                            (.right 886719 (.tip 237 234 24 24 999) (.tip 237 232 55 55 999))))
                        (.left 859375
                          (.left 851563
                            (.right 882813 (.tip 114 111 35 3 999)
                              (.left 847657
                                (.right 886719
                                  (.right 884766 (.tip 114 113 35 35 999)
                                    (.right 885743 (.tip 83 235 55 55 999) (.tip 235 234 55 55 999)))
                                  (.right 888672
                                    (.right 887696 (.tip 234 233 55 55 999)
                                      (.right 888184 (.tip 233 233 55 55 999) (.tip 233 233 55 55 999)))
                                    (.right 889649
                                      (.left 845704 (.tip 233 232 55 55 999)
                                        (.left 846681 (.tip 233 232 55 55 999) (.tip 233 232 75 75 999))) (.tip 232 232 78 78 999))))
                                (.right 886719 (.tip 113 111 75 75 999)
                                  (.left 849610
                                    (.right 888672
                                      (.left 848634 (.tip 234 233 75 75 999)
                                        (.left 849122 (.tip 112 233 75 75 999) (.tip 217 217 75 75 999)))
                                      (.right 889649
                                        (.left 848634
                                          (.left 848146 (.tip 233 232 75 75 999)
                                            (.right 889161 (.tip 233 232 75 75 999)
                                              (.right 889405 (.tip 232 232 75 75 999) (.tip 232 232 78 78 999))))
                                          (.left 849122
                                            (.left 848878
                                              (.right 889161
                                                (.left 848756
                                                  (.left 848695 (.tip 233 232 75 75 999) (.tip 214 214 75 75 999)) (.tip 214 214 75 75 999))
                                                (.right 889405
                                                  (.right 889283
                                                    (.left 848756
                                                      (.left 848695
                                                        (.right 889222 (.tip 232 232 75 75 999) (.tip 232 232 78 78 999)) (.tip 214 214 75 75 999)) (.tip 214 214 75 75 999)) (.tip 232 232 78 78 999)) (.tip 232 232 78 78 999)))
                                              (.left 849000
                                                (.left 848939
                                                  (.right 889161 (.tip 215 215 75 75 999)
                                                    (.right 889405 (.tip 215 215 75 75 999) (.tip 215 215 78 78 999))) (.tip 216 216 75 75 999)) (.tip 216 216 75 75 999))) (.tip 217 217 75 75 999))) (.tip 232 232 78 78 999)))
                                    (.right 888672 (.tip 217 214 75 75 999)
                                      (.right 889649
                                        (.left 850587
                                          (.left 850099 (.tip 217 217 75 75 999)
                                            (.right 889161 (.tip 217 216 75 75 999)
                                              (.right 889405 (.tip 217 216 75 75 999) (.tip 217 216 78 78 999))))
                                          (.right 889161 (.tip 213 212 75 75 999)
                                            (.right 889405
                                              (.right 889283
                                                (.right 889222 (.tip 213 212 75 75 999) (.tip 213 212 78 78 999)) (.tip 213 212 78 78 999)) (.tip 213 212 78 78 999)))) (.tip 217 214 78 78 999)))))))
                            (.right 882813 (.tip 217 214 52 52 999)
                              (.left 855469
                                (.right 886719 (.tip 212 210 52 52 999)
                                  (.right 888672
                                    (.left 853516 (.tip 212 106 52 52 999) (.tip 106 283 52 52 999))
                                    (.right 889649
                                      (.left 853516
                                        (.left 852540 (.tip 212 211 52 52 999) (.tip 211 106 52 52 999))
                                        (.left 854493
                                          (.left 854005
                                            (.left 853761 (.tip 106 106 52 52 999) (.tip 284 284 52 52 999)) (.tip 285 285 52 52 999)) (.tip 286 286 52 52 999))) (.tip 212 210 78 78 999))))
                                (.left 857422
                                  (.right 886719 (.tip 286 285 52 46 999)
                                    (.right 888672 (.tip 286 285 52 46 999)
                                      (.right 889649 (.tip 286 285 52 46 999) (.tip 286 285 78 78 999))))
                                  (.right 886719 (.tip 285 284 46 46 999)
                                    (.right 888672 (.tip 285 284 46 46 999)
                                      (.right 889649
                                        (.left 858399 (.tip 285 285 46 46 999) (.tip 285 284 46 46 999)) (.tip 285 284 78 78 999))))))))
                          (.right 882813
                            (.left 867188 (.tip 102 144 44 44 999) (.tip 144 97 43 43 999))
                            (.left 867188
                              (.left 863282
                                (.left 861329 (.tip 284 283 44 44 999)
                                  (.right 886719 (.tip 284 282 44 44 999)
                                    (.right 888672 (.tip 283 282 44 44 999)
                                      (.right 889649 (.tip 283 282 44 44 999) (.tip 283 282 78 78 999)))))
                                (.left 865235
                                  (.left 864259
                                    (.right 886719 (.tip 145 282 44 44 999)
                                      (.right 888672 (.tip 282 282 44 44 999)
                                        (.right 889649
                                          (.left 863771 (.tip 282 282 44 44 999) (.tip 136 136 44 44 999)) (.tip 282 282 78 78 999))))
                                    (.right 886719 (.tip 145 282 43 43 999) (.tip 138 138 43 43 999)))
                                  (.right 886719 (.tip 145 282 43 43 999) (.tip 138 136 43 43 999))))
                              (.right 886719
                                (.left 871094 (.tip 144 143 43 43 999)
                                  (.left 873047 (.tip 143 143 43 43 999) (.tip 143 97 66 66 999)))
                                (.left 871094
                                  (.left 869141 (.tip 137 134 43 43 999)
                                    (.right 888672 (.tip 137 135 43 43 999)
                                      (.right 889649
                                        (.left 870118 (.tip 135 134 43 43 999)
                                          (.right 889161 (.tip 135 135 43 43 999)
                                            (.right 889405
                                              (.right 889283 (.tip 135 134 43 43 999) (.tip 134 134 78 78 999)) (.tip 134 134 78 78 999)))) (.tip 134 134 78 78 999))))
                                  (.left 873047
                                    (.left 872071
                                      (.left 871583
                                        (.right 888672 (.tip 137 135 43 43 999)
                                          (.right 889649
                                            (.left 871339
                                              (.right 889161
                                                (.right 888917 (.tip 135 135 43 43 999) (.tip 91 91 43 43 999)) (.tip 91 91 43 43 999)) (.tip 91 91 43 43 999)) (.tip 91 91 78 78 999))) (.tip 137 134 66 66 999)) (.tip 143 134 66 66 999)) (.tip 143 134 66 66 999))))))))
                      (.left 843750 (.tip 46 46 78 78 999)
                        (.left 859375 (.tip 232 230 78 78 999) (.tip 284 97 78 78 999))))
                    (.left 843750
                      (.right 921875
                        (.left 828125 (.tip 46 46 70 70 999) (.tip 237 232 70 70 999)) (.tip 46 37 77 77 999))
                      (.right 921875
                        (.right 914063
                          (.left 859375 (.tip 232 230 70 70 999)
                            (.left 867188
                              (.left 863282 (.tip 284 282 70 70 999)
                                (.left 865235 (.tip 282 282 70 70 999) (.tip 138 136 70 70 999)))
                              (.left 871094
                                (.left 869141 (.tip 136 134 70 70 999) (.tip 91 91 70 70 999)) (.tip 91 90 70 70 999))))
                          (.left 859375 (.tip 232 230 61 61 999)
                            (.left 867188
                              (.right 917969 (.tip 284 282 61 61 999)
                                (.left 863282 (.tip 284 282 47 47 999)
                                  (.left 865235 (.tip 282 282 47 47 999) (.tip 269 269 47 47 999))))
                              (.right 917969 (.tip 136 87 61 61 999) (.tip 269 268 47 47 999)))))
                        (.right 929688
                          (.left 859375
                            (.right 925782 (.tip 232 230 77 77 999) (.tip 232 230 68 68 999))
                            (.left 867188
                              (.left 863282 (.tip 284 282 77 77 999) (.tip 269 269 77 77 999))
                              (.right 925782 (.tip 269 267 77 77 999) (.tip 269 267 68 68 999))))
                          (.left 859375
                            (.right 933594
                              (.left 851563 (.tip 37 231 68 68 999) (.tip 231 104 68 68 999)) (.tip 37 230 72 72 999))
                            (.left 867188
                              (.right 933594
                                (.left 863282 (.tip 284 282 68 68 999) (.tip 269 269 68 68 999))
                                (.left 863282 (.tip 284 282 72 72 999) (.tip 269 269 72 72 999)))
                              (.right 933594
                                (.left 871094 (.tip 269 269 68 68 999) (.tip 67 65 68 68 999)) (.tip 269 267 72 72 999)))))))))
                (.left 937500
                  (.left 906250
                    (.right 906250
                      (.left 890625
                        (.right 890625
                          (.left 882813 (.tip 143 141 42 42 999) (.tip 142 139 39 39 999))
                          (.right 898438 (.tip 91 139 78 78 999)
                            (.left 882813 (.tip 90 87 78 78 999)
                              (.right 902344 (.tip 132 130 78 78 999)
                                (.right 904297 (.tip 131 128 63 63 999) (.tip 131 128 70 999 20))))))
                        (.left 898438
                          (.right 890625 (.tip 142 139 67 999 18)
                            (.right 898438
                              (.left 894532 (.tip 54 51 67 67 999) (.tip 54 51 57 999 18))
                              (.left 894532
                                (.left 892579
                                  (.right 902344 (.tip 124 123 67 67 999) (.tip 171 999 67 999 20)) (.tip 123 999 57 999 20))
                                (.left 896485
                                  (.right 902344 (.tip 178 177 57 57 999) (.tip 176 999 57 999 20)) (.tip 178 174 64 999 20))))) (.tip 999 999 999 999 18)))
                      (.left 890625
                        (.right 921875
                          (.right 914063
                            (.left 882813
                              (.right 910157 (.tip 90 87 70 999 20)
                                (.right 912110
                                  (.right 911134
                                    (.left 878907 (.tip 90 88 70 70 999)
                                      (.right 910646 (.tip 88 999 70 999 20) (.tip 88 999 61 999 20))) (.tip 90 87 61 999 20)) (.tip 273 999 61 999 20)))
                              (.right 910157
                                (.left 886719 (.tip 131 999 70 999 20) (.tip 999 999 999 999 8)) (.tip 999 999 999 999 20)))
                            (.left 882813
                              (.right 917969
                                (.right 916016 (.tip 272 999 61 999 20) (.tip 271 999 61 999 20))
                                (.left 878907
                                  (.left 876954 (.tip 270 270 47 47 999) (.tip 127 126 47 47 999))
                                  (.left 880860
                                    (.right 919922 (.tip 126 999 47 999 20)
                                      (.left 879884 (.tip 126 126 47 47 999)
                                        (.right 920899 (.tip 126 999 47 999 20)
                                          (.right 921387 (.tip 126 999 47 999 20) (.tip 126 999 77 999 20))))) (.tip 999 999 999 999 20)))) (.tip 999 999 999 999 20)))
                          (.left 882813
                            (.right 929688
                              (.right 925782
                                (.left 878907 (.tip 270 270 77 77 999) (.tip 126 999 77 999 20))
                                (.left 878907 (.tip 270 65 68 68 999) (.tip 126 999 68 999 20)))
                              (.right 933594
                                (.right 931641
                                  (.left 878907 (.tip 66 64 68 68 999)
                                    (.right 930665 (.tip 126 999 68 999 20)
                                      (.right 931153
                                        (.right 930909 (.tip 65 999 68 999 20) (.tip 255 999 72 999 20)) (.tip 255 999 72 999 20)))) (.tip 255 999 72 999 20)) (.tip 255 999 72 999 20))) (.tip 999 999 999 999 20))) (.tip 999 999 999 999 8))) (.tip 999 999 999 999 18)) (.tip 999 999 999 999 2)))
              (.right 968750
                (.left 875000
                  (.left 812500
                    (.right 953125
                      (.left 781250 (.tip 184 241 72 72 999) (.tip 241 37 72 72 999)) (.tip 184 241 71 71 999))
                    (.right 953125
                      (.left 843750
                        (.right 945313 (.tip 46 37 72 72 999) (.tip 46 37 76 65 999))
                        (.right 945313
                          (.right 941407
                            (.left 859375
                              (.left 851563 (.tip 37 14 72 72 999)
                                (.left 855469 (.tip 14 14 72 72 999) (.tip 286 284 72 72 999)))
                              (.left 867188
                                (.left 863282
                                  (.left 861329 (.tip 284 283 72 72 999)
                                    (.left 862306
                                      (.right 939454 (.tip 283 283 72 72 999)
                                        (.right 940431 (.tip 283 283 72 72 999)
                                          (.right 940919
                                            (.right 940675
                                              (.right 940553 (.tip 283 283 72 72 999) (.tip 283 283 76 76 999)) (.tip 283 283 76 76 999)) (.tip 283 283 76 76 999)))) (.tip 267 267 72 72 999))) (.tip 269 269 72 72 999))
                                (.left 871094
                                  (.left 869141 (.tip 269 269 72 72 999) (.tip 68 67 72 72 999)) (.tip 67 65 72 72 999))))
                            (.left 859375 (.tip 37 230 76 76 999)
                              (.left 867188 (.tip 284 282 76 76 999) (.tip 269 62 76 76 999))))
                          (.left 859375 (.tip 37 36 76 65 999)
                            (.left 867188
                              (.left 863282
                                (.right 949219 (.tip 284 282 76 65 999)
                                  (.right 951172 (.tip 284 282 65 65 999) (.tip 225 224 65 65 999)))
                                (.right 949219 (.tip 269 269 76 65 999)
                                  (.right 951172 (.tip 269 269 65 65 999) (.tip 225 224 65 65 999))))
                              (.left 871094
                                (.left 869141
                                  (.left 868165
                                    (.right 949219 (.tip 269 269 76 65 999)
                                      (.right 951172 (.tip 269 269 65 65 999) (.tip 225 224 65 65 999))) (.tip 65 65 76 65 999)) (.tip 68 67 76 65 999))
                                (.left 873047 (.tip 67 66 76 65 999) (.tip 255 255 76 65 999)))))))
                      (.left 843750 (.tip 46 37 71 71 999)
                        (.left 859375
                          (.right 960938 (.tip 37 36 71 71 999) (.tip 229 228 71 71 999))
                          (.right 960938 (.tip 224 165 71 71 999) (.tip 166 163 71 71 999))))))
                  (.left 937500
                    (.left 906250
                      (.left 890625
                        (.right 953125
                          (.left 882813
                            (.right 945313
                              (.right 941407
                                (.left 878907 (.tip 255 253 72 72 999)
                                  (.left 880860
                                    (.right 939454 (.tip 254 252 72 999 20)
                                      (.left 879884 (.tip 253 252 72 72 999) (.tip 252 999 72 999 20))) (.tip 999 999 999 999 20))) (.tip 255 252 76 999 20))
                              (.left 878907 (.tip 255 253 76 65 999)
                                (.left 880860
                                  (.right 949219 (.tip 253 252 76 999 20)
                                    (.right 951172 (.tip 253 252 65 999 20) (.tip 179 999 65 999 20))) (.tip 999 999 999 999 20)))) (.tip 999 999 999 999 20))
                          (.left 882813 (.tip 179 999 71 71 20) (.tip 999 999 999 999 7))) (.tip 999 999 999 999 0)) (.tip 999 999 999 999 0)) (.tip 999 999 999 999 0)))
                (.left 875000
                  (.left 812500
                    (.right 984375 (.tip 20 20 71 71 999) (.tip 20 20 59 59 999))
                    (.right 984375
                      (.right 976563
                        (.left 843750
                          (.left 828125 (.tip 20 46 71 71 999)
                            (.left 835938
                              (.right 972657 (.tip 237 37 71 71 999)
                                (.right 974610 (.tip 237 37 71 71 999)
                                  (.right 975587 (.tip 237 37 71 71 999) (.tip 237 37 59 59 999)))) (.tip 229 228 71 71 999)))
                          (.left 859375 (.tip 228 227 71 71 999)
                            (.left 867188
                              (.left 863282 (.tip 166 223 71 71 999)
                                (.right 972657 (.tip 223 221 71 71 999)
                                  (.left 865235 (.tip 223 222 71 71 999)
                                    (.right 974610 (.tip 222 221 71 71 999)
                                      (.right 975587 (.tip 222 221 71 71 999) (.tip 222 221 59 59 999))))))
                              (.left 871094
                                (.left 869141
                                  (.right 972657 (.tip 221 218 71 71 999)
                                    (.right 974610 (.tip 221 218 71 71 999)
                                      (.right 975587
                                        (.right 975099
                                          (.right 974855
                                            (.left 868165 (.tip 221 220 71 71 999)
                                              (.left 868653 (.tip 220 219 71 71 999) (.tip 274 274 71 71 999))) (.tip 221 218 59 59 999)) (.tip 221 218 59 59 999)) (.tip 221 218 59 59 999)))) (.tip 275 275 71 71 999)) (.tip 277 276 71 71 999))))) (.tip 20 2 59 59 999))
                      (.left 843750 (.tip 20 37 59 59 999)
                        (.left 859375 (.tip 228 226 59 59 999)
                          (.left 867188 (.tip 226 221 59 59 999)
                            (.left 871094 (.tip 221 162 59 59 999) (.tip 277 276 59 59 999)))))))
                  (.right 984375
                    (.right 976563
                      (.left 937500
                        (.left 906250
                          (.left 890625
                            (.left 882813
                              (.left 878907
                                (.right 972657 (.tip 276 274 71 999 10)
                                  (.right 974610 (.tip 276 274 71 999 10)
                                    (.right 975587
                                      (.right 975099 (.tip 276 274 71 999 10) (.tip 276 274 59 999 10)) (.tip 276 274 59 59 10))))
                                (.right 972657 (.tip 275 999 71 999 10) (.tip 999 999 999 999 4))) (.tip 999 999 999 999 7)) (.tip 999 999 999 999 0)) (.tip 999 999 999 999 0)) (.tip 999 999 999 999 0)) (.tip 276 999 59 999 999)) (.tip 276 999 59 999 999))))))))))

private theorem checked : check
    (rowsA ++ extraA ++ StrongerFirst.rows ++ StrongerSecond.rows ++ StrongerThird.rows ++ StrongerFourth.rows ++ StrongerFifth.rows ++ StrongerSixth.rows)
    (rowsC ++ extraC ++ StrongerPairs.rowsC ++ StrongerCross.rowsC ++ StrongerExtra.rowsC ++ StrongerEnd.rowsC ++ StrongerNext.rowsC ++ StrongerWest.rowsC ++ StrongerEast.rowsC)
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
    (append (append (append (append (append (append (append (validA hn hn14) (validExtraA hn hn14)) (StrongerFirst.valid hn hn9)) (StrongerSecond.valid hn hn9)) (StrongerThird.valid hn hn9)) (StrongerFourth.valid hn hn9)) (StrongerFifth.valid hn hn9)) (StrongerSixth.valid hn hn9))
    (append (append (append (append (append (append (append (append (validC hn hn14) (validExtraC hn hn14)) (StrongerPairs.validC hn hn9)) (StrongerCross.validC hn hn9)) (StrongerExtra.validC hn hn9)) (StrongerEnd.validC hn hn9)) (StrongerNext.validC hn hn9)) (StrongerWest.validC hn hn9)) (StrongerEast.validC hn hn9))
    (append (append (append (validH hn hn14) (validExtraH hn hn14)) (valid37 hn hn14)) (StrongerPairs.validH hn hn9))
    (B:=⟨0,0,1000000,1000000⟩)
    ⟨Nat.zero_le _, Nat.zero_le _, hw.point.2.1, hw.point.2.2.2⟩ checked

end Erdos699.Peaks.Eight.Grid.For3150
