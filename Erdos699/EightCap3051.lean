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

/-!
# Weighted upper bound for the assignment 3, 0, 5, 1 at the primes 2, 3, 5, 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.For3051
open Nine LastSix

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def success (B : Box) (ax atot cx ctot h : Cut) : Bool :=
  let H := min 1878018 (min (B.u+B.v) (h.pair B))
  let TA := min 2425000 (min (H+ax.cap B) (atot.total B))
  let TC := min 2372000 (min (H+cx.cap B) (ctot.total B))
  let S := min 2928084 (min (TA+cx.cap B) (TC+ax.cap B))
  decide (h.k ≤ min B.l h.b + min B.r h.d ∨ 38*S+19*TA+11*H+17*B.u ≤ 183999000)

def Result (w : Quad) : Prop :=
  57*w.a + 85*w.b + 38*w.c + 68*w.d ≤ 183999000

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
  have hsum : 38*S+19*TA+11*H+17*B.u ≤ 183999000 := hv'
  have hb := hi.2.2.1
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
  (.left 500000 (.tip 999 999 999 999 999)
    (.left 750000
      (.right 500000 (.tip 999 999 999 999 999)
        (.left 625000
          (.right 750000 (.tip 999 999 999 999 999)
            (.right 875000 (.tip 29 29 28 28 999) (.tip 19 19 25 25 999)))
          (.right 750000
            (.left 687500 (.tip 22 22 19 19 999)
              (.left 718750 (.tip 15 15 32 32 999) (.tip 1 1 31 31 999)))
            (.right 875000
              (.left 687500 (.tip 29 29 28 28 999)
                (.left 718750
                  (.right 812500 (.tip 29 29 28 28 999)
                    (.right 843750 (.tip 29 29 15 36 999) (.tip 32 32 6 6 999)))
                  (.right 812500 (.tip 1 1 28 28 999) (.tip 1 1 15 36 999))))
              (.right 937500
                (.right 906250
                  (.right 890625
                    (.left 687500 (.tip 19 19 25 25 999)
                      (.left 718750 (.tip 19 19 25 25 999) (.tip 1 1 25 25 999))) (.tip 23 23 54 54 999)) (.tip 23 23 63 63 999)) (.tip 23 23 48 48 999))))))
      (.right 500000 (.tip 1 1 8 8 999)
        (.left 875000
          (.right 750000
            (.left 812500 (.tip 1 1 8 8 999)
              (.left 843750 (.tip 1 1 58 58 999) (.tip 16 16 35 3 999)))
            (.left 812500
              (.right 875000
                (.right 812500
                  (.left 781250
                    (.right 781250 (.tip 1 1 8 8 999) (.tip 1 1 21 21 999))
                    (.right 781250
                      (.right 765625
                        (.right 757813
                          (.left 796875 (.tip 1 1 8 8 999)
                            (.left 804688 (.tip 1 1 8 8 999) (.tip 1 1 62 62 999))) (.tip 1 1 21 21 999))
                        (.left 796875 (.tip 1 1 21 21 999)
                          (.left 804688 (.tip 1 1 21 21 999) (.tip 1 1 62 62 999))))
                      (.right 796875
                        (.right 789063
                          (.left 796875 (.tip 1 1 21 21 999)
                            (.left 804688
                              (.left 800782 (.tip 1 1 21 21 999) (.tip 1 1 9 9 999)) (.tip 1 1 62 62 999)))
                          (.left 796875 (.tip 1 1 0 0 999)
                            (.left 804688 (.tip 1 1 0 0 999) (.tip 1 1 62 62 999))))
                        (.left 796875 (.tip 1 1 0 0 999)
                          (.left 804688
                            (.right 804688 (.tip 1 1 0 0 999)
                              (.left 800782
                                (.right 808594 (.tip 1 1 0 0 999)
                                  (.right 810547
                                    (.right 809571 (.tip 1 1 0 0 999) (.tip 1 1 36 36 999)) (.tip 1 1 15 15 999)))
                                (.left 802735
                                  (.left 801759
                                    (.left 801271
                                      (.right 808594 (.tip 1 1 0 0 999)
                                        (.right 810547
                                          (.right 809571 (.tip 1 1 0 0 999) (.tip 1 1 36 36 999)) (.tip 1 1 15 15 999))) (.tip 1 1 62 62 999)) (.tip 1 1 62 62 999))
                                  (.right 808594 (.tip 1 1 62 62 999)
                                    (.right 810547 (.tip 1 1 62 62 999) (.tip 189 189 62 62 999))))))
                            (.right 804688
                              (.left 808594 (.tip 1 1 62 62 999)
                                (.right 800782 (.tip 1 1 58 58 999)
                                  (.left 810547 (.tip 1 1 58 58 999)
                                    (.right 802735 (.tip 1 1 58 58 999)
                                      (.left 811524 (.tip 1 1 58 58 999)
                                        (.left 812012
                                          (.right 803712 (.tip 1 1 58 58 999)
                                            (.right 804200 (.tip 1 1 58 58 999) (.tip 209 209 58 58 999))) (.tip 147 147 58 58 999)))))))
                              (.left 808594
                                (.right 808594
                                  (.left 806641 (.tip 1 1 62 62 999)
                                    (.left 807618
                                      (.left 807130
                                        (.right 806641 (.tip 1 1 62 62 999)
                                          (.right 807618 (.tip 1 1 62 62 999) (.tip 181 181 62 62 999))) (.tip 209 209 62 62 999)) (.tip 209 208 58 58 999))) (.tip 181 180 62 62 999)) (.tip 209 207 58 58 999))))))))
                  (.left 781250
                    (.right 843750
                      (.right 828125 (.tip 1 1 15 36 999)
                        (.right 835938 (.tip 1 1 16 16 999) (.tip 1 1 60 60 999)))
                      (.right 859375
                        (.right 851563
                          (.left 765625 (.tip 1 1 6 6 999)
                            (.left 773438 (.tip 1 1 6 6 999)
                              (.right 847657 (.tip 1 1 6 6 999)
                                (.left 777344 (.tip 1 1 6 6 999) (.tip 28 28 6 6 999)))))
                          (.left 765625 (.tip 1 1 11 11 999)
                            (.left 773438 (.tip 1 1 11 11 999) (.tip 28 28 11 11 999)))) (.tip 184 184 11 11 999)))
                    (.right 843750
                      (.left 796875
                        (.right 828125
                          (.right 820313 (.tip 1 1 15 36 999)
                            (.left 789063 (.tip 1 1 36 16 999)
                              (.left 792969
                                (.right 824219 (.tip 1 1 36 16 999)
                                  (.left 791016 (.tip 1 1 16 16 999) (.tip 182 182 16 16 999)))
                                (.right 824219
                                  (.left 794922
                                    (.right 822266 (.tip 1 1 36 36 999)
                                      (.left 793946 (.tip 1 1 36 16 999)
                                        (.right 823243 (.tip 1 1 36 16 999)
                                          (.left 794434 (.tip 1 1 16 16 999) (.tip 44 44 16 16 999)))))
                                    (.right 822266
                                      (.left 795899 (.tip 1 1 36 36 999)
                                        (.right 821290
                                          (.right 820802 (.tip 1 1 36 36 999)
                                            (.left 796387 (.tip 1 1 36 36 999) (.tip 44 44 36 36 999))) (.tip 44 44 36 36 999))) (.tip 44 44 36 16 999))) (.tip 182 182 16 16 999)))))
                          (.left 789063
                            (.right 835938
                              (.right 832032
                                (.left 785157 (.tip 1 1 16 16 999)
                                  (.left 787110 (.tip 1 1 16 16 999) (.tip 204 204 16 16 999))) (.tip 1 1 60 60 999)) (.tip 160 160 60 60 999)) (.tip 204 204 16 16 999)))
                        (.right 828125
                          (.left 804688
                            (.right 820313
                              (.left 800782
                                (.right 816407
                                  (.left 798829 (.tip 1 1 15 36 999)
                                    (.right 814454
                                      (.right 813477 (.tip 1 1 15 15 999)
                                        (.left 799806 (.tip 1 1 15 15 999)
                                          (.right 813966 (.tip 1 1 15 15 999)
                                            (.right 814210 (.tip 1 1 15 15 999) (.tip 205 205 15 15 999))))) (.tip 206 206 15 36 999)))
                                  (.left 798829
                                    (.right 818360 (.tip 1 1 36 36 999)
                                      (.left 797852
                                        (.right 819337 (.tip 1 1 36 36 999)
                                          (.left 797364 (.tip 1 1 36 36 999)
                                            (.right 819825 (.tip 1 1 36 36 999) (.tip 44 44 36 36 999))))
                                        (.right 819337
                                          (.left 798341
                                            (.right 818849 (.tip 1 1 36 36 999)
                                              (.left 798097 (.tip 1 1 36 36 999)
                                                (.right 819093 (.tip 1 1 36 36 999) (.tip 44 44 36 36 999)))) (.tip 205 205 36 36 999)) (.tip 44 44 36 36 999)))) (.tip 206 205 36 36 999))) (.tip 189 189 15 36 999)) (.tip 44 44 36 16 999)) (.tip 189 189 62 62 999))
                          (.left 804688 (.tip 204 204 16 16 999) (.tip 204 7 16 16 999))))
                      (.right 859375 (.tip 160 28 6 6 999) (.tip 184 183 11 11 999)))))
                (.right 937500
                  (.right 906250
                    (.right 890625 (.tip 184 183 25 25 999) (.tip 184 183 54 54 999)) (.tip 184 183 63 63 999))
                  (.right 968750
                    (.left 781250 (.tip 184 183 48 48 999) (.tip 183 37 48 48 999)) (.tip 20 20 7 7 999))))
              (.right 875000
                (.right 812500
                  (.left 843750
                    (.left 828125
                      (.right 781250 (.tip 1 1 58 58 999)
                        (.left 820313
                          (.right 796875
                            (.right 789063 (.tip 1 1 58 58 999)
                              (.left 816407 (.tip 1 1 58 58 999)
                                (.right 792969 (.tip 1 1 58 58 999)
                                  (.left 818360
                                    (.right 794922 (.tip 1 1 58 58 999)
                                      (.right 795899 (.tip 1 1 58 58 999) (.tip 169 168 58 58 999)))
                                    (.right 794922
                                      (.left 819337 (.tip 1 1 58 58 999) (.tip 187 187 58 58 999)) (.tip 167 167 58 58 999))))))
                            (.right 804688
                              (.left 816407
                                (.right 800782
                                  (.left 814454 (.tip 1 1 58 58 999) (.tip 169 168 58 58 999)) (.tip 148 147 58 58 999)) (.tip 168 167 58 58 999)) (.tip 209 207 58 58 999)))
                          (.right 796875
                            (.right 789063 (.tip 1 1 51 51 999) (.tip 188 188 51 51 999)) (.tip 168 167 51 51 999))))
                      (.right 781250 (.tip 1 16 53 53 999)
                        (.right 796875
                          (.right 789063 (.tip 1 16 53 53 999) (.tip 188 185 53 53 999)) (.tip 168 167 53 53 999))))
                    (.left 859375
                      (.right 781250 (.tip 16 16 35 3 999)
                        (.right 796875
                          (.right 789063
                            (.right 785157
                              (.left 851563 (.tip 16 16 35 3 999) (.tip 16 16 52 52 999)) (.tip 185 185 35 3 999)) (.tip 188 185 35 3 999))
                          (.left 851563
                            (.right 804688 (.tip 168 167 35 3 999) (.tip 209 73 35 3 999))
                            (.right 804688
                              (.right 800782 (.tip 168 167 52 52 999) (.tip 147 147 52 52 999))
                              (.right 808594
                                (.left 855469 (.tip 209 207 52 52 999) (.tip 209 207 52 46 999))
                                (.right 810547 (.tip 181 180 52 52 999)
                                  (.left 855469 (.tip 180 189 52 52 999) (.tip 180 189 52 46 999))))))))
                      (.right 781250
                        (.left 867188 (.tip 9 9 44 44 999) (.tip 17 17 43 43 999))
                        (.right 796875
                          (.left 867188
                            (.right 789063
                              (.left 863282 (.tip 9 9 44 44 999) (.tip 9 17 44 44 999))
                              (.left 863282 (.tip 188 185 44 44 999)
                                (.left 865235 (.tip 188 185 44 44 999) (.tip 188 185 43 43 999))))
                            (.left 871094
                              (.right 789063 (.tip 17 17 43 43 999)
                                (.left 869141 (.tip 188 185 43 43 999)
                                  (.left 870118
                                    (.right 792969 (.tip 188 186 43 43 999)
                                      (.right 794922 (.tip 186 185 43 43 999) (.tip 118 118 43 43 999))) (.tip 31 31 43 43 999)))) (.tip 31 31 43 43 999))) (.tip 119 119 44 44 999)))))
                  (.left 843750
                    (.right 843750
                      (.left 828125
                        (.left 820313
                          (.right 828125
                            (.right 820313 (.tip 189 189 58 58 999) (.tip 44 26 58 58 999))
                            (.right 835938 (.tip 204 7 58 58 999) (.tip 160 160 60 60 999)))
                          (.left 824219 (.tip 189 0 51 51 999)
                            (.right 828125 (.tip 189 189 51 51 999)
                              (.right 835938 (.tip 204 7 51 51 999)
                                (.right 839844 (.tip 160 160 51 51 999) (.tip 154 153 51 51 999))))))
                        (.left 835938
                          (.left 832032 (.tip 189 0 53 53 999) (.tip 189 0 53 53 999))
                          (.left 839844
                            (.right 828125
                              (.right 820313 (.tip 189 189 50 50 999) (.tip 44 26 50 50 999))
                              (.right 835938 (.tip 204 7 50 50 999) (.tip 150 3 50 50 999)))
                            (.right 828125
                              (.right 820313 (.tip 189 189 50 50 999) (.tip 44 26 50 50 999)) (.tip 3 3 50 50 999)))))
                      (.left 828125
                        (.right 859375
                          (.left 820313
                            (.right 851563 (.tip 160 28 6 6 999) (.tip 28 28 11 11 999))
                            (.left 824219 (.tip 153 152 51 51 999)
                              (.right 851563 (.tip 153 151 51 51 999)
                                (.left 826172 (.tip 152 151 51 11 999)
                                  (.left 827149
                                    (.left 826661 (.tip 151 151 51 11 999) (.tip 151 151 51 11 999))
                                    (.left 827637
                                      (.right 855469 (.tip 151 151 51 51 999)
                                        (.right 857422 (.tip 151 151 51 11 999)
                                          (.right 858399 (.tip 151 151 11 11 999) (.tip 151 183 11 11 999)))) (.tip 151 151 53 53 999)))))))
                          (.right 867188
                            (.right 863282 (.tip 184 184 11 11 999) (.tip 184 183 37 37 999))
                            (.right 871094 (.tip 183 183 37 37 999) (.tip 183 183 25 25 999))))
                        (.right 859375
                          (.left 835938 (.tip 153 149 53 53 999)
                            (.left 839844 (.tip 153 149 50 50 999)
                              (.right 851563
                                (.right 847657 (.tip 153 3 50 50 999) (.tip 202 202 50 50 999)) (.tip 202 202 50 50 999))))
                          (.left 835938
                            (.right 867188
                              (.left 832032 (.tip 184 183 53 53 999)
                                (.right 863282 (.tip 184 184 53 53 999) (.tip 35 35 53 53 999))) (.tip 35 35 53 53 999)) (.tip 35 35 50 50 999)))))
                    (.right 843750
                      (.left 859375
                        (.right 828125
                          (.left 851563
                            (.right 820313
                              (.left 847657 (.tip 189 189 35 35 999)
                                (.right 816407 (.tip 189 189 45 45 999) (.tip 205 205 45 45 999)))
                              (.left 847657
                                (.right 824219 (.tip 44 44 35 35 999) (.tip 3 3 35 35 999)) (.tip 196 195 45 45 999)))
                            (.right 820313
                              (.left 855469
                                (.right 816407 (.tip 189 189 52 52 999) (.tip 196 196 52 52 999)) (.tip 116 116 52 46 999)) (.tip 196 194 52 52 999)))
                          (.left 851563
                            (.left 847657 (.tip 3 3 35 35 999) (.tip 196 3 45 45 999))
                            (.right 835938
                              (.left 855469 (.tip 195 194 52 52 999) (.tip 194 194 52 46 999))
                              (.left 855469
                                (.right 839844 (.tip 195 194 52 52 999) (.tip 200 200 52 52 999)) (.tip 159 158 52 46 999)))))
                        (.right 828125
                          (.left 867188
                            (.right 820313 (.tip 119 117 44 44 999) (.tip 196 194 44 44 999))
                            (.right 820313 (.tip 117 116 43 43 999)
                              (.left 871094
                                (.right 824219 (.tip 196 194 43 43 999) (.tip 194 194 43 43 999))
                                (.left 873047
                                  (.left 872071
                                    (.left 871583
                                      (.right 824219 (.tip 196 194 43 43 999)
                                        (.right 826172 (.tip 194 194 43 43 999) (.tip 158 158 43 43 999))) (.tip 196 194 66 66 999)) (.tip 196 194 66 66 999)) (.tip 196 194 66 66 999))))) (.tip 159 158 44 44 999)))
                      (.left 859375
                        (.right 859375
                          (.left 851563 (.tip 203 201 35 3 999) (.tip 203 197 52 52 999))
                          (.left 851563
                            (.right 867188 (.tip 35 35 35 3 999) (.tip 35 35 35 3 999))
                            (.right 867188 (.tip 199 35 52 52 999) (.tip 113 113 52 52 999))))
                        (.right 859375
                          (.left 867188
                            (.left 863282 (.tip 158 197 44 44 999)
                              (.left 865235 (.tip 157 197 44 44 999) (.tip 156 197 43 43 999)))
                            (.right 851563 (.tip 155 155 43 43 999)
                              (.left 871094
                                (.left 869141 (.tip 155 197 43 43 999)
                                  (.right 855469 (.tip 155 198 43 43 999)
                                    (.right 857422 (.tip 198 197 43 43 999) (.tip 146 146 43 43 999))))
                                (.left 873047
                                  (.left 872071
                                    (.left 871583
                                      (.right 855469 (.tip 155 198 43 43 999)
                                        (.right 857422
                                          (.right 856446
                                            (.right 855958 (.tip 198 198 43 43 999)
                                              (.right 856202 (.tip 198 198 43 43 999) (.tip 144 144 43 43 999))) (.tip 144 144 43 43 999)) (.tip 146 146 43 43 999))) (.tip 155 197 66 66 999)) (.tip 155 197 66 66 999)) (.tip 42 42 66 66 999)))))
                          (.left 867188
                            (.right 867188
                              (.left 863282 (.tip 197 35 44 44 999) (.tip 146 145 44 44 999)) (.tip 102 144 44 44 999)) (.tip 146 144 43 43 999)))))))
                (.right 937500
                  (.right 906250
                    (.left 843750
                      (.right 890625
                        (.left 828125 (.tip 183 46 25 25 999)
                          (.left 835938 (.tip 85 85 53 53 999) (.tip 85 83 50 50 999))) (.tip 46 46 54 54 999))
                      (.right 890625
                        (.left 859375
                          (.left 851563
                            (.left 847657 (.tip 114 82 35 35 999) (.tip 113 111 45 45 999))
                            (.right 882813 (.tip 113 110 52 52 999)
                              (.left 855469 (.tip 107 105 52 52 999)
                                (.left 857422 (.tip 105 105 52 46 999)
                                  (.left 858399 (.tip 105 104 46 46 999)
                                    (.left 858887
                                      (.right 886719 (.tip 102 104 46 46 999)
                                        (.left 858643 (.tip 104 104 46 46 999) (.tip 104 104 44 44 999))) (.tip 102 104 44 44 999)))))))
                          (.left 867188
                            (.right 882813 (.tip 102 144 44 44 999)
                              (.right 886719
                                (.left 863282 (.tip 102 101 44 44 999) (.tip 145 144 44 44 999))
                                (.left 863282
                                  (.left 861329 (.tip 104 102 44 44 999) (.tip 146 145 44 44 999))
                                  (.left 865235
                                    (.left 864259
                                      (.right 888672 (.tip 145 145 44 44 999)
                                        (.right 889649 (.tip 145 145 44 44 999) (.tip 145 145 54 54 999))) (.tip 138 138 43 43 999)) (.tip 138 136 43 43 999)))))
                            (.right 882813 (.tip 144 97 43 43 999)
                              (.right 886719
                                (.left 871094 (.tip 144 143 43 43 999)
                                  (.left 873047
                                    (.left 872071 (.tip 143 143 43 43 999) (.tip 143 143 66 66 999)) (.tip 143 97 66 66 999)))
                                (.left 871094
                                  (.left 869141 (.tip 137 134 43 43 999)
                                    (.right 888672 (.tip 137 135 43 43 999)
                                      (.right 889649 (.tip 135 134 43 43 999) (.tip 134 134 54 54 999))))
                                  (.left 873047
                                    (.left 872071
                                      (.left 871583
                                        (.right 888672 (.tip 137 135 43 43 999)
                                          (.right 889649
                                            (.left 871339
                                              (.right 889161 (.tip 135 135 43 43 999) (.tip 91 91 43 43 999)) (.tip 91 91 43 43 999)) (.tip 91 91 54 54 999))) (.tip 137 134 66 66 999)) (.tip 143 134 66 66 999)) (.tip 143 134 66 66 999)))))))
                        (.left 859375 (.tip 83 78 54 54 999) (.tip 104 97 54 54 999))))
                    (.left 843750 (.tip 46 37 63 63 999)
                      (.right 921875
                        (.right 914063
                          (.left 859375 (.tip 83 78 63 63 999)
                            (.left 867188 (.tip 104 144 63 63 999)
                              (.left 871094 (.tip 136 134 63 63 999) (.tip 91 90 63 63 999))))
                          (.left 859375 (.tip 83 78 61 61 999)
                            (.left 867188 (.tip 104 144 61 61 999)
                              (.left 871094 (.tip 136 134 61 61 999) (.tip 91 90 61 61 999)))))
                        (.right 929688
                          (.right 925782
                            (.left 859375 (.tip 83 78 47 47 999)
                              (.left 867188 (.tip 104 144 47 47 999)
                                (.left 871094 (.tip 136 134 47 47 999)
                                  (.right 923829 (.tip 91 90 47 47 999) (.tip 68 68 68 68 999)))))
                            (.left 859375 (.tip 83 78 68 68 999) (.tip 104 97 68 68 999)))
                          (.left 859375 (.tip 37 14 68 68 999)
                            (.left 867188
                              (.right 933594 (.tip 104 144 68 68 999) (.tip 104 144 48 48 999))
                              (.left 871094
                                (.right 933594 (.tip 136 134 68 68 999) (.tip 136 134 48 48 999)) (.tip 67 65 68 68 999))))))))
                  (.right 968750
                    (.right 953125
                      (.left 843750 (.tip 46 37 48 48 999)
                        (.right 945313
                          (.left 859375 (.tip 37 14 48 48 999)
                            (.left 867188
                              (.right 941407
                                (.left 863282 (.tip 104 103 48 48 999)
                                  (.left 865235 (.tip 145 145 48 48 999) (.tip 138 136 48 48 999)))
                                (.left 863282 (.tip 104 103 18 18 999) (.tip 145 144 18 18 999)))
                              (.right 941407
                                (.left 871094
                                  (.right 939454 (.tip 136 134 48 48 999) (.tip 62 62 48 48 999)) (.tip 67 65 48 48 999)) (.tip 62 62 18 18 999))))
                          (.left 859375 (.tip 37 36 65 65 999)
                            (.left 867188 (.tip 104 36 65 65 999) (.tip 62 62 65 65 999)))))
                      (.left 843750 (.tip 46 37 65 65 999)
                        (.left 859375
                          (.left 851563 (.tip 37 14 65 65 999)
                            (.right 960938 (.tip 14 36 65 65 999)
                              (.left 855469 (.tip 14 36 65 7 999) (.tip 166 166 65 7 999))))
                          (.left 867188 (.tip 166 165 65 65 999) (.tip 166 163 65 65 999)))))
                    (.right 984375
                      (.right 976563
                        (.left 843750 (.tip 20 37 7 7 999)
                          (.left 859375
                            (.left 851563 (.tip 37 14 7 7 999)
                              (.left 855469
                                (.left 853516
                                  (.right 972657 (.tip 14 36 7 7 999)
                                    (.right 974610 (.tip 14 36 7 7 999)
                                      (.right 975587 (.tip 14 36 7 7 999) (.tip 14 36 59 59 999)))) (.tip 164 164 7 7 999)) (.tip 166 166 7 7 999)))
                            (.left 867188 (.tip 166 164 7 7 999)
                              (.left 871094 (.tip 164 162 7 7 999) (.tip 162 161 7 7 999))))) (.tip 20 2 59 59 999))
                      (.left 843750 (.tip 20 37 59 59 999)
                        (.left 859375 (.tip 37 36 59 59 999) (.tip 166 161 59 59 999)))))))))
          (.right 750000
            (.left 937500
              (.left 906250 (.tip 31 31 42 42 999) (.tip 10 10 64 64 999)) (.tip 18 999 56 999 11))
            (.left 937500
              (.left 906250
                (.right 875000
                  (.right 812500
                    (.left 890625
                      (.right 781250 (.tip 31 31 42 42 999)
                        (.right 796875
                          (.left 882813 (.tip 31 31 42 42 999) (.tip 31 31 39 39 999)) (.tip 119 116 42 42 999)))
                      (.right 781250 (.tip 10 10 67 67 999)
                        (.right 796875
                          (.left 898438 (.tip 10 10 67 67 999) (.tip 193 192 64 64 999)) (.tip 192 192 67 67 999))))
                    (.right 843750
                      (.right 828125
                        (.left 890625
                          (.left 882813
                            (.left 878907 (.tip 116 115 42 42 999) (.tip 116 115 39 39 999))
                            (.right 820313 (.tip 116 115 39 39 999) (.tip 59 56 39 39 999)))
                          (.right 820313
                            (.left 898438 (.tip 116 192 67 67 999) (.tip 4 4 64 64 999)) (.tip 59 56 67 67 999)))
                        (.left 890625
                          (.left 882813 (.tip 159 155 42 42 999) (.tip 57 56 39 39 999)) (.tip 56 999 67 999 18)))
                      (.left 890625
                        (.right 859375
                          (.left 882813
                            (.right 851563 (.tip 155 155 42 42 999) (.tip 42 25 42 42 999)) (.tip 49 48 39 39 999)) (.tip 146 142 42 42 999))
                        (.left 898438 (.tip 48 5 67 999 18) (.tip 999 999 999 999 18)))))
                  (.right 937500
                    (.right 906250
                      (.left 890625
                        (.right 890625
                          (.left 882813
                            (.left 878907 (.tip 143 142 42 42 999) (.tip 142 141 39 39 999))
                            (.right 882813 (.tip 142 140 39 39 999)
                              (.left 886719 (.tip 141 140 39 39 999)
                                (.right 886719 (.tip 140 139 39 39 999)
                                  (.right 888672
                                    (.left 888672 (.tip 140 139 39 39 999)
                                      (.left 889649 (.tip 139 139 39 39 999) (.tip 139 139 67 67 999)))
                                    (.right 889649
                                      (.right 889161
                                        (.right 888917
                                          (.left 888672 (.tip 140 139 39 39 999)
                                            (.left 889649 (.tip 139 139 39 39 999) (.tip 139 139 67 67 999)))
                                          (.left 888672 (.tip 54 54 39 39 999)
                                            (.left 889649 (.tip 54 54 39 39 999) (.tip 54 54 67 67 999)))) (.tip 55 55 39 39 999)) (.tip 55 54 54 54 999)))))))
                          (.left 882813
                            (.right 898438 (.tip 91 89 54 54 999) (.tip 90 87 54 54 999))
                            (.right 898438
                              (.right 894532 (.tip 54 53 54 54 999) (.tip 54 51 54 54 999))
                              (.left 886719
                                (.right 902344 (.tip 132 130 54 54 999) (.tip 131 129 63 999 20))
                                (.right 902344
                                  (.left 888672 (.tip 51 129 54 54 999)
                                    (.left 889649
                                      (.right 900391 (.tip 51 51 54 54 999)
                                        (.right 901368 (.tip 51 130 63 63 999) (.tip 130 129 63 63 999)))
                                      (.left 890137
                                        (.left 889893 (.tip 51 129 67 67 999) (.tip 51 129 67 67 999))
                                        (.left 890381
                                          (.right 900391 (.tip 51 51 67 67 999)
                                            (.left 890259 (.tip 120 129 67 67 999)
                                              (.right 901368 (.tip 121 121 67 67 999)
                                                (.left 890320 (.tip 121 129 67 67 999) (.tip 122 122 67 67 999))))) (.tip 122 122 67 67 999)))))
                                  (.left 888672
                                    (.right 904297 (.tip 129 128 63 63 999) (.tip 129 999 63 999 20))
                                    (.right 904297
                                      (.left 889649
                                        (.left 889161 (.tip 129 128 63 63 999)
                                          (.right 903321
                                            (.right 902833 (.tip 129 129 63 67 999) (.tip 172 172 63 67 999)) (.tip 172 172 63 67 999)))
                                        (.right 903321
                                          (.right 902833
                                            (.right 902589
                                              (.right 902467
                                                (.left 890137 (.tip 129 129 67 67 999)
                                                  (.left 890381
                                                    (.left 890259 (.tip 129 129 67 67 999) (.tip 171 171 67 67 999)) (.tip 171 171 67 67 999))) (.tip 172 172 67 67 999)) (.tip 172 172 67 67 999)) (.tip 172 172 67 67 999)) (.tip 172 171 67 67 999)))
                                      (.left 889649
                                        (.left 889161
                                          (.left 888917 (.tip 128 999 63 999 20) (.tip 172 999 63 999 20)) (.tip 172 999 63 999 20)) (.tip 172 999 67 999 20)))))))))
                        (.left 898438
                          (.right 890625
                            (.left 894532 (.tip 142 139 67 67 999) (.tip 5 139 57 999 18))
                            (.right 898438
                              (.left 894532
                                (.left 892579 (.tip 54 51 67 67 999) (.tip 54 51 57 57 999))
                                (.right 894532
                                  (.left 896485 (.tip 54 51 57 57 999) (.tip 54 51 64 64 18)) (.tip 125 121 57 999 18)))
                              (.left 894532
                                (.left 892579
                                  (.right 902344
                                    (.right 900391 (.tip 124 123 67 67 999)
                                      (.left 891602 (.tip 124 124 67 67 999)
                                        (.left 892091 (.tip 124 124 67 67 999) (.tip 124 123 57 57 999))))
                                    (.right 904297
                                      (.left 891602 (.tip 171 171 67 67 999)
                                        (.left 892091 (.tip 171 170 67 67 999) (.tip 171 170 57 57 999)))
                                      (.left 891602 (.tip 171 999 67 999 20)
                                        (.left 892091 (.tip 170 999 67 999 20) (.tip 170 999 57 999 20)))))
                                  (.right 902344 (.tip 123 121 57 57 999)
                                    (.left 893556 (.tip 176 999 57 999 20)
                                      (.left 894044 (.tip 178 999 57 999 20) (.tip 177 999 57 999 20)))))
                                (.left 896485
                                  (.right 902344
                                    (.right 900391 (.tip 178 177 57 57 999) (.tip 176 174 57 57 999))
                                    (.left 895509
                                      (.left 895021
                                        (.left 894777 (.tip 176 999 57 999 20) (.tip 176 999 57 999 20)) (.tip 176 999 64 999 20)) (.tip 175 999 64 999 20)))
                                  (.right 902344 (.tip 178 174 64 64 18)
                                    (.left 897462 (.tip 174 999 64 999 20) (.tip 173 999 64 999 20))))))) (.tip 999 999 999 999 18)))
                      (.left 890625
                        (.right 921875
                          (.right 914063
                            (.left 882813
                              (.right 910157
                                (.left 878907 (.tip 90 88 63 63 999)
                                  (.left 880860 (.tip 88 999 63 999 20) (.tip 133 999 63 999 20)))
                                (.right 912110
                                  (.right 911134
                                    (.left 878907 (.tip 90 88 63 63 999)
                                      (.left 880860
                                        (.left 879884 (.tip 88 88 63 63 999) (.tip 133 133 63 999 20)) (.tip 999 999 999 999 20))) (.tip 90 87 61 999 20)) (.tip 90 87 61 999 20)))
                              (.left 886719
                                (.right 910157
                                  (.right 908204 (.tip 131 999 63 999 20) (.tip 999 999 999 999 20)) (.tip 999 999 999 999 20)) (.tip 999 999 999 999 8)))
                            (.left 882813
                              (.right 917969 (.tip 90 87 61 999 20)
                                (.left 878907 (.tip 90 88 47 47 999) (.tip 126 999 47 999 20))) (.tip 999 999 999 999 20)))
                          (.left 882813
                            (.right 929688
                              (.right 925782
                                (.right 923829
                                  (.left 878907
                                    (.left 876954 (.tip 90 89 47 47 999) (.tip 127 126 47 47 999)) (.tip 126 999 47 999 20)) (.tip 68 999 68 999 20)) (.tip 67 999 68 999 20))
                              (.right 933594
                                (.left 878907 (.tip 66 64 68 68 999) (.tip 126 999 68 999 20)) (.tip 65 62 48 999 20))) (.tip 999 999 999 999 20))) (.tip 999 999 999 999 8)))
                    (.left 890625
                      (.left 882813
                        (.right 968750
                          (.right 953125
                            (.right 945313
                              (.right 941407
                                (.left 878907 (.tip 65 63 48 48 999)
                                  (.left 880860
                                    (.left 879884 (.tip 63 63 48 48 999)
                                      (.left 880372
                                        (.right 939454 (.tip 63 999 48 999 20)
                                          (.right 940431 (.tip 63 999 48 999 20) (.tip 63 999 18 18 20))) (.tip 999 999 999 999 20))) (.tip 999 999 999 999 20)))
                                (.right 943360
                                  (.right 942384 (.tip 65 62 18 999 20)
                                    (.right 942872 (.tip 65 62 18 999 20) (.tip 65 62 18 999 20))) (.tip 65 62 65 999 20))) (.tip 65 62 65 999 20))
                            (.right 960938 (.tip 179 999 65 999 20) (.tip 179 999 65 7 20)))
                          (.right 984375
                            (.right 976563
                              (.right 972657 (.tip 179 999 7 999 10)
                                (.left 878907 (.tip 179 999 7 7 10) (.tip 999 999 999 999 4))) (.tip 179 999 59 999 10)) (.tip 179 999 59 999 999))) (.tip 999 999 999 999 20)) (.tip 999 999 999 999 0))))
                (.right 875000
                  (.right 812500
                    (.right 781250
                      (.left 921875
                        (.right 765625 (.tip 10 10 64 64 999)
                          (.left 914063 (.tip 10 10 64 64 999) (.tip 191 191 64 64 999))) (.tip 10 10 56 56 999))
                      (.left 921875
                        (.right 796875 (.tip 192 190 64 64 999) (.tip 4 4 64 64 999)) (.tip 192 190 56 56 999)))
                    (.right 843750 (.tip 4 999 64 999 19) (.tip 999 999 999 999 18))) (.tip 999 999 999 999 18)))
              (.right 875000
                (.left 968750
                  (.right 812500
                    (.left 953125 (.tip 18 18 56 56 999)
                      (.left 960938
                        (.right 781250 (.tip 18 999 56 999 3)
                          (.right 796875 (.tip 18 999 56 999 3) (.tip 4 39 56 999 3))) (.tip 999 999 999 999 3)))
                    (.right 843750 (.tip 39 999 56 999 19) (.tip 999 999 999 999 18))) (.tip 999 999 999 999 3)) (.tip 999 999 999 999 2))))))))

private theorem checked : check
    (rowsA ++ extraA ++ StrongerFirst.rows ++ StrongerSecond.rows ++ StrongerThird.rows ++ StrongerFourth.rows ++ StrongerFifth.rows)
    (rowsC ++ extraC ++ StrongerPairs.rowsC ++ StrongerCross.rowsC ++ StrongerExtra.rowsC ++ StrongerEnd.rowsC ++ StrongerNext.rowsC ++ StrongerWest.rowsC)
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
    (append (append (append (append (append (append (validA hn hn14) (validExtraA hn hn14)) (StrongerFirst.valid hn hn9)) (StrongerSecond.valid hn hn9)) (StrongerThird.valid hn hn9)) (StrongerFourth.valid hn hn9)) (StrongerFifth.valid hn hn9))
    (append (append (append (append (append (append (append (validC hn hn14) (validExtraC hn hn14)) (StrongerPairs.validC hn hn9)) (StrongerCross.validC hn hn9)) (StrongerExtra.validC hn hn9)) (StrongerEnd.validC hn hn9)) (StrongerNext.validC hn hn9)) (StrongerWest.validC hn hn9))
    (append (append (append (validH hn hn14) (validExtraH hn hn14)) (valid37 hn hn14)) (StrongerPairs.validH hn hn9))
    (B:=⟨0,0,1000000,1000000⟩)
    ⟨Nat.zero_le _, Nat.zero_le _, hw.point.2.1, hw.point.2.2.2⟩ checked

end Erdos699.Peaks.Eight.Grid.For3051
