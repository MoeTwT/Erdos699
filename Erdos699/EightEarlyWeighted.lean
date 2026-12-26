module

public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightEarlyGridFive
public import Erdos699.EightEarlyGridTwo

/-!
# Two weighted bounds for the four small prime powers
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def rowsH : List Cut := [
  ⟨0,884046,916954,1801000⟩,
  ⟨0,910143,906000,1816143⟩,
  ⟨0,934226,870000,1804226⟩,
  ⟨0,958117,727643,1685760⟩]

theorem validH {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Valid rowsH 0 (levels n).b (levels n).d := by
  unfold Valid rowsH
  refine List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    by simp⟩⟩⟩⟩
  · have h : low 9 1000000 n 3 ≤ 884045 ∨ low 9 1000000 n 7 ≤ 916953 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h : low 9 1000000 n 3 ≤ 910142 ∨ low 9 1000000 n 7 ≤ 905999 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h : low 9 1000000 n 3 ≤ 934225 ∨ low 9 1000000 n 7 ≤ 869999 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h : low 9 1000000 n 3 ≤ 958116 ∨ low 9 1000000 n 7 ≤ 727642 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega

private def proof : Proof :=
  (.left 500000
    (.right 500000 (.tip 99 99 99 99 99)
      (.right 750000 (.tip 99 99 99 99 99) (.tip 21 99 22 99 99)))
    (.right 500000
      (.left 750000 (.tip 99 99 99 99 99) (.tip 1 99 8 8 99))
      (.right 750000
        (.left 750000
          (.left 625000
            (.right 625000 (.tip 99 99 99 99 99)
              (.right 687500 (.tip 99 99 99 99 99) (.tip 24 99 26 99 99)))
            (.left 687500
              (.right 625000 (.tip 22 99 19 99 99)
                (.right 687500 (.tip 22 99 19 99 99)
                  (.right 718750 (.tip 22 99 19 99 99)
                    (.left 656250 (.tip 21 99 19 99 99) (.tip 21 99 23 99 99)))))
              (.left 718750 (.tip 15 99 23 99 99) (.tip 1 1 27 99 99))))
          (.left 875000
            (.left 812500 (.tip 1 99 8 8 99) (.tip 1 99 9 99 99))
            (.left 937500 (.tip 17 99 4 99 99) (.tip 18 18 20 99 3))))
        (.left 750000
          (.left 625000
            (.right 875000 (.tip 21 99 22 99 99) (.tip 19 99 25 99 99))
            (.right 875000
              (.right 812500
                (.right 781250 (.tip 21 99 22 99 99)
                  (.right 796875 (.tip 21 99 21 99 99) (.tip 21 99 0 99 99)))
                (.left 687500 (.tip 21 99 15 99 99)
                  (.left 718750
                    (.right 843750 (.tip 21 99 15 99 99)
                      (.right 859375 (.tip 21 99 6 6 99) (.tip 19 19 11 99 99))) (.tip 1 1 15 99 99))))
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
                    (.right 843750 (.tip 1 99 15 99 99)
                      (.right 859375 (.tip 1 99 6 6 99)
                        (.left 765625 (.tip 1 99 11 99 99)
                          (.left 773438 (.tip 1 99 11 99 99)
                            (.right 867188 (.tip 1 99 11 99 99) (.tip 13 13 11 99 99))))))
                    (.right 843750
                      (.right 828125
                        (.right 820313 (.tip 1 99 15 99 99)
                          (.left 796875 (.tip 1 99 16 16 99)
                            (.left 804688 (.tip 1 99 16 16 99)
                              (.left 808594 (.tip 1 99 16 16 99) (.tip 7 7 16 16 99)))))
                        (.left 796875
                          (.left 789063 (.tip 1 99 16 99 99)
                            (.right 835938 (.tip 1 99 16 99 99)
                              (.left 792969 (.tip 1 99 16 99 99) (.tip 7 7 16 99 99))))
                          (.left 804688
                            (.right 835938
                              (.left 800782 (.tip 1 99 16 99 99) (.tip 7 7 16 99 99)) (.tip 7 7 16 99 99)) (.tip 7 7 16 99 99))))
                      (.left 796875
                        (.right 859375
                          (.right 851563
                            (.left 789063 (.tip 1 99 6 6 99)
                              (.left 792969
                                (.left 791016 (.tip 1 99 6 6 99) (.tip 0 0 6 6 99)) (.tip 7 7 6 6 99)))
                            (.left 789063 (.tip 1 99 11 11 99) (.tip 13 13 11 11 99))) (.tip 13 13 11 99 99)) (.tip 13 13 6 6 99)))))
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
                    (.left 859375 (.tip 16 99 3 3 99)
                      (.left 867188 (.tip 9 9 3 99 99) (.tip 17 17 10 4 99))))
                  (.right 843750
                    (.left 843750
                      (.left 828125
                        (.right 828125
                          (.left 820313
                            (.right 820313
                              (.right 816407
                                (.right 814454 (.tip 1 99 15 99 99) (.tip 7 7 15 99 99)) (.tip 7 7 15 99 99)) (.tip 7 7 16 16 99)) (.tip 0 0 15 99 99)) (.tip 7 0 16 99 99)) (.tip 0 0 5 99 99))
                      (.left 859375 (.tip 0 0 3 3 99)
                        (.left 867188 (.tip 0 0 3 99 99) (.tip 0 0 10 4 99))))
                    (.left 843750
                      (.left 828125 (.tip 7 13 6 6 99)
                        (.left 835938 (.tip 3 13 5 99 99) (.tip 3 13 14 14 99)))
                      (.left 859375
                        (.left 851563 (.tip 3 13 3 3 99) (.tip 3 13 3 99 99))
                        (.right 859375
                          (.left 867188 (.tip 3 3 3 99 99) (.tip 3 3 10 4 99)) (.tip 12 12 3 99 99)))))))
              (.left 937500
                (.right 812500
                  (.left 906250
                    (.left 890625
                      (.right 781250 (.tip 17 99 4 99 99)
                        (.right 796875 (.tip 17 99 4 99 99)
                          (.left 882813 (.tip 17 99 4 99 99)
                            (.left 886719
                              (.left 884766 (.tip 17 99 4 99 99) (.tip 17 99 1 1 99)) (.tip 17 99 1 1 99))))) (.tip 10 99 1 1 99))
                    (.right 781250 (.tip 10 99 1 99 99)
                      (.right 796875
                        (.left 921875 (.tip 10 99 1 99 99)
                          (.left 929688 (.tip 10 99 1 99 99) (.tip 10 99 20 99 99))) (.tip 4 4 1 99 99))))
                  (.left 906250
                    (.right 843750
                      (.left 890625
                        (.right 828125
                          (.left 882813
                            (.right 820313
                              (.right 816407
                                (.right 814454 (.tip 17 99 4 99 99) (.tip 7 7 4 99 99)) (.tip 7 7 4 99 99)) (.tip 7 7 4 99 99))
                            (.left 886719
                              (.left 884766
                                (.left 883790
                                  (.right 820313
                                    (.right 816407
                                      (.right 814454 (.tip 17 99 4 99 99) (.tip 7 7 4 99 99)) (.tip 7 7 4 99 99)) (.tip 7 7 4 99 99)) (.tip 17 0 1 1 99)) (.tip 17 0 1 1 99))
                              (.left 888672 (.tip 17 0 1 1 99) (.tip 10 99 1 1 99)))) (.tip 3 3 4 99 99))
                        (.left 898438
                          (.right 828125
                            (.right 820313 (.tip 10 99 1 1 99) (.tip 10 7 1 1 99)) (.tip 3 3 1 1 99)) (.tip 4 4 1 1 99)))
                      (.left 890625
                        (.right 859375
                          (.right 851563
                            (.right 847657
                              (.left 882813 (.tip 3 3 4 99 99)
                                (.left 886719 (.tip 3 3 4 99 99) (.tip 3 3 1 1 99))) (.tip 12 12 4 99 99)) (.tip 12 12 4 99 99)) (.tip 5 5 4 99 99)) (.tip 5 5 1 1 99))) (.tip 4 4 1 99 2)))
                (.left 968750
                  (.right 812500 (.tip 18 18 20 99 3)
                    (.right 843750 (.tip 4 99 20 99 3)
                      (.left 953125 (.tip 4 99 20 99 2)
                        (.left 960938
                          (.right 859375 (.tip 4 99 20 99 3)
                            (.right 867188 (.tip 4 99 20 99 3)
                              (.right 871094 (.tip 4 99 20 99 2) (.tip 99 99 99 99 2)))) (.tip 99 99 99 99 3))))) (.tip 99 99 99 99 3))))
            (.right 937500
              (.right 906250
                (.left 875000
                  (.left 812500
                    (.left 781250
                      (.left 765625
                        (.right 890625 (.tip 1 99 25 99 99) (.tip 23 99 24 99 99)) (.tip 13 13 25 99 99)) (.tip 13 13 25 99 99))
                    (.left 843750
                      (.right 890625
                        (.right 882813 (.tip 13 13 25 99 99) (.tip 13 99 24 99 99))
                        (.left 828125 (.tip 13 99 24 99 99)
                          (.right 898438 (.tip 13 12 24 99 99) (.tip 12 12 2 2 99))))
                      (.left 859375
                        (.left 851563
                          (.right 890625 (.tip 12 12 3 3 99)
                            (.right 898438 (.tip 12 12 24 3 99) (.tip 12 12 2 2 99))) (.tip 12 12 3 99 99))
                        (.left 867188 (.tip 12 12 3 99 99) (.tip 12 11 10 4 99)))))
                  (.left 937500
                    (.left 906250
                      (.left 890625 (.tip 5 5 4 99 99) (.tip 5 5 1 1 99))
                      (.left 921875 (.tip 5 6 1 99 1)
                        (.left 929688 (.tip 4 6 1 99 1) (.tip 4 6 20 99 1)))) (.tip 99 99 99 99 2)))
                (.left 875000
                  (.left 812500
                    (.left 781250 (.tip 23 99 2 99 99) (.tip 13 13 2 99 99)) (.tip 13 14 2 99 99))
                  (.left 937500
                    (.right 921875
                      (.left 906250
                        (.left 890625 (.tip 5 5 2 99 0)
                          (.left 898438 (.tip 5 5 2 99 0)
                            (.right 914063 (.tip 5 99 2 99 99)
                              (.right 917969 (.tip 5 99 2 99 0) (.tip 99 99 99 99 0)))))
                        (.left 921875
                          (.left 914063
                            (.left 910157
                              (.right 914063 (.tip 5 4 2 99 1)
                                (.right 917969
                                  (.right 916016 (.tip 5 4 2 99 1)
                                    (.right 916993 (.tip 5 4 2 99 0) (.tip 99 99 99 99 0))) (.tip 99 99 99 99 0))) (.tip 99 99 99 99 1)) (.tip 99 99 99 99 1)) (.tip 99 99 99 99 1)))
                      (.left 906250
                        (.left 890625
                          (.right 929688 (.tip 5 5 2 99 0)
                            (.right 933594 (.tip 5 5 12 12 0) (.tip 5 5 12 12 0))) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0))) (.tip 99 99 99 99 1))))
              (.right 968750
                (.right 953125
                  (.left 875000
                    (.left 812500
                      (.left 781250 (.tip 23 99 17 17 99) (.tip 14 14 17 17 99)) (.tip 14 14 17 17 99))
                    (.left 937500
                      (.left 906250
                        (.left 890625 (.tip 14 5 17 17 0) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0)))
                  (.left 875000
                    (.left 812500
                      (.left 781250 (.tip 23 99 18 99 99) (.tip 14 14 18 99 99)) (.tip 14 2 18 99 99))
                    (.left 937500
                      (.left 906250
                        (.left 890625
                          (.right 960938 (.tip 14 5 18 99 0) (.tip 2 2 7 7 0)) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0))))
                (.left 875000
                  (.left 812500 (.tip 20 99 7 7 99)
                    (.right 984375 (.tip 20 2 7 7 99) (.tip 20 2 13 99 99)))
                  (.left 937500
                    (.left 906250
                      (.left 890625
                        (.right 984375
                          (.right 976563 (.tip 2 2 7 7 0) (.tip 2 2 13 13 0)) (.tip 2 99 13 99 99)) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0)) (.tip 99 99 99 99 0))))))))))

private theorem checked : check rowsA rowsC rowsH proof ⟨0,0,1000000,1000000⟩ = true := by
  decide +kernel

theorem both {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) : Result (levels n) := by
  have hw := initial hn hn14
  exact sound hw (validA hn hn14) (validC hn hn14) (validH hn hn14)
    (B:=⟨0,0,1000000,1000000⟩)
    ⟨Nat.zero_le _, Nat.zero_le _, hw.point.2.1, hw.point.2.2.2⟩ checked

end Erdos699.Peaks.Eight.Grid

namespace Erdos699.Peaks.Eight
open Nine

set_option exponentiation.threshold 1000000000

theorem weighted_37 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    let w := levels n
    9*w.a + 10*w.b + 5*w.c + 10*w.d ≤ 25330000 ∧
    5*w.a + 10*w.b + 9*w.c + 10*w.d ≤ 25330000 :=
  Grid.both hn hn14

end Erdos699.Peaks.Eight
