module

public import Erdos699.EightMoreMass
public import Erdos699.EightNeighbor35Second
public import Erdos699.EightNeighbor57Third
public import Erdos699.EightNeighbor57Fourth

public import Erdos699.EightHighPair27
public import Erdos699.EightHighPair23Wide
public import Erdos699.EightNeighbor57Second
public import Erdos699.EightOrd0162Prices

/-!
# The total of all levels and the contribution from 3 and 5

Both trees start with the full box. They combine the prices for 2 and 3
and for 2 and 7 with the earlier determinant inequalities.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PeakBoundary
open Nine Nine.Combine ProductTree Hk.Neighbors

set_option Elab.async false
set_option exponentiation.threshold 2000000000
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000

namespace HighSharper

private def cap35 (b c : ℕ) : Row := ⟨⟨0,1,1,0⟩,⟨0,b,c,0⟩,b+c⟩
private def cap57 (d c : ℕ) : Row := ⟨⟨0,0,1,1⟩,⟨0,0,c,d⟩,c+d⟩

private theorem at35 {x : Quad} {b c : ℕ} (h : x.b < b ∨ x.c < c) :
    (cap35 b c).holds x := by
  simp only [cap35, Row.holds, Row.value, zero_mul, one_mul, min_self, zero_add, add_zero]
  omega

private theorem at57 {x : Quad} {d c : ℕ} (h : x.d < d ∨ x.c < c) :
    (cap57 d c).holds x := by
  simp only [cap57, Row.holds, Row.value, zero_mul, one_mul, min_self, zero_add, add_zero]
  omega

private def extra : List Row :=
  [cap35 698121 730500,
   cap35 696665 731500,
   cap35 694274 733500,
   cap57 725413 711000,
   cap57 721004 724500,
   cap57 717437 727500,
   cap57 715283 730000,
   ⟨⟨1,1,0,0⟩,⟨799500,689227,0,0⟩,799500+689227⟩,
   ⟨⟨1,1,0,0⟩,⟨800500,688828,0,0⟩,800500+688828⟩,
   ⟨⟨1,1,0,0⟩,⟨716500,700738,0,0⟩,716500+700738⟩,
   ⟨⟨1,1,0,0⟩,⟨720500,699770,0,0⟩,720500+699770⟩,
   ⟨⟨1,1,0,0⟩,⟨723000,699342,0,0⟩,723000+699342⟩,
   ⟨⟨1,0,0,1⟩,⟨765000,0,0,674969⟩,765000+674969⟩,
   ⟨⟨1,0,0,1⟩,⟨773500,0,0,671759⟩,773500+671759⟩,
   ⟨⟨1,0,0,1⟩,⟨787000,0,0,670022⟩,787000+670022⟩,
   ⟨⟨1,0,0,1⟩,⟨722000,0,0,719325⟩,722000+719325⟩,
   ⟨⟨1,0,0,1⟩,⟨723500,0,0,715888⟩,723500+715888⟩,
   ⟨⟨1,1,0,0⟩,⟨763500,696591,0,0⟩,763500+696591⟩,
   ⟨⟨1,1,0,0⟩,⟨765500,695791,0,0⟩,765500+695791⟩,
   ⟨⟨1,1,0,0⟩,⟨781000,691270,0,0⟩,781000+691270⟩,
   ⟨⟨1,1,0,0⟩,⟨794000,689593,0,0⟩,794000+689593⟩,
   cap35 698935 730000,
   cap57 715668 729500,
   cap35 695395 732500,
   cap35 693275 734500,
   cap35 688472 742000,
   cap35 680651 748000,
   cap35 671701 769500,
   cap57 724595 714500,
   cap57 719662 725500,
   cap57 717945 727000,
   cap57 716504 728500,
   cap57 714574 731000,
   cap57 713648 732500,
   ⟨⟨1,1,0,0⟩,⟨714500,701359,0,0⟩,714500+701359⟩,
   ⟨⟨1,1,0,0⟩,⟨720000,699871,0,0⟩,720000+699871⟩,
   ⟨⟨1,0,0,1⟩,⟨724000,0,0,714903⟩,724000+714903⟩,
   ⟨⟨1,0,0,1⟩,⟨724500,0,0,713977⟩,724500+713977⟩,
   ⟨⟨1,1,0,0⟩,⟨762000,697226,0,0⟩,762000+697226⟩,
   ⟨⟨1,1,0,0⟩,⟨764000,696386,0,0⟩,764000+696386⟩,
   ⟨⟨1,1,0,0⟩,⟨772500,693392,0,0⟩,772500+693392⟩]

private def rows : List Row := extra ++ fullTable

private theorem validRows {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n) (hlarge : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w) : ProductTree.Valid rows (levels n) := by
  have hq := (Ord0162.proved_prices hin).h46
  have h23 := Hk.HighPair.price23 hlarge hin
  have h27 := Hk.HighPair.price27 hlarge hin
  have hm := Hk.HighPair.price27Mid hlarge hin
  have hw := Hk.HighPair.price23Wide hlarge hin
  have he : ProductTree.Valid extra (levels n) := by
    unfold ProductTree.Valid extra
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨at35 (corner35 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at57 (third_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      Hk.cut23 (a:=799500) (b:=689227) (by decide) hq (by decide +kernel),
      Hk.cut23 (a:=800500) (b:=688828) (by decide) hq (by decide +kernel),
      Hk.cut23 (a:=716500) (b:=700738) (by decide) h23 (by decide +kernel),
      Hk.cut23 (a:=720500) (b:=699770) (by decide) h23 (by decide +kernel),
      Hk.cut23 (a:=723000) (b:=699342) (by decide) h23 (by decide +kernel),
      Hk.cut27 (a:=765000) (d:=674969) (by decide) h27 (by decide +kernel),
      Hk.cut27 (a:=773500) (d:=671759) (by decide) h27 (by decide +kernel),
      Hk.cut27 (a:=787000) (d:=670022) (by decide) h27 (by decide +kernel),
      Hk.cut27 (a:=722000) (d:=719325) (by decide) hm (by decide +kernel),
      Hk.cut27 (a:=723500) (d:=715888) (by decide) hm (by decide +kernel),
      Hk.cut23 (a:=763500) (b:=696591) (by decide) hw (by decide +kernel),
      Hk.cut23 (a:=765500) (b:=695791) (by decide) hw (by decide +kernel),
      Hk.cut23 (a:=781000) (b:=691270) (by decide) hw (by decide +kernel),
      Hk.cut23 (a:=794000) (b:=689593) (by decide) hw (by decide +kernel),
      at35 (corner35 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (second_corner35 hn hin (by decide +kernel)),
      at35 (second_corner35 hn hin (by decide +kernel)),
      at57 (third_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      Hk.cut23 (a:=714500) (b:=701359) (by decide) h23 (by decide +kernel),
      Hk.cut23 (a:=720000) (b:=699871) (by decide) h23 (by decide +kernel),
      Hk.cut27 (a:=724000) (d:=714903) (by decide) hm (by decide +kernel),
      Hk.cut27 (a:=724500) (d:=713977) (by decide) hm (by decide +kernel),
      Hk.cut23 (a:=762000) (b:=697226) (by decide) hw (by decide +kernel),
      Hk.cut23 (a:=764000) (b:=696386) (by decide) hw (by decide +kernel),
      Hk.cut23 (a:=772500) (b:=693392) (by decide) hw (by decide +kernel),
      fun _ => trivial⟩
  exact fun r hr => (List.mem_append.mp hr).elim (he r) (full_valid hin hn r)

-- Omit the branches for coordinates where the lower corner is zero.
private def skipBranch : Branch := .tip 1 []

private def cutAB (i a b : ℕ) (ta tb : Branch) : Branch :=
  .cut i ⟨a,b,0,0⟩ ta tb skipBranch skipBranch

private def cutAC (i a c : ℕ) (ta tc : Branch) : Branch :=
  .cut i ⟨a,0,c,0⟩ ta skipBranch tc skipBranch

private def cutAD (i a d : ℕ) (ta td : Branch) : Branch :=
  .cut i ⟨a,0,0,d⟩ ta skipBranch skipBranch td

private def cutBC (i b c : ℕ) (tb tc : Branch) : Branch :=
  .cut i ⟨0,b,c,0⟩ skipBranch tb tc skipBranch

private def cutBD (i b d : ℕ) (tb td : Branch) : Branch :=
  .cut i ⟨0,b,0,d⟩ skipBranch tb skipBranch td

private def cutCD (i c d : ℕ) (tc td : Branch) : Branch :=
  .cut i ⟨0,0,c,d⟩ skipBranch skipBranch tc td

private def cutABD (i a b d : ℕ) (ta tb td : Branch) : Branch :=
  .cut i ⟨a,b,0,d⟩ ta tb skipBranch td

private def totalTree : Branch :=
  (cutCD 89 608171 734653
    (cutAB 760 673417 710849
      (cutBC 105 907819 428298
        (cutCD 262 410978 930752
          (.tip 1 [(1,767)])
          (cutBC 726 828470 538381
            (cutCD 758 461631 887234
              (.tip 1 [(1,716)])
              (cutCD 752 582699 812647
                (cutABD 219 620461 785580 830161
                  (cutCD 164 550806 855341
                    (.tip 1 [(1,127)])
                    (.tip 1 [(1,277)]))
                  (cutCD 139 564231 842164
                    (cutCD 236 539550 861506
                      (.tip 1 [(1,127)])
                      (.tip 1 [(1,130)]))
                    (cutAB 498 660000 767167
                      (.tip 1 [(1,123),(1,807)])
                      (.tip 1 [(1,123),(1,98)])))
                  (cutAB 487 656000 796406
                    (cutABD 204 633073 802720 810352
                      (.tip 1 [(1,188)])
                      (.tip 1 [(1,204)])
                      (.tip 1 [(1,203)]))
                    (cutAB 807 659000 774378
                      (.tip 1 [(1,213)])
                      (.tip 1 [(1,170),(1,98)]))))
                (cutBC 730 801914 584834
                  (cutCD 169 595315 790240
                    (cutAB 807 659000 774378
                      (.tip 1 [(1,241),(1,487)])
                      (.tip 1 [(1,241),(1,98)]))
                    (.tip 1 [(1,169),(1,98)]))
                  (cutAB 488 654188 805988
                    (cutBC 230 812542 566854
                      (.tip 1 [(1,212)])
                      (.tip 1 [(1,203)]))
                    (cutAB 490 658000 789539
                      (.tip 1 [(1,270)])
                      (.tip 1 [(1,752),(1,98)]))))))
            (cutABD 281 569717 822250 785000
              (cutCD 758 461631 887234
                (.tip 1 [(1,113)])
                (.tip 1 [(1,113)]))
              (cutABD 121 592333 750752 859254
                (.tip 1 [(1,716)])
                (cutAD 759 628594 884909
                  (.tip 1 [(1,131)])
                  (.tip 1 [(1,131)]))
                (cutAB 489 655093 800488
                  (.tip 1 [(1,277)])
                  (.tip 1 [(1,130)])))
              (cutBC 295 870201 500636
                (.tip 1 [(1,762)])
                (.tip 1 [(1,762)])))))
        (cutBD 112 911497 812499
          (cutAD 259 555290 943492
            (.tip 1 [(1,113)])
            (.tip 1 [(1,767)]))
          (cutAB 100 569605 932531
            (.tip 1 [(1,181)])
            (.tip 1 [(1,205)]))))
      (cutAD 57 732125 686036
        (cutCD 758 461631 887234
          (.tip 1 [(1,764)])
          (cutCD 177 573982 830483
            (cutAD 325 692000 857613
              (.tip 1 [(1,739),(1,737)])
              (.tip 1 [(1,163),(1,98)]))
            (.tip 1 [(1,763),(1,98)])))
        (cutAB 587 880000 615386
          (.tip 1 [(1,713)])
          (.tip 1 [(1,738)]))))
    (cutBC 725 748768 627337
      (cutAC 52 729987 756036
        (cutCD 734 842787 603479
          (cutBC 675 647666 778285
            (cutCD 68 771529 685762
              (cutCD 741 736679 703360
                (.tip 1 [(1,99)])
                (.tip 1 [(1,735)]))
              (cutCD 711 812523 651309
                (.tip 1 [(1,722)])
                (.tip 1 [(1,723)])))
            (cutCD 741 736679 703360
              (cutBC 97 706557 713852
                (cutCD 3 711000 725413
                  (cutAB 9 716500 700738
                    (.tip 1 [(1,150)])
                    (cutAD 15 722000 719325
                      (.tip 1 [(1,150),(1,10)])
                      (.tip 1 [(1,99)])))
                  (cutCD 5 727500 717437
                    (cutAB 9 716500 700738
                      (cutBC 724 701288 722231
                        (.tip 1 [(1,171)])
                        (.tip 1 [(1,724)]))
                      (cutAD 15 722000 719325
                        (cutCD 4 724500 721004
                          (cutCD 171 722367 723480
                            (.tip 1 [(1,171),(1,10)])
                            (cutAB 10 720500 699770
                              (.tip 1 [(1,171)])
                              (.tip 1 [(1,171)])))
                          (cutAB 10 720500 699770
                            (.tip 1 [])
                            (.tip 1 [])))
                        (cutAD 16 723500 715888
                          (cutAB 10 720500 699770
                            (.tip 1 [])
                            (.tip 1 [(1,11)]))
                          (.tip 1 [(1,99)]))))
                    (cutBC 1 696665 731500
                      (cutCD 6 730000 715283
                        (.tip 1 [(1,99)])
                        (cutBC 2 694274 733500
                          (cutAD 99 724901 702011
                            (.tip 1 [(1,741)])
                            (.tip 1 [(1,99)]))
                          (.tip 1 [(1,99)])))
                      (cutAB 9 716500 700738
                        (.tip 1 [(1,167)])
                        (cutCD 6 730000 715283
                          (cutAB 11 723000 699342
                            (cutAB 10 720500 699770
                              (.tip 1 [])
                              (.tip 1 []))
                            (cutAD 16 723500 715888
                              (.tip 1 [])
                              (.tip 1 [(1,99)])))
                          (cutAB 11 723000 699342
                            (cutBC 0 698121 730500
                              (.tip 1 [])
                              (.tip 1 [(1,10)]))
                            (cutBC 0 698121 730500
                              (.tip 1 [(1,99)])
                              (.tip 1 [(1,99)]))))))))
                (cutAB 9 716500 700738
                  (cutCD 3 711000 725413
                    (cutAB 737 674406 710423
                      (.tip 1 [(1,155)])
                      (cutCD 150 699137 733534
                        (.tip 1 [(1,150),(1,98)])
                        (.tip 1 [(1,150),(1,98)])))
                    (.tip 1 [(1,98)]))
                  (cutAD 15 722000 719325
                    (.tip 1 [(1,150),(1,10)])
                    (.tip 1 [(1,99)]))))
              (cutBC 2 694274 733500
                (cutBC 765 674806 755300
                  (cutCD 735 766470 691545
                    (.tip 1 [(1,735)])
                    (.tip 1 [(1,736)]))
                  (cutBC 732 689110 748973
                    (.tip 1 [(1,761),(1,99)])
                    (.tip 1 [(1,732),(1,99)])))
                (cutAB 737 674406 710423
                  (.tip 1 [(1,155)])
                  (.tip 1 [(1,167),(1,99)])))))
          (cutBC 740 598881 852239
            (cutAC 44 625141 894023
              (.tip 1 [(1,728)])
              (.tip 1 [(1,80)]))
            (cutBC 736 662514 771257
              (.tip 1 [(1,679)])
              (.tip 1 [(1,98)]))))
        (cutAB 42 885875 592715
          (cutAD 99 750184 676728
            (cutAB 760 673417 710847
              (cutBC 97 706557 713852
                (.tip 1 [(1,732)])
                (.tip 1 [(1,155)]))
              (cutCD 741 734909 705130
                (cutCD 3 711000 725413
                  (cutAB 9 716500 700738
                    (cutCD 150 699137 733534
                      (.tip 1 [(1,150),(1,98)])
                      (.tip 1 [(1,150),(1,98)]))
                    (cutAD 99 724901 702011
                      (.tip 1 [(1,150),(1,10)])
                      (.tip 1 [(1,99)])))
                  (cutBC 724 701050 722469
                    (cutCD 5 727500 717437
                      (cutAD 15 722000 719325
                        (cutCD 4 724500 721004
                          (cutAB 10 720500 699770
                            (cutCD 171 722367 723480
                              (.tip 1 [(1,171),(1,9)])
                              (.tip 1 [(1,171),(1,9)]))
                            (cutCD 171 722367 723480
                              (.tip 1 [(1,171)])
                              (.tip 1 [(1,171)])))
                          (cutAB 10 720500 699770
                            (.tip 1 [(1,9)])
                            (.tip 1 [])))
                        (cutAB 11 723000 699342
                          (cutAB 10 720500 699770
                            (.tip 1 [(1,9)])
                            (.tip 1 []))
                          (cutAD 16 723500 715888
                            (.tip 1 [])
                            (.tip 1 [(1,99)]))))
                      (cutBC 1 696665 731500
                        (cutCD 6 730000 715283
                          (.tip 1 [(1,99)])
                          (cutBC 2 694274 733500
                            (.tip 1 [(1,99)])
                            (.tip 1 [(1,99)])))
                        (cutAB 10 720500 699770
                          (.tip 1 [(1,6),(1,9)])
                          (cutCD 6 730000 715283
                            (cutAD 16 723500 715888
                              (cutAB 11 723000 699342
                                (.tip 1 [])
                                (.tip 1 []))
                              (cutAB 11 723000 699342
                                (.tip 1 [])
                                (.tip 1 [(1,99)])))
                            (cutBC 0 698121 730500
                              (.tip 1 [(1,99)])
                              (.tip 1 [(1,99)]))))))
                    (cutAB 9 716500 700738
                      (cutBC 96 706415 714196
                        (.tip 1 [(1,724)])
                        (.tip 1 [(1,98)]))
                      (cutAD 15 722000 719325
                        (.tip 1 [(1,171),(1,10)])
                        (.tip 1 [(1,99)])))))
                (cutBC 1 696665 731500
                  (cutBC 761 678375 752803
                    (.tip 1 [(1,761),(1,99)])
                    (cutCD 741 736679 703360
                      (.tip 1 [(1,2),(1,99)])
                      (.tip 1 [(1,732),(1,99)])))
                  (.tip 1 [(1,167),(1,99)]))))
            (cutAB 11 723000 699342
              (.tip 1 [(1,98)])
              (cutAC 819 812000 699900
                (cutAC 691 775260 720183
                  (cutAC 43 753928 730859
                    (cutAC 754 747613 743222
                      (.tip 1 [(1,732)])
                      (.tip 1 [(1,732),(1,99)]))
                    (cutAB 18 765500 695791
                      (cutAB 17 763500 696591
                        (.tip 1 [(1,0),(1,99)])
                        (.tip 1 [(1,12)]))
                      (cutAD 13 773500 671759
                        (cutAD 12 765000 674969
                          (.tip 1 [(1,99)])
                          (.tip 1 [(1,77)]))
                        (.tip 1 [(1,77)]))))
                  (cutAB 19 781000 691270
                    (cutAD 13 773500 671759
                      (.tip 1 [(1,17)])
                      (cutAB 18 765500 695791
                        (.tip 1 [(1,17)])
                        (.tip 1 [(1,691)])))
                    (cutAC 682 793061 711228
                      (cutAD 13 773500 671759
                        (.tip 1 [(1,12)])
                        (cutAC 54 786100 717125
                          (.tip 1 [(1,691)])
                          (cutAD 14 787000 670022
                            (.tip 1 [])
                            (.tip 1 [(1,682)]))))
                      (cutAD 14 787000 670022
                        (.tip 1 [(1,12)])
                        (cutAC 821 806000 704253
                          (cutAB 502 802000 688254
                            (cutAB 20 794000 689593
                              (.tip 1 [(1,682)])
                              (cutAD 421 800000 669444
                                (cutAB 7 799500 689227
                                  (.tip 1 [(1,682)])
                                  (.tip 1 [(1,682)]))
                                (cutAB 816 800001 689025
                                  (.tip 1 [(1,7)])
                                  (cutAB 8 800500 688828
                                    (.tip 1 [(1,682)])
                                    (.tip 1 [(1,76)])))))
                            (cutAC 546 804000 706471
                              (cutAC 76 801748 708976
                                (.tip 1 [(1,76)])
                                (.tip 1 [(1,76)]))
                              (cutAB 500 804000 687531
                                (.tip 1 [(1,809)])
                                (.tip 1 [(1,414)]))))
                          (cutAB 527 806000 686857
                            (cutAB 502 802000 688254
                              (.tip 1 [(1,7)])
                              (.tip 1 [(1,500)]))
                            (cutAB 808 809000 685935
                              (.tip 1 [(1,507)])
                              (.tip 1 [(1,688)]))))))))
                (cutAB 347 843000 662431
                  (cutAB 783 818001 681760
                    (cutAB 20 794000 689593
                      (.tip 1 [(1,17)])
                      (cutAD 421 800000 669444
                        (.tip 1 [(1,7)])
                        (cutAB 542 812002 685116
                          (cutAB 507 808000 686231
                            (.tip 1 [(1,7)])
                            (.tip 1 [(1,528)]))
                          (cutAD 439 814999 666756
                            (.tip 1 [(1,504)])
                            (.tip 1 [(1,681)])))))
                    (cutAD 435 818002 665997
                      (cutAD 412 810000 667817
                        (.tip 1 [(1,12)])
                        (.tip 1 [(1,681)]))
                      (cutAC 481 831499 690949
                        (cutAB 779 824000 676336
                          (cutAB 785 821001 678831
                            (.tip 1 [(1,681)])
                            (.tip 1 [(1,681)]))
                          (cutAC 695 825008 693885
                            (.tip 1 [(1,681)])
                            (.tip 1 [(1,359)])))
                        (cutAB 613 831499 670329
                          (.tip 1 [(1,356)])
                          (.tip 1 [(1,683)])))))
                  (cutAC 635 858000 664981
                    (cutAC 447 840500 685742
                      (cutAD 438 828014 664278
                        (.tip 1 [(1,681)])
                        (.tip 1 [(1,683)]))
                      (cutAD 404 842001 661583
                        (.tip 1 [(1,445)])
                        (.tip 1 [(1,692)])))
                    (cutAB 594 865999 639211
                      (.tip 1 [(1,705)])
                      (.tip 1 [(1,705)])))))))
          (cutAC 684 879024 635060
            (cutAD 433 813000 667327
              (cutAD 99 750184 676728
                (.tip 1 [(1,99)])
                (.tip 1 [(1,77)]))
              (cutAC 549 820000 697341
                (.tip 1 [(1,77)])
                (.tip 1 [(1,692)])))
            (cutAD 58 899907 649613
              (.tip 1 [(1,99)])
              (.tip 1 [(1,715)])))))
      (cutAB 760 673417 710849
        (cutBC 122 873259 487569
          (cutBC 230 812571 566825
            (.tip 1 [(1,757)])
            (.tip 1 [(1,762)]))
          (.tip 1 [(1,181)]))
        (cutAB 706 885455 593491
          (cutAD 436 822784 665024
            (.tip 1 [(1,99)])
            (cutAB 341 839574 665098
              (.tip 1 [(1,713)])
              (.tip 1 [(1,330)])))
          (cutAD 58 899907 649613
            (.tip 1 [(1,99)])
            (.tip 1 [(1,715)]))))))

private theorem totalChecked :
    ProductTree.inspect rows ⟨1,1,1,1⟩ 2870501
      ⟨999999,999999,999999,999999⟩ totalTree = true := by
  decide +kernel

private def weightedTree : Branch :=
  (cutBC 725 748768 627337
    (cutCD 89 608171 734656
      (cutAD 57 732125 686036
        (cutCD 136 532333 871137
          (cutCD 758 461329 887536
            (.tip 1 [(2,727),(2,98)])
            (.tip 1 [(2,742),(2,98)]))
          (cutAB 737 674406 710423
            (.tip 1 [(2,763),(2,98)])
            (.tip 1 [(2,719)])))
        (cutAB 842 857000 654010
          (.tip 1 [(2,98)])
          (.tip 1 [(2,738)])))
      (cutAC 52 729987 756036
        (cutBC 740 598881 852239
          (cutCD 734 842787 603480
            (cutCD 91 801895 672516
              (.tip 1 [(2,731),(1,80)])
              (.tip 1 [(2,723),(1,80)]))
            (cutAC 44 625141 894023
              (cutBC 62 537799 928259
                (.tip 1 [(2,747),(1,770)])
                (.tip 1 [(3,728)]))
              (.tip 1 [(1,733),(2,80)])))
          (cutBC 675 647666 778285
            (cutCD 69 792455 674001
              (cutCD 735 764817 693199
                (.tip 1 [(2,735),(1,67)])
                (.tip 1 [(2,731),(1,79)]))
              (cutCD 666 814735 646789
                (cutAC 80 711653 799586
                  (.tip 1 [(2,91),(1,81)])
                  (.tip 1 [(1,84),(2,80)]))
                (cutAC 74 694591 828162
                  (.tip 1 [(2,723),(1,679)])
                  (.tip 1 [(1,84),(2,80)]))))
            (cutBC 115 701452 721496
              (cutCD 677 736338 703497
                (cutCD 28 714500 724595
                  (.tip 1 [(2,99)])
                  (cutCD 31 728500 716504
                    (cutCD 29 725500 719662
                      (cutAD 15 722000 719325
                        (cutAB 35 720000 699871
                          (cutCD 171 722367 723480
                            (.tip 1 [(2,171),(1,724),(2,34)])
                            (.tip 1 [(3,724)]))
                          (cutCD 171 722367 723480
                            (.tip 1 [(2,171)])
                            (.tip 1 [(2,171)])))
                        (cutAD 37 724500 713977
                          (.tip 1 [(3,724),(2,16)])
                          (.tip 1 [(3,724),(2,99)])))
                      (cutAB 35 720000 699871
                        (cutCD 30 727000 717945
                          (.tip 1 [(3,724)])
                          (.tip 1 [(3,724)]))
                        (cutAD 16 723500 715888
                          (cutCD 30 727000 717945
                            (.tip 1 [(2,11)])
                            (cutAB 11 723000 699342
                              (.tip 1 [])
                              (.tip 1 [])))
                          (.tip 1 [(2,99)]))))
                    (cutBC 1 696665 731500
                      (cutCD 33 732500 713648
                        (cutCD 32 731000 714574
                          (.tip 1 [(2,99)])
                          (.tip 1 [(2,99)]))
                        (cutBC 24 693275 734500
                          (.tip 1 [(2,99)])
                          (cutBC 23 695395 732500
                            (.tip 1 [(2,99)])
                            (.tip 1 [(2,99)]))))
                      (cutAB 35 720000 699871
                        (cutBC 21 698935 730000
                          (.tip 1 [(3,0)])
                          (.tip 1 [(3,724)]))
                        (cutBC 0 698121 730500
                          (cutCD 6 730000 715283
                            (.tip 1 [(2,99)])
                            (cutCD 32 731000 714574
                              (cutAD 37 724500 713977
                                (.tip 1 [(2,36)])
                                (.tip 1 [(2,99)]))
                              (cutAD 37 724500 713977
                                (.tip 1 [])
                                (.tip 1 [(2,99)]))))
                          (cutAD 36 724000 714903
                            (cutCD 22 729500 715668
                              (cutAB 11 723000 699342
                                (.tip 1 [])
                                (cutAD 16 723500 715888
                                  (.tip 1 [])
                                  (.tip 1 [])))
                              (cutBC 21 698935 730000
                                (cutCD 6 730000 715283
                                  (.tip 1 [])
                                  (.tip 1 []))
                                (cutAB 11 723000 699342
                                  (.tip 1 [])
                                  (.tip 1 []))))
                            (cutAB 11 723000 699342
                              (.tip 1 [(3,21)])
                              (cutBC 21 698935 730000
                                (cutAD 37 724500 713977
                                  (.tip 1 [])
                                  (.tip 1 [(2,99)]))
                                (cutAD 37 724500 713977
                                  (.tip 1 [])
                                  (.tip 1 [(2,99)]))))))))))
                (cutBC 765 676637 753470
                  (cutBC 736 662514 771257
                    (.tip 1 [(3,736),(2,99)])
                    (cutCD 735 764562 693454
                      (cutCD 735 760545 697471
                        (.tip 1 [(3,761),(2,99)])
                        (cutBC 761 673996 757182
                          (.tip 1 [(2,735),(1,67)])
                          (.tip 1 [(3,761),(2,99)])))
                      (cutBC 761 673996 757182
                        (cutBC 27 671701 769500
                          (.tip 1 [(2,735),(1,67)])
                          (.tip 1 [(2,735),(1,67)]))
                        (.tip 1 [(3,761)]))))
                  (cutBC 26 680651 748000
                    (.tip 1 [(3,761),(2,99)])
                    (cutBC 24 693275 734500
                      (cutBC 25 688472 742000
                        (.tip 1 [(2,99)])
                        (.tip 1 [(2,99)]))
                      (.tip 1 [(3,724),(2,99)])))))
              (cutAB 760 673292 710972
                (cutBC 82 729275 694910
                  (.tip 1 [(2,150),(1,724),(2,737)])
                  (.tip 1 [(3,155)]))
                (cutAB 34 714500 701359
                  (cutCD 28 714500 724595
                    (cutBC 96 706896 713715
                      (.tip 1 [(2,150),(1,96)])
                      (.tip 1 [(2,150),(1,96),(2,98)]))
                    (cutBC 96 706415 714196
                      (.tip 1 [(3,724)])
                      (.tip 1 [(1,96),(2,98)])))
                  (cutCD 28 714500 724595
                    (.tip 1 [(2,99)])
                    (cutAD 16 723500 715888
                      (.tip 1 [(2,35)])
                      (.tip 1 [(2,99)]))))))))
        (cutAB 42 885875 592715
          (cutAB 34 714500 701359
            (cutBC 115 702265 720683
              (cutCD 31 728500 716504
                (cutCD 171 721577 724271
                  (.tip 1 [(2,150),(1,115)])
                  (.tip 1 [(3,724)]))
                (cutCD 677 736338 703497
                  (cutBC 1 696665 731500
                    (.tip 1 [(2,741),(1,23)])
                    (.tip 1 [(3,724)]))
                  (cutBC 25 688472 742000
                    (.tip 1 [(3,761)])
                    (.tip 1 [(3,732)]))))
              (cutBC 749 715344 703513
                (cutCD 28 714500 724595
                  (cutAB 98 706614 710087
                    (.tip 1 [(2,150),(1,749),(2,98)])
                    (cutBC 96 706896 713715
                      (.tip 1 [(2,150),(1,96)])
                      (.tip 1 [(2,150),(1,96),(2,98)])))
                  (cutBC 96 706896 713715
                    (.tip 1 [(3,96)])
                    (.tip 1 [(1,749),(2,98)])))
                (cutAB 737 672223 712606
                  (.tip 1 [(3,155)])
                  (.tip 1 [(2,150),(2,98)]))))
            (cutAD 99 750184 676728
              (cutCD 31 728500 716504
                (cutCD 28 714500 724595
                  (.tip 1 [(2,99)])
                  (cutCD 29 725500 719662
                    (cutAD 15 722000 719325
                      (cutAB 35 720000 699871
                        (cutCD 171 722367 723480
                          (.tip 1 [(2,171),(1,724)])
                          (.tip 1 [(3,724)]))
                        (cutCD 171 722367 723480
                          (.tip 1 [(2,171)])
                          (.tip 1 [(2,171)])))
                      (cutAD 37 724500 713977
                        (.tip 1 [(3,724),(2,16)])
                        (.tip 1 [(3,724),(2,99)])))
                    (cutAB 35 720000 699871
                      (cutCD 30 727000 717945
                        (.tip 1 [(3,724)])
                        (.tip 1 [(3,724)]))
                      (cutAD 16 723500 715888
                        (cutCD 30 727000 717945
                          (.tip 1 [(2,11)])
                          (cutAB 11 723000 699342
                            (.tip 1 [])
                            (.tip 1 [])))
                        (.tip 1 [(2,99)])))))
                (cutBC 26 680651 748000
                  (cutCD 741 736679 703360
                    (.tip 1 [(2,99)])
                    (.tip 1 [(3,761),(2,99)]))
                  (cutCD 677 736338 703497
                    (cutBC 23 695395 732500
                      (cutCD 33 732500 713648
                        (.tip 1 [(2,99)])
                        (cutBC 24 693275 734500
                          (.tip 1 [(2,99)])
                          (.tip 1 [(2,99)])))
                      (cutBC 0 698121 730500
                        (cutCD 32 731000 714574
                          (cutCD 6 730000 715283
                            (.tip 1 [(2,99)])
                            (cutAD 37 724500 713977
                              (.tip 1 [(2,36)])
                              (.tip 1 [(2,99)])))
                          (cutBC 1 696665 731500
                            (.tip 1 [(2,99)])
                            (cutAD 37 724500 713977
                              (.tip 1 [])
                              (.tip 1 [(2,99)]))))
                        (cutAB 35 720000 699871
                          (cutCD 22 729500 715668
                            (.tip 1 [(3,724)])
                            (.tip 1 [(3,724)]))
                          (cutAD 36 724000 714903
                            (cutCD 22 729500 715668
                              (cutAB 11 723000 699342
                                (.tip 1 [])
                                (cutAD 16 723500 715888
                                  (.tip 1 [])
                                  (.tip 1 [])))
                              (cutBC 21 698935 730000
                                (cutCD 6 730000 715283
                                  (.tip 1 [])
                                  (.tip 1 []))
                                (cutAB 11 723000 699342
                                  (.tip 1 [])
                                  (.tip 1 []))))
                            (cutAB 11 723000 699342
                              (.tip 1 [(3,21)])
                              (cutBC 21 698935 730000
                                (cutAD 37 724500 713977
                                  (.tip 1 [])
                                  (.tip 1 [(2,99)]))
                                (cutAD 37 724500 713977
                                  (.tip 1 [])
                                  (.tip 1 [(2,99)]))))))))
                    (cutBC 24 693275 734500
                      (cutBC 25 688472 742000
                        (.tip 1 [(2,99)])
                        (.tip 1 [(2,99)]))
                      (.tip 1 [(3,724),(2,99)])))))
              (cutAC 543 810000 701058
                (cutAC 43 753928 730859
                  (cutBC 26 680651 748000
                    (.tip 1 [(3,761),(2,99)])
                    (cutBC 24 693275 734500
                      (cutBC 25 688472 742000
                        (cutAC 754 747613 743222
                          (.tip 1 [])
                          (.tip 1 [(2,800)]))
                        (.tip 1 [(2,99)]))
                      (cutBC 0 698121 730500
                        (.tip 1 [(3,1),(2,99)])
                        (.tip 1 [(3,724),(2,99)]))))
                  (cutAC 682 791477 712812
                    (cutAB 40 772500 693392
                      (cutAB 38 762000 697226
                        (cutAB 11 723000 699342
                          (.tip 1 [(3,724)])
                          (cutBC 21 698935 730000
                            (.tip 1 [(3,0),(2,99)])
                            (.tip 1 [(2,99)])))
                        (cutAB 39 764000 696386
                          (.tip 1 [(2,99)])
                          (cutAC 77 768587 728250
                            (.tip 1 [(2,77)])
                            (cutAC 77 770152 726685
                              (.tip 1 [(2,77)])
                              (.tip 1 [(2,77)])))))
                      (cutAC 691 775260 720183
                        (.tip 1 [(2,77)])
                        (cutAC 54 786100 717125
                          (.tip 1 [(2,691)])
                          (cutAD 419 788000 673369
                            (.tip 1 [(2,99)])
                            (.tip 1 [(2,510)])))))
                    (cutAB 505 794000 691653
                      (cutAB 40 772500 693392
                        (.tip 1 [(2,35)])
                        (.tip 1 [(2,682)]))
                      (cutAD 421 800000 669444
                        (.tip 1 [(2,682)])
                        (cutAC 826 802999 707814
                          (.tip 1 [(2,76)])
                          (.tip 1 [(2,688)]))))))
                (cutAB 616 837000 666578
                  (cutAB 507 808000 686231
                    (cutAB 505 794000 691653
                      (.tip 1 [(2,35)])
                      (.tip 1 [(2,118)]))
                    (cutAB 384 823219 676948
                      (.tip 1 [(2,681)])
                      (.tip 1 [(2,681)])))
                  (cutAC 646 850000 677585
                    (.tip 1 [(2,683)])
                    (.tip 1 [(2,705)]))))))
          (cutAC 652 854000 672054
            (cutAC 682 791477 712812
              (.tip 1 [(2,99)])
              (.tip 1 [(2,99)]))
            (cutAC 680 913140 602359
              (.tip 1 [(2,99)])
              (.tip 1 [(2,738)]))))))
    (cutAB 760 672704 711560
      (cutBC 105 907820 428298
        (cutCD 240 461531 887258
          (cutCD 262 410978 930752
            (.tip 1 [(2,767)])
            (.tip 1 [(1,261),(2,768)]))
          (cutBC 726 827435 539416
            (cutCD 752 582699 812647
              (cutABD 202 623017 791511 824681
                (cutCD 157 558087 850339
                  (.tip 1 [(1,184),(2,127)])
                  (.tip 1 [(1,188),(2,277)]))
                (.tip 1 [(2,127)])
                (cutBC 230 812542 566854
                  (.tip 1 [(1,153),(2,212)])
                  (.tip 1 [(1,185),(2,212)])))
              (cutBC 71 799122 587959
                (cutCD 95 601406 773751
                  (.tip 1 [(2,241),(1,175),(2,98)])
                  (.tip 1 [(3,757)]))
                (cutBC 229 811212 569041
                  (.tip 1 [(2,752),(1,153),(2,98)])
                  (.tip 1 [(1,234),(2,203)]))))
            (cutABD 282 551548 828500 785000
              (.tip 1 [(1,156),(2,269)])
              (.tip 1 [(1,726),(2,716)])
              (cutBC 268 868689 501372
                (.tip 1 [(1,160),(2,762)])
                (.tip 1 [(1,156),(2,762)])))))
        (cutBD 296 927932 799579
          (.tip 1 [(1,104),(2,767)])
          (.tip 1 [(2,181),(1,748)])))
      (cutAD 57 732125 686036
        (cutCD 70 548887 855659
          (.tip 1 [(2,764)])
          (.tip 1 [(2,763),(2,98)]))
        (cutAB 586 872000 625950
          (.tip 1 [(2,713)])
          (.tip 1 [(2,738)])))))

private theorem weightedChecked :
    ProductTree.inspect rows ⟨2,3,3,2⟩ 7167501
      ⟨999999,999999,999999,999999⟩ weightedTree = true := by
  decide +kernel

private theorem unpack (x : Quad) (h : Quad.dot ⟨2,3,3,2⟩ x < 7167501) :
    2*x.sum + x.b + x.c ≤ 7167500 := by
  simp only [Quad.dot] at h
  unfold Quad.sum
  omega

theorem upper {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n) (hlarge : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w) :
    let x := levels n
    x.sum ≤ 2870500 ∧ 2*x.sum + x.b + x.c ≤ 7167500 := by
  have hv := validRows hn hlarge hin
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hin.hn14)
  have ht := ProductTree.sound hv hm totalChecked
  have hw := ProductTree.sound hv hm weightedChecked
  dsimp only
  constructor
  · simpa only [Quad.sum, Quad.dot, one_mul] using Nat.le_of_lt_succ ht
  · exact unpack _ hw

end HighSharper

theorem sharper5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    let x := levels n
    x.sum ≤ 2870500 ∧ 2*x.sum + x.b + x.c ≤ 7167500 := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact HighSharper.upper (triple_large hij hj hbad (Or.inr (Or.inl hr)))
    (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

end Erdos699.Peaks.Eight.PeakBoundary
