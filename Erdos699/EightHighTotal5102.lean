module

public import Erdos699.EightMoreMass
public import Erdos699.EightNeighbor35Second
public import Erdos699.EightNeighbor57Third
public import Erdos699.EightNeighbor57Fourth

public import Erdos699.EightHighPair27
public import Erdos699.EightNeighbor57Second
public import Erdos699.EightOrd0162Prices

/-!
# Global bounds on the four levels at the larger height

Both trees start with the full box. They combine the prices for 2 and 3
and for 2 and 7 with the earlier determinant inequalities.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PeakBoundary
open Nine Nine.Combine ProductTree Hk.Neighbors

set_option Elab.async false
set_option exponentiation.threshold 2000000000
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000

namespace HighTotal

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
   cap57 725286 711500,
   cap57 721749 724000,
   cap57 719662 725500,
   cap57 716957 728000,
   cap57 713648 732500,
   ⟨⟨1,1,0,0⟩,⟨784500,696778,0,0⟩,784500+696778⟩,
   ⟨⟨1,1,0,0⟩,⟨785500,696240,0,0⟩,785500+696240⟩,
   ⟨⟨1,1,0,0⟩,⟨715000,701195,0,0⟩,715000+701195⟩,
   ⟨⟨1,1,0,0⟩,⟨723000,699342,0,0⟩,723000+699342⟩,
   ⟨⟨1,1,0,0⟩,⟨730000,698839,0,0⟩,730000+698839⟩,
   ⟨⟨1,0,0,1⟩,⟨766000,0,0,674494⟩,766000+674494⟩,
   ⟨⟨1,0,0,1⟩,⟨773000,0,0,671898⟩,773000+671898⟩,
   ⟨⟨1,0,0,1⟩,⟨780500,0,0,670382⟩,780500+670382⟩,
   ⟨⟨1,0,0,1⟩,⟨785000,0,0,670043⟩,785000+670043⟩,
   cap35 698935 730000,
   cap35 697367 731000,
   cap35 695395 732500,
   cap35 691581 736500,
   cap35 688280 742500,
   cap35 684288 745500,
   cap35 680058 748500,
   cap35 671819 764000,
   cap57 692025 762000,
   cap57 686663 768500,
   cap57 685737 770000,
   cap57 685173 771000,
   cap57 724491 715000,
   cap57 721004 724500,
   cap57 717437 727500,
   cap57 716075 729000,
   cap57 715668 729500,
   cap57 714919 730500,
   cap57 713114 733500,
   ⟨⟨1,1,0,0⟩,⟨716000,700885,0,0⟩,716000+700885⟩,
   ⟨⟨1,1,0,0⟩,⟨721000,699673,0,0⟩,721000+699673⟩]

private def rows : List Row := extra ++ fullTable

private theorem validRows {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n) (hlarge : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w) : ProductTree.Valid rows (levels n) := by
  have hp := (Hk.pole_prices hin).h23e
  have hq := (Ord0162.proved_prices hin).h46
  have h23 := Hk.HighPair.price23 hlarge hin
  have h27 := Hk.HighPair.price27 hlarge hin
  have he : ProductTree.Valid extra (levels n) := by
    unfold ProductTree.Valid extra
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨at35 (corner35 hn hin (by decide +kernel)),
      at57 (third_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      Hk.cut23 (a:=784500) (b:=696778) (by decide) hp (by decide +kernel),
      Hk.cut23 (a:=785500) (b:=696240) (by decide) hq (by decide +kernel),
      Hk.cut23 (a:=715000) (b:=701195) (by decide) h23 (by decide +kernel),
      Hk.cut23 (a:=723000) (b:=699342) (by decide) h23 (by decide +kernel),
      Hk.cut23 (a:=730000) (b:=698839) (by decide) h23 (by decide +kernel),
      Hk.cut27 (a:=766000) (d:=674494) (by decide) h27 (by decide +kernel),
      Hk.cut27 (a:=773000) (d:=671898) (by decide) h27 (by decide +kernel),
      Hk.cut27 (a:=780500) (d:=670382) (by decide) h27 (by decide +kernel),
      Hk.cut27 (a:=785000) (d:=670043) (by decide) h27 (by decide +kernel),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (corner35 hn hin (by decide +kernel)),
      at35 (second_corner35 hn hin (by decide +kernel)),
      at35 (second_corner35 hn hin (by decide +kernel)),
      at35 (second_corner35 hn hin (by decide +kernel)),
      at57 (second_corner57 hn hin (by decide +kernel)),
      at57 (second_corner57 hn hin (by decide +kernel)),
      at57 (second_corner57 hn hin (by decide +kernel)),
      at57 (second_corner57 hn hin (by decide +kernel)),
      at57 (third_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      Hk.cut23 (a:=716000) (b:=700885) (by decide) h23 (by decide +kernel),
      Hk.cut23 (a:=721000) (b:=699673) (by decide) h23 (by decide +kernel),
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
  (cutCD 84 608171 734653
    (cutAB 755 673417 710849
      (cutBC 100 907819 428298
        (cutCD 257 410978 930752
          (.tip 1 [(1,762)])
          (cutBC 721 828470 538381
            (cutCD 753 461631 887234
              (.tip 1 [(1,711)])
              (cutCD 747 582699 812647
                (cutABD 202 620755 787097 827774
                  (cutCD 159 550806 855341
                    (.tip 1 [(1,122)])
                    (.tip 1 [(1,272)]))
                  (cutCD 134 564231 842164
                    (cutCD 231 539550 861506
                      (.tip 1 [(1,122)])
                      (.tip 1 [(1,125)]))
                    (cutAB 493 660000 767167
                      (.tip 1 [(1,118),(1,802)])
                      (.tip 1 [(1,118),(1,93)])))
                  (cutAB 488 655719 797577
                    (cutBC 225 812571 566825
                      (cutCD 745 578999 820948
                        (.tip 1 [(1,207)])
                        (.tip 1 [(1,207)]))
                      (.tip 1 [(1,198)]))
                    (cutAB 802 659000 774378
                      (.tip 1 [(1,208)])
                      (.tip 1 [(1,746),(1,93)]))))
                (cutBC 725 801914 584834
                  (cutCD 164 595315 790240
                    (.tip 1 [(1,236),(1,93)])
                    (.tip 1 [(1,164),(1,93)]))
                  (cutAB 483 654188 805988
                    (.tip 1 [(1,198)])
                    (.tip 1 [(1,747),(1,93)])))))
            (cutABD 276 569717 822250 785000
              (cutCD 753 461631 887234
                (.tip 1 [(1,108)])
                (.tip 1 [(1,108)]))
              (cutABD 116 592333 750752 859254
                (.tip 1 [(1,711)])
                (.tip 1 [(1,126)])
                (cutAB 484 655093 800488
                  (.tip 1 [(1,272)])
                  (.tip 1 [(1,125)])))
              (cutBC 290 870201 500636
                (.tip 1 [(1,757)])
                (.tip 1 [(1,757)])))))
        (cutBD 107 911497 812499
          (cutAD 254 555290 943492
            (.tip 1 [(1,108)])
            (.tip 1 [(1,762)]))
          (cutAB 95 569605 932531
            (.tip 1 [(1,176)])
            (.tip 1 [(1,200)]))))
      (cutAD 52 732125 686036
        (cutCD 753 461631 887234
          (.tip 1 [(1,759)])
          (cutCD 172 573982 830483
            (.tip 1 [(1,714)])
            (.tip 1 [(1,758),(1,93)])))
        (cutAB 582 880000 615386
          (.tip 1 [(1,708)])
          (.tip 1 [(1,733)]))))
    (cutBC 720 748768 627337
      (cutAC 47 729987 756036
        (cutCD 729 842787 603479
          (cutBC 670 647666 778285
            (cutCD 63 771529 685762
              (cutCD 736 736679 703360
                (.tip 1 [(1,94)])
                (.tip 1 [(1,730)]))
              (cutCD 706 812523 651309
                (.tip 1 [(1,717)])
                (.tip 1 [(1,718)])))
            (cutCD 736 736679 703360
              (cutBC 92 706557 713852
                (cutCD 1 711500 725286
                  (cutAB 8 715000 701195
                    (.tip 1 [(1,145)])
                    (.tip 1 [(1,94)]))
                  (cutCD 4 728000 716957
                    (cutAB 8 715000 701195
                      (cutBC 719 701050 722469
                        (.tip 1 [(1,166)])
                        (.tip 1 [(1,719)]))
                      (cutCD 2 724000 721749
                        (cutAB 9 723000 699342
                          (cutCD 166 722281 723567
                            (.tip 1 [(1,166)])
                            (.tip 1 [(1,719)]))
                          (cutCD 166 722281 723567
                            (.tip 1 [(1,94)])
                            (.tip 1 [(1,94)])))
                        (cutCD 3 725500 719662
                          (cutAB 9 723000 699342
                            (.tip 1 [(1,719)])
                            (.tip 1 [(1,94)]))
                          (cutAB 9 723000 699342
                            (.tip 1 [(1,719)])
                            (.tip 1 [(1,94)])))))
                    (cutBC 0 698121 730500
                      (cutCD 5 732500 713648
                        (.tip 1 [(1,94)])
                        (cutAD 94 724901 702011
                          (.tip 1 [(1,736)])
                          (.tip 1 [(1,94)])))
                      (cutBC 719 701050 722469
                        (cutAB 9 723000 699342
                          (.tip 1 [(1,719)])
                          (.tip 1 [(1,94)]))
                        (.tip 1 [(1,719),(1,94)])))))
                (cutAB 8 715000 701195
                  (cutAB 732 674406 710423
                    (.tip 1 [(1,150)])
                    (.tip 1 [(1,145),(1,93)]))
                  (cutCD 1 711500 725286
                    (.tip 1 [(1,94)])
                    (.tip 1 [(1,94)]))))
              (cutBC 719 701050 722469
                (cutBC 760 676436 753671
                  (cutCD 730 766470 691545
                    (.tip 1 [(1,756),(1,94)])
                    (.tip 1 [(1,731)]))
                  (.tip 1 [(1,727),(1,94)]))
                (.tip 1 [(1,93)]))))
          (cutBC 735 598881 852239
            (cutAC 39 625141 894023
              (.tip 1 [(1,723)])
              (.tip 1 [(1,75)]))
            (cutBC 731 662514 771257
              (.tip 1 [(1,674)])
              (.tip 1 [(1,93)]))))
        (cutAB 37 885875 592715
          (cutAD 94 750184 676728
            (cutAB 755 673417 710847
              (cutBC 92 706557 713852
                (.tip 1 [(1,727)])
                (.tip 1 [(1,150)]))
              (cutCD 736 734909 705130
                (cutCD 1 711500 725286
                  (cutAB 8 715000 701195
                    (.tip 1 [(1,145),(1,93)])
                    (.tip 1 [(1,94)]))
                  (cutBC 719 701050 722469
                    (cutCD 4 728000 716957
                      (cutCD 2 724000 721749
                        (cutAB 9 723000 699342
                          (cutCD 166 722281 723567
                            (.tip 1 [(1,166)])
                            (.tip 1 [(1,166)]))
                          (cutCD 166 722281 723567
                            (.tip 1 [(1,94)])
                            (.tip 1 [(1,94)])))
                        (cutCD 3 725500 719662
                          (cutAB 9 723000 699342
                            (.tip 1 [(1,719)])
                            (.tip 1 [(1,94)]))
                          (cutAB 9 723000 699342
                            (.tip 1 [(1,719)])
                            (.tip 1 [(1,94)]))))
                      (cutBC 0 698121 730500
                        (cutCD 5 732500 713648
                          (.tip 1 [(1,94)])
                          (.tip 1 [(1,94)]))
                        (cutAB 9 723000 699342
                          (.tip 1 [(1,719)])
                          (.tip 1 [(1,94)]))))
                    (cutAB 8 715000 701195
                      (.tip 1 [(1,166),(1,93)])
                      (cutAB 9 723000 699342
                        (.tip 1 [(1,166)])
                        (.tip 1 [(1,94)])))))
                (cutBC 0 698121 730500
                  (cutBC 756 678375 752803
                    (.tip 1 [(1,756),(1,94)])
                    (.tip 1 [(1,727),(1,94)]))
                  (.tip 1 [(1,162),(1,94)]))))
            (cutAB 9 723000 699342
              (.tip 1 [(1,93)])
              (cutAC 814 812000 699900
                (cutAC 686 775260 720183
                  (cutAC 38 753928 730859
                    (cutAC 749 747613 743222
                      (.tip 1 [(1,727)])
                      (.tip 1 [(1,727),(1,94)]))
                    (cutAD 12 773000 671898
                      (cutAD 11 766000 674494
                        (cutAB 10 730000 698839
                          (.tip 1 [(1,0)])
                          (.tip 1 [(1,72)]))
                        (cutAB 10 730000 698839
                          (.tip 1 [(1,0)])
                          (.tip 1 [(1,72)])))
                      (cutAC 72 770619 726218
                        (.tip 1 [(1,72)])
                        (.tip 1 [(1,686)]))))
                  (cutAD 13 780500 670382
                    (cutAD 12 773000 671898
                      (.tip 1 [(1,10)])
                      (.tip 1 [(1,10)]))
                    (cutAC 677 793061 711228
                      (cutAB 508 786001 695939
                        (cutAB 311 784000 697050
                          (cutAB 656 782833 697700
                            (cutAB 308 782000 698176
                              (.tip 1 [(1,10)])
                              (.tip 1 [(1,686)]))
                            (.tip 1 [(1,686)]))
                          (cutAB 768 785000 696508
                            (cutAB 6 784500 696778
                              (.tip 1 [(1,686)])
                              (.tip 1 [(1,686)]))
                            (cutAD 14 785000 670043
                              (.tip 1 [(1,686)])
                              (cutAB 7 785500 696240
                                (.tip 1 [(1,686)])
                                (.tip 1 [(1,494)])))))
                        (cutAC 49 786100 717125
                          (cutAD 14 785000 670043
                            (.tip 1 [(1,686)])
                            (.tip 1 [(1,686)]))
                          (cutAB 512 789577 693906
                            (cutAB 510 788002 694777
                              (.tip 1 [(1,509)])
                              (.tip 1 [(1,511)]))
                            (cutAB 524 791004 693148
                              (.tip 1 [(1,498)])
                              (.tip 1 [(1,677)])))))
                      (cutAB 807 797000 690280
                        (cutAB 514 790750 693281
                          (.tip 1 [(1,6)])
                          (.tip 1 [(1,500)]))
                        (cutAC 816 806000 704253
                          (cutAB 804 803000 687886
                            (cutAB 811 800001 689025
                              (.tip 1 [(1,496)])
                              (.tip 1 [(1,71)]))
                            (cutAC 71 802549 708175
                              (.tip 1 [(1,71)])
                              (.tip 1 [(1,495)])))
                          (cutAB 522 806000 686857
                            (.tip 1 [(1,495)])
                            (.tip 1 [(1,683)])))))))
                (cutAB 334 844000 661719
                  (cutAB 778 818001 681760
                    (cutAB 812 801500 688442
                      (cutAB 500 794000 691653
                        (.tip 1 [(1,6)])
                        (.tip 1 [(1,496)]))
                      (cutAD 416 800000 669444
                        (.tip 1 [(1,11)])
                        (cutAB 527 814003 684627
                          (.tip 1 [(1,113)])
                          (.tip 1 [(1,676)]))))
                    (cutAD 430 818002 665997
                      (cutAD 407 810000 667817
                        (.tip 1 [(1,11)])
                        (.tip 1 [(1,676)]))
                      (cutAC 476 831499 690949
                        (cutAB 354 826000 674875
                          (cutAB 351 822000 677956
                            (.tip 1 [(1,676)])
                            (.tip 1 [(1,676)]))
                          (.tip 1 [(1,676)]))
                        (cutAB 597 832000 669943
                          (.tip 1 [(1,351)])
                          (.tip 1 [(1,678)])))))
                  (cutAC 630 858000 664981
                    (cutAC 442 840500 685742
                      (cutAD 433 828014 664278
                        (.tip 1 [(1,676)])
                        (.tip 1 [(1,678)]))
                      (cutAD 399 842001 661583
                        (.tip 1 [(1,440)])
                        (.tip 1 [(1,687)])))
                    (cutAB 589 865999 639211
                      (.tip 1 [(1,700)])
                      (.tip 1 [(1,700)])))))))
          (cutAC 679 879024 635060
            (cutAD 426 814500 666894
              (cutAD 94 750184 676728
                (.tip 1 [(1,94)])
                (.tip 1 [(1,72)]))
              (cutAC 544 820000 697341
                (.tip 1 [(1,72)])
                (.tip 1 [(1,687)])))
            (cutAD 53 899907 649613
              (.tip 1 [(1,94)])
              (.tip 1 [(1,710)])))))
      (cutAB 755 673417 710849
        (cutBC 761 871348 491261
          (cutBC 225 812542 566854
            (.tip 1 [(1,752)])
            (.tip 1 [(1,757)]))
          (.tip 1 [(1,176)]))
        (cutAB 701 885455 593491
          (cutAD 429 817249 666177
            (.tip 1 [(1,94)])
            (.tip 1 [(1,708)]))
          (cutAD 53 899907 649613
            (.tip 1 [(1,94)])
            (.tip 1 [(1,710)]))))))

private theorem totalChecked :
    ProductTree.inspect rows ⟨1,1,1,1⟩ 2872501
      ⟨999999,999999,999999,999999⟩ totalTree = true := by
  decide +kernel

private def weightedTree : Branch :=
  (cutBC 720 748769 627337
    (cutCD 84 608171 734653
      (cutAD 94 724904 702011
        (cutCD 131 532333 871137
          (.tip 1 [(58,722),(33,93)])
          (.tip 1 [(58,758),(33,93)]))
        (.tip 1 [(33,733)]))
      (cutAC 47 729987 756036
        (cutBC 735 598843 852278
          (cutCD 729 842787 603480
            (cutCD 86 802682 671729
              (.tip 1 [(58,726),(33,75)])
              (.tip 1 [(58,718),(33,75)]))
            (cutAC 40 545736 943750
              (cutBC 764 525425 943425
                (.tip 1 [(58,742),(33,765)])
                (.tip 1 [(14,742),(77,723)]))
              (cutAC 44 632344 889157
                (cutBC 56 554866 913469
                  (.tip 1 [(58,742),(33,764)])
                  (.tip 1 [(14,739),(77,728)]))
                (.tip 1 [(58,728),(33,75)]))))
          (cutBC 670 647666 778285
            (cutCD 64 792455 674001
              (cutCD 23 762000 692025
                (.tip 1 [(25,730),(33,94)])
                (.tip 1 [(58,726),(33,74)]))
              (cutCD 661 814735 646789
                (cutBC 79 638770 797369
                  (cutAC 76 707131 806447
                    (.tip 1 [(58,86),(33,76)])
                    (.tip 1 [(58,86),(33,75)]))
                  (.tip 1 [(58,79),(33,75)]))
                (cutAC 70 698608 821438
                  (cutBC 707 618097 833816
                    (.tip 1 [(58,718),(33,69)])
                    (.tip 1 [(58,89),(33,653)]))
                  (cutAC 73 703789 809877
                    (.tip 1 [(77,79),(14,70)])
                    (.tip 1 [(58,79),(33,75)])))))
            (cutBC 110 701452 721496
              (cutCD 672 736338 703497
                (cutCD 3 725500 719662
                  (cutCD 27 715000 724491
                    (.tip 1 [(25,145),(33,94)])
                    (cutAB 35 721000 699673
                      (cutCD 28 724500 721004
                        (.tip 1 [(58,166),(33,719),(33,34)])
                        (.tip 1 [(77,719)]))
                      (cutCD 28 724500 721004
                        (.tip 1 [(25,166),(33,94)])
                        (.tip 1 [(33,94)]))))
                  (cutBC 17 695395 732500
                    (cutCD 32 730500 714919
                      (.tip 1 [(25,29),(33,94)])
                      (cutCD 33 733500 713114
                        (.tip 1 [(33,94)])
                        (cutCD 736 734909 705130
                          (.tip 1 [(25,736),(33,94)])
                          (.tip 1 [(25,736),(33,94)]))))
                    (cutCD 30 729000 716075
                      (cutCD 29 727500 717437
                        (cutAB 35 721000 699673
                          (.tip 1 [(77,719)])
                          (.tip 1 [(33,94)]))
                        (cutAB 35 721000 699673
                          (.tip 1 [(77,719)])
                          (.tip 1 [(33,94)])))
                      (cutBC 15 698935 730000
                        (cutBC 16 697367 731000
                          (cutCD 32 730500 714919
                            (.tip 1 [(25,31),(33,94)])
                            (.tip 1 [(33,94)]))
                          (cutCD 32 730500 714919
                            (.tip 1 [(25,31),(33,94)])
                            (.tip 1 [(33,94)])))
                        (cutAB 35 721000 699673
                          (.tip 1 [(14,31),(77,719)])
                          (cutCD 31 729500 715668
                            (.tip 1 [(33,94)])
                            (.tip 1 [(33,94)])))))))
                (cutBC 760 674806 755300
                  (cutCD 24 768500 686663
                    (cutCD 23 762000 692025
                      (cutCD 730 759722 698293
                        (cutCD 736 736679 703360
                          (.tip 1 [(25,736),(33,94)])
                          (.tip 1 [(14,730),(77,756),(33,94)]))
                        (.tip 1 [(58,730),(33,756)]))
                      (cutBC 22 671819 764000
                        (.tip 1 [(58,730),(33,62)])
                        (.tip 1 [(77,756),(14,62)])))
                    (cutBC 22 671819 764000
                      (cutCD 26 771000 685173
                        (cutCD 25 770000 685737
                          (.tip 1 [(33,62)])
                          (cutAC 62 729884 756326
                            (.tip 1 [])
                            (.tip 1 [])))
                        (cutBC 731 662514 771257
                          (.tip 1 [(77,731),(14,74)])
                          (.tip 1 [(58,731),(33,62)])))
                      (.tip 1 [(77,756),(14,62)])))
                  (cutBC 21 680058 748500
                    (.tip 1 [(14,736),(77,756),(33,94)])
                    (cutBC 19 688280 742500
                      (cutBC 20 684288 745500
                        (.tip 1 [(25,736),(33,94)])
                        (.tip 1 [(25,736),(33,94)]))
                      (cutBC 18 691581 736500
                        (.tip 1 [(25,736),(33,94)])
                        (.tip 1 [(14,672),(77,719),(33,94)]))))))
              (cutBC 744 715344 703513
                (cutBC 92 706556 713853
                  (cutCD 27 715000 724491
                    (cutAB 34 716000 700885
                      (.tip 1 [(58,145),(33,91)])
                      (.tip 1 [(25,145),(33,94)]))
                    (cutAB 34 716000 700885
                      (.tip 1 [(77,719)])
                      (.tip 1 [(33,94)])))
                  (cutAB 34 716000 700885
                    (cutAB 732 674406 710423
                      (.tip 1 [(47,145),(44,744),(33,732)])
                      (cutAB 93 707326 709374
                        (.tip 1 [(58,145),(33,91),(33,93)])
                        (cutCD 145 699137 733534
                          (.tip 1 [(58,145),(33,93)])
                          (.tip 1 [(14,145),(77,91)]))))
                    (.tip 1 [(25,145),(33,94)])))
                (cutAB 732 672223 712606
                  (cutBC 77 733550 690635
                    (.tip 1 [(14,145),(77,77)])
                    (.tip 1 [(14,84),(77,150)]))
                  (.tip 1 [(25,145),(33,94)]))))))
        (cutAC 679 878804 635280
          (cutAB 34 716000 700885
            (cutBC 92 706556 713853
              (cutCD 672 736241 703594
                (cutCD 3 725500 719662
                  (cutCD 27 715000 724491
                    (.tip 1 [(58,145),(33,91)])
                    (cutBC 110 701622 721326
                      (.tip 1 [(58,166),(33,719)])
                      (.tip 1 [(77,719)])))
                  (cutBC 16 697367 731000
                    (cutCD 32 730500 714919
                      (.tip 1 [(58,29)])
                      (.tip 1 [(58,736),(33,17)]))
                    (cutBC 719 701050 722469
                      (cutCD 30 729000 716075
                        (.tip 1 [(14,29),(77,719)])
                        (.tip 1 [(14,31),(77,15)]))
                      (.tip 1 [(77,719)]))))
                (cutBC 20 684288 745500
                  (.tip 1 [(14,736),(77,756)])
                  (cutBC 17 695395 732500
                    (.tip 1 [(14,736),(77,727)])
                    (.tip 1 [(77,162)]))))
              (cutBC 744 715344 703513
                (cutAB 732 674406 710423
                  (.tip 1 [(47,145),(44,744),(33,732)])
                  (cutAB 93 707326 709374
                    (.tip 1 [(58,145),(33,91),(33,93)])
                    (cutCD 145 699137 733534
                      (.tip 1 [(58,145),(33,93)])
                      (.tip 1 [(14,145),(77,91)]))))
                (cutBC 77 733550 690635
                  (.tip 1 [(47,145),(44,77),(33,93)])
                  (.tip 1 [(47,84),(44,150),(33,93)]))))
            (cutAD 94 750184 676728
              (cutCD 30 729000 716075
                (cutCD 27 715000 724491
                  (.tip 1 [(25,145),(33,94)])
                  (cutCD 3 725500 719662
                    (cutAB 35 721000 699673
                      (cutCD 28 724500 721004
                        (.tip 1 [(58,166)])
                        (.tip 1 []))
                      (cutCD 28 724500 721004
                        (.tip 1 [(25,166),(33,94)])
                        (.tip 1 [(33,94)])))
                    (cutCD 29 727500 717437
                      (cutAB 35 721000 699673
                        (.tip 1 [])
                        (.tip 1 [(33,94)]))
                      (cutAB 35 721000 699673
                        (.tip 1 [])
                        (.tip 1 [(33,94)])))))
                (cutCD 672 736338 703497
                  (cutBC 17 695395 732500
                    (cutCD 33 733500 713114
                      (.tip 1 [(25,31),(33,94)])
                      (cutCD 736 734909 705130
                        (.tip 1 [(25,736),(33,94)])
                        (.tip 1 [(25,736),(33,94)])))
                    (cutBC 16 697367 731000
                      (cutCD 32 730500 714919
                        (.tip 1 [(25,31),(33,94)])
                        (.tip 1 [(33,94)]))
                      (cutBC 15 698935 730000
                        (cutCD 32 730500 714919
                          (.tip 1 [(25,31),(33,94)])
                          (.tip 1 [(33,94)]))
                        (cutAB 35 721000 699673
                          (.tip 1 [(58,31)])
                          (cutCD 31 729500 715668
                            (.tip 1 [(33,94)])
                            (.tip 1 [(33,94)]))))))
                  (cutBC 21 680058 748500
                    (.tip 1 [(14,736),(77,756),(33,94)])
                    (cutBC 19 688280 742500
                      (cutBC 20 684288 745500
                        (.tip 1 [(25,736),(33,94)])
                        (.tip 1 [(25,736),(33,94)]))
                      (cutBC 18 691581 736500
                        (.tip 1 [(25,736),(33,94)])
                        (.tip 1 [(14,672),(77,15),(33,94)]))))))
              (cutAC 677 791477 712812
                (cutAC 38 753928 730859
                  (cutBC 19 688280 742500
                    (.tip 1 [(77,756),(19,94),(14,749)])
                    (.tip 1 [(77,727),(33,94)]))
                  (.tip 1 [(58,15),(33,72)]))
                (cutAB 379 823219 676948
                  (.tip 1 [(33,683)])
                  (.tip 1 [(33,700)])))))
          (cutAB 776 827000 674199
            (.tip 1 [(47,84),(44,705),(33,93)])
            (.tip 1 [(25,84),(33,733)])))))
    (cutAB 755 672704 711560
      (cutBC 292 894979 450825
        (cutCD 235 461531 887257
          (cutCD 257 410978 930752
            (.tip 1 [(25,722),(33,762)])
            (.tip 1 [(25,153),(19,292),(33,763)]))
          (cutBC 721 827435 539416
            (cutCD 747 582699 812647
              (cutCD 152 558748 849678
                (cutCD 231 539804 861252
                  (.tip 1 [(25,737),(44,721),(33,711)])
                  (.tip 1 [(25,171),(44,179),(33,272)]))
                (cutABD 215 627707 796410 816685
                  (cutBC 224 811250 569004
                    (.tip 1 [(25,158),(44,148),(33,125)])
                    (.tip 1 [(25,158),(44,229),(33,272)]))
                  (.tip 1 [(58,158),(33,93)])
                  (cutBC 224 811250 569004
                    (.tip 1 [(25,747),(44,148),(33,207)])
                    (.tip 1 [(44,229),(33,207)]))))
              (cutBC 66 799122 587959
                (cutCD 90 601462 773695
                  (.tip 1 [(58,236),(33,170),(33,93)])
                  (.tip 1 [(14,716),(77,752)]))
                (cutBC 224 811212 569041
                  (.tip 1 [(47,747),(44,148),(22,93),(11,207)])
                  (.tip 1 [(44,229),(33,198)]))))
            (cutABD 278 536773 838000 785000
              (cutBC 286 860002 509820
                (.tip 1 [(14,737),(77,155)])
                (.tip 1 [(25,753),(44,151),(33,264)]))
              (.tip 1 [(25,737),(44,173),(33,711)])
              (.tip 1 [(44,151),(33,757)]))))
        (cutBD 191 911226 814992
          (cutCD 257 410047 931683
            (.tip 1 [(25,722),(33,762)])
            (.tip 1 [(25,257),(44,256),(33,763)]))
          (.tip 1 [(58,176),(19,743)])))
      (cutAD 94 724904 702011
        (cutCD 231 539550 861506
          (.tip 1 [(25,722),(33,759)])
          (.tip 1 [(58,758),(33,93)]))
        (.tip 1 [(33,733)]))))

private theorem weightedChecked :
    ProductTree.inspect rows ⟨33,77,91,58⟩ 185750001
      ⟨999999,999999,999999,999999⟩ weightedTree = true := by
  decide +kernel

theorem upper {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n) (hlarge : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w) :
    let x := levels n
    x.sum ≤ 2872500 ∧ 33*x.a + 77*x.b + 91*x.c + 58*x.d ≤ 185750000 := by
  have hv := validRows hn hlarge hin
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hin.hn14)
  have ht := ProductTree.sound hv hm totalChecked
  have hw := ProductTree.sound hv hm weightedChecked
  dsimp only
  constructor
  · simpa only [Quad.sum, Quad.dot, one_mul] using Nat.le_of_lt_succ ht
  · exact Nat.le_of_lt_succ hw

end HighTotal

theorem high_total5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    let x := levels n
    x.sum ≤ 2872500 ∧ 33*x.a + 77*x.b + 91*x.c + 58*x.d ≤ 185750000 := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact HighTotal.upper (triple_large hij hj hbad (Or.inr (Or.inl hr)))
    (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

end Erdos699.Peaks.Eight.PeakBoundary
