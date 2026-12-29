module

public import Erdos699.EightMoreMass
public import Erdos699.EightNeighbor35Second
public import Erdos699.EightNeighbor57Third
public import Erdos699.EightNeighbor57Fourth

/-!
# Two upper bounds for the four levels

The same twelve additional corners are available for both comparisons.
Four use the two prices at 3 and 5, five use the third and fourth prices
at 5 and 7, and three use the earlier prices at 2 and 3 or 2 and 7.
Each tree starts from the full box and uses no interpolation lower bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PeakBoundary
open Nine Nine.Combine ProductTree Hk.Neighbors

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 16000000
set_option maxRecDepth 60000

namespace Tight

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
  [cap35 696010 732000, cap35 698935 730000, cap35 671703 766000, cap35 683450 746000,
   cap57 726553 707000, cap57 724294 716000,
   cap57 719662 725500, cap57 716957 728000, cap57 715668 729500,
   ⟨⟨1,1,0,0⟩,⟨781500,698466,0,0⟩,781500+698466⟩,
   ⟨⟨1,0,0,1⟩,⟨783000,0,0,675726⟩,783000+675726⟩,
   ⟨⟨1,0,0,1⟩,⟨785500,0,0,674490⟩,785500+674490⟩]

private def rows : List Row := extra ++ fullTable

private theorem validRows {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n)
    (hin : JointSlots.Input n w) : ProductTree.Valid rows (levels n) := by
  have hp := (Hk.pole_prices hin).h23e
  have hq := (Hk.Next25.Rounded.remainingPrices hin).h27_3
  have he : ProductTree.Valid extra (levels n) := by
    unfold ProductTree.Valid extra
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
    exact ⟨at35 (corner35 hn hin (by decide +kernel)),
      at35 (high_three hn hin),
      at35 (second_corner35 hn hin (by decide +kernel)),
      at35 (second_corner35 hn hin (by decide +kernel)),
      at57 (third_corner57 hn hin (by decide +kernel)),
      at57 (third_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      at57 (fourth_corner57 hn hin (by decide +kernel)),
      Hk.cut23 (a:=781500) (b:=698466) (by decide) hp (by decide +kernel),
      Hk.cut27 (a:=783000) (d:=675726) (by decide) hq (by decide +kernel),
      Hk.cut27 (a:=785500) (d:=674490) (by decide) hq (by decide +kernel),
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
  (cutCD 60 608171 734653
    (cutAB 731 673417 710849
      (cutBC 76 907819 428298
        (cutCD 80 443682 910206
          (cutAD 230 555290 943492
            (.tip 1 [(1,84)])
            (.tip 1 [(1,738)]))
          (cutBC 697 828470 538381
            (cutCD 144 547440 857708
              (cutABD 105 611204 774317 838870
                (.tip 1 [(1,687)])
                (.tip 1 [(1,687)])
                (cutAB 457 654000 807514
                  (.tip 1 [(1,174)])
                  (.tip 1 [(1,69)])))
              (cutCD 723 582699 812647
                (cutABD 191 628098 796019 816685
                  (.tip 1 [(1,248)])
                  (cutAB 778 659000 774378
                    (cutCD 111 564478 842054
                      (.tip 1 [(1,101)])
                      (.tip 1 [(1,94),(1,461)]))
                    (.tip 1 [(1,134),(1,69)]))
                  (cutAB 457 654000 807514
                    (.tip 1 [(1,174)])
                    (.tip 1 [(1,723),(1,69)])))
                (cutBC 701 801914 584834
                  (cutAB 778 659000 774378
                    (.tip 1 [(1,212),(1,458)])
                    (.tip 1 [(1,212),(1,69)]))
                  (cutAB 457 654000 807514
                    (.tip 1 [(1,174)])
                    (.tip 1 [(1,723),(1,69)])))))
            (cutABD 252 569717 822250 785000
              (.tip 1 [(1,84)])
              (cutAD 730 630422 883081
                (.tip 1 [(1,687)])
                (.tip 1 [(1,687)]))
              (cutBC 266 870201 500636
                (.tip 1 [(1,733)])
                (.tip 1 [(1,733)])))))
        (cutBD 83 911497 812499
          (cutAD 78 616511 905246
            (.tip 1 [(1,738)])
            (.tip 1 [(1,739)]))
          (cutAB 71 569605 932531
            (.tip 1 [(1,152)])
            (.tip 1 [(1,176)]))))
      (cutAD 28 732125 686036
        (cutCD 729 461631 887234
          (.tip 1 [(1,735)])
          (cutCD 109 570858 836096
            (.tip 1 [(1,690)])
            (.tip 1 [(1,734),(1,69)])))
        (cutAB 677 885455 593491
          (.tip 1 [(1,684)])
          (.tip 1 [(1,709)]))))
    (cutBC 696 748768 627337
      (cutAC 23 729987 756036
        (cutCD 705 842787 603479
          (cutBC 646 647666 778285
            (cutCD 39 771529 685762
              (.tip 1 [(1,706)])
              (cutCD 682 812523 651309
                (.tip 1 [(1,693)])
                (.tip 1 [(1,694)])))
            (cutCD 712 736679 703360
              (cutBC 68 706557 713852
                (cutCD 5 716000 724294
                  (cutCD 4 707000 726553
                    (.tip 1 [(1,70)])
                    (.tip 1 [(1,67),(1,70)]))
                  (cutCD 7 728000 716957
                    (cutBC 695 701050 722469
                      (cutAD 70 724901 702011
                        (.tip 1 [(1,142)])
                        (.tip 1 [(1,695),(1,70)]))
                      (.tip 1 [(1,695),(1,70)]))
                    (cutBC 1 698935 730000
                      (.tip 1 [(1,0),(1,70)])
                      (.tip 1 [(1,138),(1,70)]))))
                (cutCD 4 707000 726553
                  (cutAB 708 674406 710423
                    (.tip 1 [(1,126)])
                    (.tip 1 [(1,70)]))
                  (cutAB 708 674406 710423
                    (.tip 1 [(1,126)])
                    (.tip 1 [(1,67),(1,70)]))))
              (cutBC 3 683450 746000
                (cutCD 706 766470 691545
                  (.tip 1 [(1,732),(1,70)])
                  (.tip 1 [(1,707)]))
                (cutAB 708 674406 710423
                  (.tip 1 [(1,703)])
                  (.tip 1 [(1,703),(1,70)])))))
          (cutBC 711 598881 852239
            (cutAC 15 625141 894023
              (.tip 1 [(1,699)])
              (.tip 1 [(1,51)]))
            (cutBC 707 662514 771257
              (.tip 1 [(1,650)])
              (.tip 1 [(1,69)]))))
        (cutAB 13 885875 592715
          (cutAD 70 750184 676728
            (cutAB 731 673417 710847
              (cutBC 68 706557 713852
                (.tip 1 [(1,703)])
                (.tip 1 [(1,126)]))
              (cutCD 7 728000 716957
                (cutCD 4 707000 726553
                  (.tip 1 [(1,70)])
                  (cutBC 695 703183 720336
                    (cutCD 142 722367 723480
                      (.tip 1 [(1,695),(1,70)])
                      (.tip 1 [(1,695),(1,70)]))
                    (cutBC 67 706415 714196
                      (cutCD 5 716000 724294
                        (.tip 1 [(1,67),(1,70)])
                        (.tip 1 [(1,695),(1,70)]))
                      (.tip 1 [(1,67),(1,70)]))))
                (cutBC 695 701050 722469
                  (cutCD 648 736338 703497
                    (cutBC 0 696010 732000
                      (.tip 1 [(1,70)])
                      (.tip 1 [(1,1),(1,70)]))
                    (.tip 1 [(1,703),(1,70)]))
                  (.tip 1 [(1,695),(1,70)]))))
            (cutAB 472 798000 689849
              (cutAC 14 753928 730859
                (cutBC 695 703212 720307
                  (.tip 1 [(1,703),(1,70)])
                  (.tip 1 [(1,69)]))
                (cutAB 286 776000 701910
                  (cutBC 86 702265 720683
                    (cutAC 662 773745 721698
                      (cutBC 695 701050 722469
                        (.tip 1 [(1,48)])
                        (.tip 1 [(1,695),(1,70)]))
                      (.tip 1 [(1,662)]))
                    (cutBC 67 706896 713715
                      (cutAB 281 772000 704722
                        (.tip 1 [(1,67),(1,70)])
                        (.tip 1 [(1,662)]))
                      (.tip 1 [(1,69)])))
                  (cutAC 662 775260 720183
                    (cutAC 662 773745 721698
                      (cutBC 695 701050 722469
                        (.tip 1 [(1,48)])
                        (.tip 1 [(1,695),(1,70)]))
                      (.tip 1 [(1,662)]))
                    (cutAB 485 787000 695351
                      (cutAB 284 782000 698176
                        (cutAB 743 779000 699974
                          (.tip 1 [(1,289)])
                          (cutAB 283 780000 699360
                            (.tip 1 [(1,662)])
                            (cutAB 9 781500 698466
                              (.tip 1 [(1,662)])
                              (.tip 1 [(1,662)]))))
                        (cutAB 744 785000 696508
                          (cutAD 10 783000 675726
                            (cutAD 382 782000 676255
                              (.tip 1 [(1,662)])
                              (.tip 1 [(1,632)]))
                            (cutAB 287 784000 697050
                              (cutAB 632 782833 697700
                                (.tip 1 [(1,662)])
                                (.tip 1 [(1,662)]))
                              (.tip 1 [(1,662)])))
                          (cutAD 11 785500 674490
                            (cutAD 10 783000 675726
                              (.tip 1 [(1,662)])
                              (.tip 1 [(1,662)]))
                            (cutAC 25 786100 717125
                              (.tip 1 [(1,470)])
                              (.tip 1 [(1,470)])))))
                      (cutAC 653 791477 712812
                        (cutAC 25 786100 717125
                          (cutAD 10 783000 675726
                            (.tip 1 [(1,662)])
                            (.tip 1 [(1,662)]))
                          (cutAD 390 788000 673369
                            (.tip 1 [(1,512)])
                            (.tip 1 [(1,474)])))
                        (cutAD 384 792000 671804
                          (.tip 1 [(1,653)])
                          (.tip 1 [(1,653)])))))))
              (cutAC 790 812000 699900
                (cutAC 662 775260 720183
                  (cutAC 14 753928 730859
                    (.tip 1 [(1,732),(1,70)])
                    (.tip 1 [(1,48)]))
                  (cutAC 653 793061 711228
                    (cutAD 390 788000 673369
                      (.tip 1 [(1,25)])
                      (.tip 1 [(1,653)]))
                    (cutAD 392 800000 669444
                      (.tip 1 [(1,653)])
                      (cutAC 792 806000 704253
                        (.tip 1 [(1,47)])
                        (.tip 1 [(1,659)])))))
                (cutAB 321 847000 659747
                  (cutAB 580 828544 672820
                    (cutAD 404 813000 667327
                      (cutAD 392 800000 669444
                        (.tip 1 [(1,10)])
                        (.tip 1 [(1,89)]))
                      (cutAB 347 819499 680237
                        (.tip 1 [(1,652)])
                        (.tip 1 [(1,652)])))
                    (cutAD 394 830000 664081
                      (cutAD 406 818002 665997
                        (.tip 1 [(1,652)])
                        (.tip 1 [(1,652)]))
                      (cutAC 454 835000 688519
                        (.tip 1 [(1,652)])
                        (.tip 1 [(1,654)]))))
                  (cutAC 606 858000 664981
                    (cutAC 420 842001 684523
                      (.tip 1 [(1,654)])
                      (.tip 1 [(1,676)]))
                    (cutAB 565 865999 639211
                      (.tip 1 [(1,676)])
                      (.tip 1 [(1,676)])))))))
          (cutAC 655 879024 635060
            (cutAC 544 819499 697417
              (.tip 1 [(1,70)])
              (cutAD 397 812000 667632
                (.tip 1 [(1,70)])
                (.tip 1 [(1,663)])))
            (cutAD 29 899907 649613
              (.tip 1 [(1,70)])
              (.tip 1 [(1,686)])))))
      (cutAB 731 673417 710849
        (cutBC 264 865614 504134
          (cutBC 200 811212 569041
            (.tip 1 [(1,728)])
            (.tip 1 [(1,630)]))
          (cutBC 165 917178 405164
            (.tip 1 [(1,733)])
            (.tip 1 [(1,152)])))
        (cutAB 677 885455 593491
          (cutAD 405 817249 666177
            (.tip 1 [(1,70)])
            (.tip 1 [(1,684)]))
          (cutAD 29 899907 649613
            (.tip 1 [(1,70)])
            (.tip 1 [(1,686)]))))))

private theorem totalChecked :
    ProductTree.inspect rows ⟨1,1,1,1⟩ 2878001
      ⟨999999,999999,999999,999999⟩ totalTree = true := by
  decide +kernel

private def weightedTree : Branch :=
  (cutBC 696 748769 627337
    (cutCD 60 608171 734653
      (cutAD 70 724904 702011
        (cutCD 714 530751 877212
          (.tip 1 [(58,698),(33,69)])
          (.tip 1 [(58,710),(33,69)]))
        (.tip 1 [(33,709)]))
      (cutAC 23 729987 756036
        (cutBC 711 598843 852278
          (cutCD 705 842787 603480
            (cutCD 62 802682 671729
              (.tip 1 [(58,702),(33,51)])
              (.tip 1 [(58,694),(33,51)]))
            (cutAC 16 545736 943750
              (cutBC 740 525425 943425
                (.tip 1 [(58,718),(33,741)])
                (.tip 1 [(14,718),(77,699)]))
              (cutAC 20 632344 889157
                (cutBC 32 554866 913469
                  (.tip 1 [(58,718),(33,740)])
                  (.tip 1 [(14,715),(77,704)]))
                (.tip 1 [(58,704),(33,51)]))))
          (cutBC 646 647666 778285
            (cutCD 40 792455 674001
              (cutCD 706 765560 692455
                (.tip 1 [(58,706),(33,38)])
                (.tip 1 [(58,702),(33,50)]))
              (cutCD 637 814735 646789
                (cutBC 55 638770 797369
                  (cutAC 52 707131 806447
                    (.tip 1 [(58,62),(33,52)])
                    (.tip 1 [(58,62),(33,51)]))
                  (.tip 1 [(58,55),(33,51)]))
                (cutAC 46 698608 821438
                  (cutBC 683 618097 833816
                    (.tip 1 [(58,694),(33,45)])
                    (.tip 1 [(58,65),(33,629)]))
                  (.tip 1 [(58,55),(33,51)]))))
            (cutBC 86 701452 721496
              (cutCD 648 736338 703497
                (cutCD 6 725500 719662
                  (cutCD 5 716000 724294
                    (.tip 1 [(25,121),(33,70)])
                    (cutCD 142 722367 723480
                      (.tip 1 [(25,142),(66,695),(33,70)])
                      (.tip 1 [(14,142),(77,695),(33,70)])))
                  (cutBC 0 696010 732000
                    (cutCD 8 729500 715668
                      (.tip 1 [(25,7),(33,70)])
                      (cutCD 712 734909 705130
                        (.tip 1 [(25,712),(33,70)])
                        (.tip 1 [(25,712),(33,70)])))
                    (cutCD 8 729500 715668
                      (cutCD 7 728000 716957
                        (.tip 1 [(77,695),(33,70)])
                        (.tip 1 [(77,695),(33,70)]))
                      (cutBC 1 698935 730000
                        (.tip 1 [(33,70)])
                        (.tip 1 [(77,695),(33,70)])))))
                (cutBC 736 674806 755300
                  (cutCD 706 769034 688982
                    (cutCD 706 763384 694632
                      (cutCD 706 759933 698082
                        (.tip 1 [(14,706),(77,732),(33,70)])
                        (.tip 1 [(58,706),(33,732)]))
                      (cutBC 2 671703 766000
                        (.tip 1 [(58,706),(33,38)])
                        (.tip 1 [(58,706),(33,732)])))
                    (cutBC 2 671703 766000
                      (cutBC 707 662514 771257
                        (.tip 1 [(77,707),(14,50)])
                        (.tip 1 [(58,706),(33,38)]))
                      (.tip 1 [(77,732),(14,38)])))
                  (cutBC 3 683450 746000
                    (.tip 1 [(14,712),(77,732),(33,70)])
                    (.tip 1 [(14,712),(77,703),(33,70)]))))
              (cutBC 720 715344 703513
                (cutBC 68 706556 713853
                  (cutCD 4 707000 726553
                    (.tip 1 [(25,121),(33,70)])
                    (cutCD 5 716000 724294
                      (.tip 1 [(77,67),(33,70)])
                      (.tip 1 [(77,695),(33,70)])))
                  (cutCD 4 707000 726553
                    (.tip 1 [(47,121),(44,720),(33,69)])
                    (cutAB 69 707326 709374
                      (.tip 1 [(44,720),(33,69)])
                      (.tip 1 [(77,67),(33,70)]))))
                (cutAB 708 672223 712606
                  (cutBC 53 733550 690635
                    (.tip 1 [(14,121),(77,53)])
                    (.tip 1 [(14,60),(77,126)]))
                  (.tip 1 [(25,121),(33,70)]))))))
        (cutAC 655 878804 635280
          (cutAB 708 674406 710423
            (cutBC 68 706556 713853
              (cutCD 8 729500 715668
                (.tip 1 [(14,121),(77,138)])
                (cutBC 703 693280 744803
                  (.tip 1 [(14,712),(77,703)])
                  (.tip 1 [(14,712),(77,703)])))
              (cutBC 53 729275 694910
                (.tip 1 [(47,121),(44,720),(33,708)])
                (.tip 1 [(14,60),(77,126)])))
            (cutAD 70 750184 676728
              (cutCD 648 736241 703594
                (cutCD 5 716000 724294
                  (cutCD 4 707000 726553
                    (.tip 1 [(25,121),(33,70)])
                    (.tip 1 [(77,67),(33,70)]))
                  (cutBC 695 701050 722469
                    (cutCD 8 729500 715668
                      (cutCD 6 725500 719662
                        (cutAD 70 724901 702011
                          (.tip 1 [(58,142),(33,695)])
                          (.tip 1 [(77,695),(33,70)]))
                        (cutCD 7 728000 716957
                          (.tip 1 [(77,695),(33,70)])
                          (.tip 1 [(77,695),(33,70)])))
                      (cutBC 0 696010 732000
                        (cutCD 712 734909 705130
                          (.tip 1 [(25,712),(33,70)])
                          (.tip 1 [(25,712),(33,70)]))
                        (cutBC 1 698935 730000
                          (.tip 1 [(33,70)])
                          (.tip 1 [(77,695),(33,70)]))))
                    (cutBC 67 706415 714196
                      (.tip 1 [(14,142),(77,695),(33,70)])
                      (.tip 1 [(77,67),(33,70)]))))
                (cutBC 3 683450 746000
                  (cutBC 732 678375 752803
                    (.tip 1 [(14,712),(77,732),(33,70)])
                    (.tip 1 [(25,712),(66,732),(33,70)]))
                  (cutBC 0 696010 732000
                    (cutCD 712 736679 703360
                      (.tip 1 [(25,712),(33,70)])
                      (.tip 1 [(14,712),(77,703),(33,70)]))
                    (.tip 1 [(77,138),(33,70)]))))
              (cutAC 653 791477 712812
                (cutAC 14 753928 730859
                  (cutBC 3 683450 746000
                    (.tip 1 [(77,732),(19,70),(14,725)])
                    (cutBC 0 696010 732000
                      (.tip 1 [(77,703),(19,70),(14,725)])
                      (.tip 1 [(77,138),(33,70)])))
                  (cutBC 695 701050 722469
                    (.tip 1 [(58,1),(33,48)])
                    (.tip 2 [(135,695),(47,662),(19,69)])))
                (cutAB 339 816250 683715
                  (.tip 1 [(33,659)])
                  (.tip 1 [(33,680)])))))
          (cutAB 752 827000 674199
            (.tip 1 [(47,60),(44,681),(33,69)])
            (.tip 1 [(25,60),(33,709)])))))
    (cutAB 731 672704 711560
      (cutBC 268 894979 450825
        (cutCD 211 461531 887257
          (cutCD 233 410978 930752
            (.tip 1 [(25,698),(33,738)])
            (.tip 1 [(25,129),(19,268),(33,739)]))
          (cutBC 697 827435 539416
            (cutCD 723 582699 812647
              (cutCD 128 558748 849678
                (cutCD 207 539804 861252
                  (.tip 1 [(25,713),(44,697),(33,687)])
                  (.tip 1 [(25,147),(44,155),(33,248)]))
                (cutABD 191 627707 796410 816685
                  (.tip 1 [(25,134),(44,159),(33,248)])
                  (.tip 1 [(58,134),(33,69)])
                  (.tip 1 [(25,723),(44,159),(33,183)])))
              (cutBC 42 799122 587959
                (cutCD 66 601462 773695
                  (.tip 1 [(58,212),(33,146),(33,69)])
                  (.tip 1 [(14,692),(77,728)]))
                (cutBC 200 811212 569041
                  (.tip 1 [(47,723),(44,124),(22,69),(11,183)])
                  (.tip 1 [(44,205),(33,174)]))))
            (cutABD 254 536773 838000 785000
              (cutBC 262 860002 509820
                (.tip 1 [(14,713),(77,131)])
                (.tip 1 [(25,729),(44,127),(33,240)]))
              (.tip 1 [(25,713),(44,149),(33,687)])
              (.tip 1 [(44,127),(33,733)]))))
        (cutBD 167 911226 814992
          (cutCD 233 410047 931683
            (.tip 1 [(25,698),(33,738)])
            (.tip 1 [(25,233),(44,232),(33,739)]))
          (.tip 1 [(58,152),(19,719)])))
      (cutAD 70 724904 702011
        (cutCD 207 539550 861506
          (.tip 1 [(25,698),(33,735)])
          (.tip 1 [(58,734),(33,69)]))
        (.tip 1 [(33,709)]))))

private theorem weightedChecked :
    ProductTree.inspect rows ⟨33,77,91,58⟩ 185900001
      ⟨999999,999999,999999,999999⟩ weightedTree = true := by
  decide +kernel

theorem upper {n : ℕ} {w : Quad} (hn : 2^500000000 ≤ n)
    (hin : JointSlots.Input n w) :
    let x := levels n
    x.sum ≤ 2878000 ∧ 33*x.a + 77*x.b + 91*x.c + 58*x.d ≤ 185900000 := by
  have hv := validRows hn hin
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hin.hn14)
  have ht := ProductTree.sound hv hm totalChecked
  have hw := ProductTree.sound hv hm weightedChecked
  dsimp only
  constructor
  · simpa only [Quad.sum, Quad.dot, one_mul] using Nat.le_of_lt_succ ht
  · exact Nat.le_of_lt_succ hw

end Tight

theorem tight5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    let x := levels n
    x.sum ≤ 2878000 ∧ 33*x.a + 77*x.b + 91*x.c + 58*x.d ≤ 185900000 := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact Tight.upper (triple_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

end Erdos699.Peaks.Eight.PeakBoundary
