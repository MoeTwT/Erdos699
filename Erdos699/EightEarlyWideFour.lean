module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlyWideFourRows
public import Erdos699.EightEarlyWideFourPairs
public import Erdos699.EightEarlyWideFourPoly68

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.WideFour
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨2,0,1,4⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P68.m) U o r 151999000

private def base := Grid.edges ++ pairs

private theorem base_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (Grid.edges_hold hn hn14) (pairs_verified hn hn14)

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (base_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)

private def left : Branch :=
  (.pair 61 (.pair 40 (.pair 95 (.tip 51) (.pair 0 (.tip 51) (.tip 51))) (.pair
  8 (.pair 81 (.tip 0) (.pair 4 (.pair 173 (.tip 0) (.pair 166 (.tip 0)
  (.tip 0))) (.pair 164 (.pair 161 (.tip 0) (.tip 0)) (.pair 166 (.tip 0) (.tip
  0))))) (.pair 82 (.pair 35 (.pair 85 (.tip 54) (.pair 23 (.three 54 594301 644413
  572928 (.tip 52) (.tip 54) (.tip 54)) (.pair 168 (.tip 54) (.three 54 594301 644413
  572928 (.tip 52) (.tip 54) (.tip 54))))) (.pair 167 (.pair 173 (.pair 160 (.tip 0)
  (.tip 0)) (.pair 158 (.tip 0) (.tip 0))) (.pair 168 (.pair 160 (.pair 81 (.tip
  54) (.three 54 601073 637640 572928 (.three 54 596610 642104 572928 (.three 54 594378 644335
  572928 (.tip 54) (.tip 54) (.tip 54)) (.tip 54) (.tip 54)) (.tip 54) (.tip 54)))
  (.three 54 601073 637640 572928 (.three 54 596610 642104 572928 (.three 54 594378 644335 572928
  (.three 52 577318 644506 578835 (.tip 52) (.tip 54) (.tip 54)) (.tip 54) (.tip 54))
  (.tip 54) (.tip 54)) (.tip 54) (.tip 54))) (.tip 54)))) (.pair 79 (.pair 23 (.pair
  46 (.three 52 574606 647218 578835 (.tip 51) (.tip 54) (.tip 54)) (.three 52 574606
  647218 578835 (.three 51 559946 667952 608090 (.tip 51) (.tip 52) (.tip 51)) (.tip 54)
  (.tip 54))) (.pair 168 (.pair 35 (.tip 54) (.three 54 601073 637640 572928 (.tip 54)
  (.tip 54) (.tip 54))) (.three 52 574606 647218 578835 (.three 51 559946 667952 608090 (.tip
  51) (.tip 52) (.tip 51)) (.tip 54) (.tip 54)))) (.pair 3 (.three 52 568233 653591
  578835 (.tip 51) (.tip 54) (.tip 54)) (.three 52 568233 653591 578835 (.pair 46 (.three
  51 545510 682389 608090 (.tip 51) (.tip 51) (.tip 51)) (.pair 169 (.tip 51) (.three
  51 545510 682389 608090 (.pair 41 (.pair 85 (.tip 51) (.three 51 541273 686625 608090
  (.tip 50) (.tip 51) (.tip 51))) (.tip 51)) (.tip 51) (.tip 51)))) (.tip 54) (.tip
  54))))))) (.pair 12 (.pair 95 (.pair 119 (.three 50 492306 704426 623855 (.tip 49) (.tip
  51) (.tip 51)) (.three 50 492306 704426 623855 (.pair 68 (.three 48 374467 798300 716770
  (.tip 48) (.tip 49) (.tip 49)) (.three 48 374467 798300 716770 (.tip 48) (.tip 49)
  (.tip 49))) (.tip 51) (.tip 51))) (.pair 40 (.three 50 492306 704426 623855 (.pair 37
  (.pair 0 (.pair 93 (.three 49 459644 742950 657972 (.tip 48) (.tip 49) (.tip 49))
  (.three 49 459644 742950 657972 (.tip 48) (.tip 49) (.tip 49))) (.three 49 459644 742950
  657972 (.three 48 374467 798300 716770 (.tip 48) (.tip 0) (.tip 48)) (.tip 49) (.tip
  49))) (.three 48 374467 798300 716770 (.tip 48) (.tip 49) (.tip 49))) (.three 52 568233
  653591 578835 (.tip 51) (.tip 54) (.tip 54)) (.pair 37 (.three 52 568233 653591 578835
  (.tip 51) (.tip 54) (.tip 54)) (.tip 51))) (.pair 43 (.pair 172 (.three 51 544566
  683333 608090 (.three 50 496266 700467 623855 (.pair 171 (.tip 50) (.tip 49)) (.tip 51)
  (.tip 50)) (.three 52 574246 647579 578835 (.tip 51) (.tip 54) (.tip 54)) (.three 52
  574489 653591 572579 (.tip 51) (.tip 54) (.tip 54))) (.three 50 496295 700437 623855 (.tip
  49) (.tip 51) (.tip 51))) (.three 50 492306 704426 623855 (.pair 37 (.tip 49) (.tip
  49)) (.tip 51) (.pair 37 (.three 52 568233 653591 578835 (.tip 51) (.tip 54) (.tip
  54)) (.tip 51)))))) (.pair 155 (.pair 143 (.pair 119 (.three 49 463627 738967 657972 (.tip
  48) (.tip 51) (.tip 51)) (.three 49 463627 738967 657972 (.pair 68 (.three 48 374467
  798300 716770 (.tip 48) (.tip 49) (.tip 48)) (.three 48 374467 798300 716770 (.tip 48)
  (.tip 49) (.tip 48))) (.pair 68 (.tip 51) (.tip 51)) (.three 51 550696 686625 598668
  (.tip 49) (.tip 51) (.pair 67 (.tip 54) (.tip 54))))) (.three 48 374467 798300 716770
  (.pair 18 (.pair 36 (.tip 48) (.pair 159 (.tip 48) (.tip 48))) (.pair 153 (.tip
  48) (.tip 48))) (.three 50 496295 700437 623855 (.tip 49) (.tip 51) (.tip 51)) (.pair
  18 (.pair 67 (.three 50 496295 704426 619866 (.tip 49) (.tip 51) (.tip 51)) (.three
  50 496295 704426 619866 (.pair 159 (.tip 49) (.tip 49)) (.tip 51) (.pair 159 (.tip
  51) (.three 52 568601 653591 578467 (.tip 51) (.tip 54) (.tip 54))))) (.three 50 496295
  704426 619866 (.tip 49) (.tip 51) (.three 52 568601 653591 578467 (.tip 51) (.tip 54)
  (.tip 54)))))) (.pair 18 (.pair 67 (.three 50 496295 704426 619866 (.tip 49) (.tip 51)
  (.tip 51)) (.three 50 496295 704426 619866 (.pair 159 (.tip 49) (.tip 49)) (.tip 51)
  (.pair 159 (.tip 51) (.three 52 568601 653591 578467 (.tip 51) (.tip 54) (.tip 54)))))
  (.pair 129 (.three 50 496295 704426 619866 (.three 49 459644 742950 657972 (.tip 48) (.tip
  49) (.tip 49)) (.tip 51) (.pair 156 (.tip 51) (.tip 51))) (.three 50 496295 704426
  619866 (.tip 49) (.tip 51) (.tip 51)))))))

private def right : Branch :=
  (.pair 40 (.pair 21 (.pair 92 (.tip 53) (.tip 53)) (.pair 97 (.three 66 792108
  477227 426001 (.tip 29) (.tip 29) (.tip 66)) (.three 66 792108 477227 426001 (.tip 29)
  (.tip 29) (.tip 66)))) (.pair 80 (.pair 35 (.pair 46 (.three 60 679998 558630 495414
  (.tip 53) (.tip 29) (.tip 57)) (.three 60 679998 558630 495414 (.pair 23 (.tip 53)
  (.three 56 655825 585827 521812 (.tip 53) (.tip 58) (.tip 56))) (.three 61 720927 531945
  472087 (.tip 57) (.tip 29) (.tip 61)) (.tip 57))) (.pair 91 (.pair 4 (.pair 173
  (.pair 160 (.tip 53) (.tip 53)) (.pair 166 (.pair 162 (.pair 165 (.tip 0) (.tip
  0)) (.tip 0)) (.pair 158 (.tip 62) (.three 53 639194 601582 538150 (.tip 53) (.tip
  53) (.tip 53))))) (.pair 164 (.pair 107 (.pair 161 (.tip 0) (.tip 0)) (.tip 0))
  (.pair 166 (.pair 162 (.tip 0) (.tip 0)) (.pair 158 (.tip 62) (.tip 53))))) (.pair
  83 (.pair 173 (.three 58 676327 567009 508577 (.pair 160 (.three 62 649998 587027 526378
  (.tip 53) (.tip 58) (.tip 56)) (.three 62 649998 587027 526378 (.tip 53) (.tip 58)
  (.tip 56))) (.pair 160 (.tip 57) (.tip 57)) (.tip 57)) (.pair 114 (.three 63 664219
  575244 515109 (.pair 158 (.pair 166 (.tip 63) (.three 56 656998 584654 521812 (.three 62
  649998 587027 526378 (.tip 62) (.three 56 655811 585840 521812 (.tip 56) (.tip 56) (.tip
  56)) (.tip 62)) (.three 63 659514 579949 515109 (.tip 56) (.tip 63) (.tip 63)) (.tip
  56))) (.three 62 645622 591403 526378 (.three 53 638199 602577 538150 (.tip 53) (.tip 53)
  (.tip 53)) (.tip 56) (.tip 56))) (.pair 90 (.three 60 679231 559397 495414 (.three 58
  673662 569675 508577 (.tip 58) (.tip 58) (.tip 58)) (.tip 60) (.tip 60)) (.three 60
  679998 558630 495414 (.tip 58) (.tip 57) (.tip 57))) (.three 60 679323 559397 495322 (.tip
  58) (.tip 57) (.tip 57))) (.three 58 676327 567009 508577 (.three 62 649998 587027 526378
  (.tip 53) (.tip 58) (.tip 56)) (.tip 57) (.tip 57)))) (.three 60 679998 558630 495414
  (.tip 53) (.tip 57) (.tip 57))))) (.pair 34 (.pair 21 (.three 60 679998 558630 495414
  (.tip 53) (.tip 57) (.tip 57)) (.three 65 775991 500879 453285 (.three 59 711529 545538
  483469 (.tip 53) (.tip 29) (.tip 65)) (.tip 29) (.tip 65))) (.pair 21 (.tip 53)
  (.pair 97 (.three 66 792108 477227 426001 (.tip 29) (.tip 29) (.tip 66)) (.pair 30
  (.tip 29) (.tip 29)))))))

private def upperTree : Branch :=
  (.pair 61 (.pair 40 (.pair 21 (.pair 6 (.three 53 634872 605904 538150 (.tip 51)
  (.tip 57) (.tip 53)) (.pair 95 (.pair 94 (.tip 51) (.three 53 634872 605904 538150
  (.tip 51) (.tip 57) (.tip 53))) (.three 53 634872 605904 538150 (.pair 0 (.tip 51)
  (.tip 51)) (.tip 57) (.tip 53)))) (.pair 97 (.three 71 745015 511017 453774 (.three 53
  640339 600436 538150 (.tip 51) (.tip 29) (.tip 53)) (.tip 29) (.pair 33 (.tip 65)
  (.tip 65))) (.pair 191 (.tip 29) (.three 66 792108 477227 426001 (.tip 65) (.tip 47)
  (.tip 66))))) (.pair 80 (.pair 8 (.pair 35 (.pair 46 (.three 57 702560 553028 493961
  (.tip 56) (.tip 29) (.tip 57)) (.three 57 702560 553028 493961 (.pair 23 (.three 58
  673908 569428 508577 (.tip 56) (.tip 57) (.tip 58)) (.three 58 673908 569428 508577 (.tip
  56) (.tip 57) (.tip 58))) (.tip 29) (.tip 57))) (.pair 91 (.pair 4 (.pair 173
  (.pair 160 (.tip 62) (.tip 62)) (.pair 166 (.pair 162 (.pair 165 (.tip 0) (.tip
  0)) (.tip 0)) (.pair 158 (.tip 62) (.tip 62)))) (.pair 164 (.pair 107 (.pair 161
  (.tip 0) (.tip 0)) (.tip 0)) (.pair 165 (.pair 162 (.tip 0) (.tip 0)) (.pair
  166 (.tip 0) (.tip 62))))) (.pair 83 (.pair 173 (.three 60 679998 558630 495414 (.pair
  160 (.three 63 660691 578773 515109 (.tip 56) (.tip 58) (.tip 58)) (.three 63 660691
  578773 515109 (.tip 56) (.tip 58) (.tip 58))) (.pair 160 (.tip 57) (.tip 57)) (.tip
  57)) (.pair 114 (.three 58 672183 571153 508577 (.pair 158 (.three 63 659886 579578 515109
  (.pair 166 (.tip 0) (.three 56 654831 586820 521812 (.three 62 649991 587035 526378 (.tip
  62) (.tip 56) (.tip 62)) (.three 56 657359 584293 521812 (.three 56 656095 585556 521812
  (.tip 56) (.tip 56) (.tip 56)) (.tip 56) (.tip 56)) (.tip 56))) (.three 63 664219
  575244 515109 (.tip 63) (.tip 58) (.tip 63)) (.tip 63)) (.three 63 657827 581636 515109
  (.tip 62) (.tip 63) (.tip 63))) (.pair 90 (.three 60 679998 558630 495414 (.tip 58)
  (.tip 0) (.tip 60)) (.tip 58)) (.tip 58)) (.three 60 679998 558630 495414 (.tip 56)
  (.tip 57) (.tip 57)))) (.three 57 702560 553028 493961 (.three 58 673908 569428 508577 (.tip
  56) (.tip 57) (.tip 58)) (.tip 59) (.tip 57))))) (.pair 82 (.pair 35 (.three 63
  663482 575982 515109 (.pair 46 (.three 55 617210 613840 546177 (.tip 54) (.tip 53) (.tip
  53)) (.three 55 617210 613840 546177 (.pair 23 (.three 54 597906 640808 572928 (.tip 52)
  (.tip 54) (.tip 54)) (.three 54 597906 640808 572928 (.three 52 577318 644506 578835 (.tip
  52) (.tip 54) (.tip 52)) (.tip 54) (.tip 54))) (.pair 23 (.tip 53) (.tip 53))
  (.tip 53))) (.pair 85 (.tip 29) (.pair 23 (.three 59 714349 542719 483469 (.tip 57)
  (.tip 29) (.tip 59)) (.three 59 714349 542719 483469 (.tip 57) (.tip 29) (.tip 59))))
  (.three 59 713565 545910 481062 (.tip 57) (.tip 59) (.tip 59))) (.pair 83 (.pair 167
  (.pair 173 (.three 58 673048 570289 508577 (.pair 160 (.three 62 646360 590665 526378 (.tip
  53) (.tip 56) (.tip 56)) (.three 62 646360 590665 526378 (.three 53 634891 605884 538150
  (.tip 55) (.tip 53) (.tip 53)) (.tip 56) (.tip 56))) (.pair 160 (.tip 57) (.three
  57 702705 552882 493961 (.tip 57) (.tip 59) (.tip 57))) (.tip 57)) (.pair 114 (.pair
  158 (.pair 91 (.pair 166 (.tip 0) (.tip 62)) (.pair 90 (.three 58 672037 571300
  508577 (.three 63 659813 579651 515109 (.pair 166 (.tip 0) (.three 56 654795 586857 521812
  (.three 62 649973 587053 526378 (.tip 62) (.tip 56) (.tip 62)) (.three 56 657304 584348
  521812 (.three 56 656049 585602 521812 (.tip 56) (.tip 56) (.tip 56)) (.tip 56) (.tip
  56)) (.tip 56))) (.three 63 664219 575244 515109 (.tip 63) (.tip 58) (.tip 63)) (.tip
  63)) (.three 60 679970 558658 495414 (.tip 58) (.tip 60) (.tip 60)) (.tip 58)) (.three
  58 675286 568051 508577 (.three 63 661437 578026 515109 (.tip 56) (.tip 58) (.tip 63))
  (.tip 57) (.tip 58)))) (.three 63 660610 578853 515109 (.three 53 642016 598759 538150 (.three
  53 633123 607652 538150 (.three 55 622567 608483 546177 (.tip 55) (.tip 0) (.tip 55))
  (.tip 53) (.tip 53)) (.three 62 649438 587587 526378 (.tip 62) (.tip 56) (.tip 56))
  (.tip 53)) (.three 60 679443 559186 495414 (.tip 58) (.tip 57) (.tip 57)) (.tip 58)))
  (.three 58 673048 570289 508577 (.three 62 646360 590665 526378 (.tip 53) (.tip 56) (.tip
  56)) (.tip 57) (.tip 57)))) (.three 62 648513 588513 526378 (.pair 168 (.pair 160 (.three
  55 616498 614552 546177 (.three 54 604322 634391 572928 (.pair 81 (.tip 54) (.three 54
  598234 640479 572928 (.three 54 595190 643523 572928 (.tip 54) (.tip 54) (.tip 54)) (.tip
  54) (.tip 54))) (.pair 81 (.tip 54) (.tip 54)) (.tip 54)) (.tip 53) (.tip 53))
  (.three 55 616498 614552 546177 (.three 54 604322 634391 572928 (.three 54 598234 640479 572928
  (.three 54 595190 643523 572928 (.three 52 577318 644506 578835 (.tip 52) (.tip 54) (.tip
  54)) (.tip 54) (.tip 54)) (.tip 54) (.tip 54)) (.tip 54) (.tip 54)) (.tip 53)
  (.tip 53))) (.three 55 614335 616715 546177 (.tip 54) (.tip 53) (.tip 53))) (.pair 160
  (.three 60 679998 558630 495414 (.tip 56) (.tip 57) (.tip 57)) (.three 60 679998 558630
  495414 (.tip 56) (.tip 57) (.tip 57))) (.pair 168 (.three 60 679998 559397 494647 (.tip
  56) (.tip 57) (.pair 26 (.tip 57) (.three 57 708628 557757 483163 (.tip 57) (.tip
  57) (.tip 59)))) (.tip 57)))) (.three 63 663482 575982 515109 (.three 55 617210 613840 546177
  (.three 54 597906 640808 572928 (.tip 52) (.tip 54) (.tip 54)) (.tip 53) (.tip 53))
  (.three 59 714349 542719 483469 (.tip 57) (.tip 59) (.tip 59)) (.three 59 713565 545910
  481062 (.tip 57) (.tip 59) (.pair 168 (.tip 59) (.tip 59)))))) (.three 53 641638 599138
  538150 (.pair 79 (.pair 23 (.pair 3 (.three 54 598870 639844 572928 (.tip 51) (.tip
  54) (.tip 54)) (.three 54 598870 639844 572928 (.pair 46 (.three 52 569041 652783 578835
  (.tip 51) (.tip 52) (.tip 52)) (.three 52 569041 652783 578835 (.three 51 557164 670735
  608090 (.tip 51) (.tip 51) (.tip 51)) (.tip 52) (.tip 52))) (.pair 85 (.tip 54)
  (.three 55 616422 614628 546177 (.tip 54) (.tip 53) (.tip 53))) (.tip 54))) (.pair 168
  (.pair 35 (.three 55 614335 616715 546177 (.tip 54) (.tip 53) (.tip 53)) (.three 55
  614335 616715 546177 (.three 54 603241 635473 572928 (.tip 54) (.tip 54) (.tip 54)) (.tip
  53) (.tip 53))) (.three 54 598870 639844 572928 (.three 52 569041 652783 578835 (.tip 51)
  (.tip 52) (.tip 52)) (.three 55 616422 614628 546177 (.tip 54) (.tip 53) (.tip 53))
  (.tip 54)))) (.three 52 577318 644506 578835 (.pair 3 (.three 51 550052 677846 608090 (.tip
  51) (.tip 51) (.tip 51)) (.pair 46 (.three 51 550052 677846 608090 (.tip 51) (.tip
  51) (.tip 51)) (.pair 169 (.three 51 563175 664723 608090 (.tip 51) (.tip 52) (.tip
  51)) (.three 51 550052 677846 608090 (.pair 41 (.three 51 541273 686625 608090 (.tip 50)
  (.tip 51) (.tip 51)) (.tip 51)) (.tip 51) (.tip 51))))) (.pair 46 (.tip 54) (.three
  55 614335 616715 546177 (.tip 54) (.tip 53) (.tip 53))) (.tip 54))) (.pair 23 (.pair
  46 (.three 57 702031 553557 493961 (.tip 56) (.tip 29) (.tip 57)) (.three 57 702031
  553557 493961 (.three 58 673115 570222 508577 (.tip 56) (.tip 57) (.tip 58)) (.tip 29)
  (.tip 57))) (.three 57 702031 553557 493961 (.pair 35 (.three 58 673115 570222 508577 (.tip
  56) (.tip 57) (.tip 58)) (.three 58 673115 570222 508577 (.tip 56) (.tip 57) (.tip
  58))) (.pair 83 (.tip 59) (.tip 29)) (.tip 57))) (.pair 79 (.pair 168 (.three 57
  700627 557757 491165 (.tip 53) (.tip 57) (.three 61 724174 533058 467727 (.tip 59) (.tip
  61) (.tip 69))) (.three 57 700627 557757 491165 (.three 58 670065 574260 507588 (.tip 53)
  (.tip 58) (.tip 58)) (.tip 57) (.three 61 724174 533058 467727 (.pair 169 (.tip 59)
  (.tip 59)) (.tip 61) (.pair 169 (.three 68 735631 520512 458669 (.tip 68) (.tip 69)
  (.tip 69)) (.tip 69))))) (.three 57 700627 557757 491165 (.three 58 670065 574260 507588 (.tip
  53) (.tip 58) (.pair 169 (.tip 58) (.tip 58))) (.tip 57) (.pair 169 (.tip 59)
  (.three 61 724174 533058 467727 (.pair 41 (.three 59 713818 545910 480809 (.tip 57) (.tip
  59) (.tip 59)) (.tip 59)) (.tip 61) (.pair 41 (.three 68 735631 520512 458669 (.pair
  170 (.tip 68) (.tip 68)) (.tip 69) (.pair 170 (.pair 157 (.three 69 742571 515713
  455615 (.three 70 741319 518525 457417 (.tip 70) (.tip 70) (.three 69 741670 515713 456516
  (.tip 70) (.tip 69) (.tip 69))) (.tip 69) (.three 71 743718 512379 453708 (.tip 69)
  (.tip 71) (.tip 71))) (.tip 69)) (.tip 69))) (.tip 69))))))))) (.pair 97 (.pair 191 (.three
  62 642666 594359 526378 (.three 52 577318 644506 578835 (.pair 3 (.three 51 550052 677846
  608090 (.tip 51) (.tip 51) (.tip 51)) (.three 51 550052 677846 608090 (.pair 41 (.three
  51 541273 686625 608090 (.tip 50) (.tip 51) (.tip 51)) (.tip 51)) (.tip 51) (.tip
  51))) (.three 55 614605 616445 546177 (.tip 54) (.tip 53) (.tip 53)) (.tip 54)) (.three
  57 705797 549791 493961 (.tip 56) (.tip 29) (.tip 57)) (.three 57 707889 557757 483902
  (.three 60 679231 559397 495414 (.tip 56) (.tip 57) (.tip 57)) (.tip 57) (.three 68
  733324 520512 460976 (.tip 59) (.tip 69) (.pair 41 (.tip 69) (.tip 69))))) (.three 71
  745015 511017 453774 (.three 53 640339 600436 538150 (.three 52 577318 644506 578835 (.tip 51)
  (.tip 54) (.tip 54)) (.tip 57) (.three 57 699328 557757 492463 (.three 58 669416 574260
  508238 (.tip 53) (.tip 58) (.tip 58)) (.tip 57) (.three 61 722226 533058 469674 (.tip
  57) (.tip 61) (.three 68 734821 520512 459480 (.tip 61) (.tip 69) (.tip 69))))) (.pair
  194 (.tip 65) (.tip 65)) (.pair 34 (.pair 182 (.pair 196 (.pair 163 (.pair 41
  (.tip 71) (.tip 71)) (.three 65 779195 511827 439134 (.three 65 771875 511827 446454 (.pair
  170 (.tip 65) (.tip 65)) (.tip 65) (.pair 170 (.tip 65) (.tip 65))) (.tip 65)
  (.three 67 782346 482728 427514 (.pair 170 (.tip 64) (.tip 64)) (.tip 66) (.pair 207
  (.pair 170 (.tip 67) (.tip 67)) (.tip 66))))) (.three 67 783151 482728 426710 (.tip 65)
  (.tip 66) (.tip 66))) (.pair 202 (.three 66 792108 481019 422209 (.tip 65) (.tip 66)
  (.pair 178 (.pair 195 (.tip 0) (.tip 0)) (.tip 15))) (.pair 181 (.tip 65) (.three
  66 792108 481019 422209 (.tip 65) (.tip 66) (.tip 15))))) (.pair 186 (.tip 65) (.tip
  65))))) (.pair 34 (.pair 191 (.tip 29) (.pair 182 (.tip 65) (.tip 65))) (.pair 191
  (.tip 29) (.three 66 792108 477227 426001 (.tip 65) (.tip 47) (.tip 66))))))) (.pair 203
  (.pair 12 (.pair 95 (.pair 94 (.pair 119 (.three 50 494379 702354 623855 (.tip 49)
  (.tip 51) (.tip 51)) (.three 50 494379 702354 623855 (.pair 68 (.three 48 374467 798300
  716770 (.tip 48) (.tip 49) (.tip 49)) (.three 48 374467 798300 716770 (.tip 48) (.tip
  49) (.tip 49))) (.tip 51) (.tip 51))) (.three 51 548702 679197 608090 (.three 49 459644
  742950 657972 (.tip 48) (.tip 49) (.tip 49)) (.tip 54) (.three 53 635384 607652 535889
  (.tip 51) (.tip 53) (.tip 1)))) (.pair 40 (.three 51 548702 679197 608090 (.three 49
  459644 742950 657972 (.pair 37 (.pair 0 (.pair 93 (.tip 48) (.tip 48)) (.three 48
  374467 798300 716770 (.tip 48) (.tip 0) (.tip 48))) (.three 48 374467 798300 716770 (.tip
  48) (.tip 0) (.tip 48))) (.pair 0 (.tip 49) (.tip 49)) (.pair 37 (.tip 49)
  (.tip 49))) (.three 53 634582 606194 538150 (.tip 54) (.tip 53) (.tip 53)) (.pair 99
  (.pair 37 (.three 55 614335 616715 546177 (.three 52 576657 653591 570412 (.tip 51) (.tip
  54) (.tip 54)) (.tip 53) (.pair 74 (.three 62 649489 594359 519556 (.tip 53) (.tip
  56) (.tip 58)) (.three 62 649489 594359 519556 (.tip 53) (.tip 56) (.three 63 664219
  581636 508717 (.tip 56) (.tip 58) (.tip 58))))) (.three 55 614335 616715 546177 (.tip 51)
  (.tip 53) (.tip 53))) (.tip 1))) (.pair 43 (.three 52 568233 653591 578835 (.pair 172
  (.three 50 496295 700437 623855 (.pair 171 (.tip 50) (.tip 49)) (.tip 51) (.tip 51))
  (.three 50 492306 704426 623855 (.tip 49) (.tip 51) (.tip 51))) (.three 62 645510 591516
  526378 (.tip 54) (.tip 57) (.tip 57)) (.pair 172 (.three 62 648897 594359 520147 (.three
  55 615287 616715 545225 (.tip 54) (.tip 53) (.pair 171 (.tip 53) (.tip 53))) (.tip
  57) (.pair 171 (.three 60 679998 559397 494647 (.tip 56) (.tip 57) (.tip 1)) (.tip
  1))) (.pair 99 (.three 53 634274 607652 536999 (.tip 54) (.tip 53) (.tip 53)) (.tip
  1)))) (.three 51 552660 683155 600173 (.three 49 459644 742950 657972 (.tip 48) (.tip 49)
  (.pair 37 (.tip 49) (.tip 49))) (.tip 54) (.pair 99 (.pair 37 (.three 55 618225
  616715 542288 (.tip 54) (.tip 53) (.three 62 649998 594359 519046 (.tip 53) (.tip 56)
  (.pair 48 (.tip 58) (.three 63 664219 581636 508717 (.tip 56) (.tip 58) (.tip 58)))))
  (.three 55 618225 616715 542288 (.tip 54) (.tip 53) (.tip 53))) (.tip 1)))))) (.pair 99
  (.pair 155 (.three 49 460294 742300 657972 (.pair 143 (.pair 6 (.three 48 373861 798907
  716770 (.tip 48) (.tip 49) (.tip 48)) (.three 48 373861 798907 716770 (.pair 68 (.tip
  48) (.tip 48)) (.tip 49) (.tip 48))) (.pair 18 (.pair 67 (.three 48 374467 798300
  716770 (.tip 48) (.tip 49) (.tip 48)) (.three 48 363426 809341 716770 (.pair 159 (.tip
  0) (.tip 0)) (.tip 48) (.tip 48))) (.three 48 363426 809341 716770 (.tip 0) (.tip
  48) (.tip 48)))) (.pair 6 (.three 52 577318 644506 578835 (.tip 51) (.tip 54) (.tip
  54)) (.three 52 577318 644506 578835 (.tip 51) (.tip 54) (.tip 54))) (.pair 18 (.pair
  67 (.three 52 577318 653591 569750 (.tip 51) (.tip 54) (.three 53 638817 607652 532457
  (.tip 54) (.tip 53) (.tip 16))) (.three 52 577318 653591 569750 (.pair 159 (.tip 51)
  (.three 50 496295 704426 619866 (.tip 49) (.tip 51) (.tip 51))) (.tip 54) (.pair 69
  (.pair 159 (.tip 54) (.three 55 617937 616715 542575 (.tip 54) (.tip 53) (.tip 53)))
  (.three 53 638817 607652 532457 (.tip 54) (.tip 53) (.tip 16))))) (.pair 69 (.three 52
  568233 653591 578835 (.three 50 496295 704426 619866 (.tip 49) (.tip 51) (.tip 51)) (.tip
  54) (.pair 156 (.tip 18) (.tip 54))) (.tip 51)))) (.pair 18 (.three 51 548916 686625
  600448 (.pair 67 (.three 49 469445 742950 648171 (.tip 48) (.tip 49) (.tip 51)) (.three
  49 469445 742950 648171 (.tip 48) (.tip 49) (.pair 159 (.tip 51) (.tip 51)))) (.tip
  51) (.pair 67 (.three 55 618087 616715 542425 (.tip 54) (.tip 53) (.tip 16)) (.pair
  69 (.pair 159 (.three 54 604692 646922 560028 (.tip 51) (.tip 54) (.tip 53)) (.three
  54 604692 646922 560028 (.tip 51) (.tip 54) (.three 55 622567 616715 537945 (.tip 55)
  (.tip 53) (.tip 53)))) (.three 55 618087 616715 542425 (.tip 54) (.tip 53) (.three 62
  649998 594359 519046 (.tip 53) (.tip 56) (.tip 16)))))) (.pair 39 (.pair 129 (.three 50
  496295 704426 619866 (.three 49 459644 742950 657972 (.tip 48) (.tip 49) (.tip 49)) (.tip
  51) (.pair 156 (.tip 51) (.three 52 577318 653591 569750 (.tip 51) (.tip 54) (.tip
  54)))) (.three 50 496295 704426 619866 (.tip 49) (.tip 51) (.pair 156 (.tip 51) (.tip
  51)))) (.three 51 548916 686625 600448 (.tip 49) (.tip 51) (.tip 54))))) (.pair 94 (.pair
  6 (.tip 51) (.three 51 555341 672557 608090 (.tip 49) (.tip 54) (.tip 51))) (.three
  54 599489 639225 572928 (.tip 51) (.tip 54) (.tip 1))))) (.pair 21 (.pair 95 (.pair
  94 (.pair 6 (.tip 51) (.tip 51)) (.three 55 622567 608483 546177 (.tip 51) (.tip
  53) (.tip 53))) (.pair 40 (.three 55 622567 608483 546177 (.pair 0 (.tip 51) (.tip
  51)) (.tip 53) (.tip 53)) (.three 55 622567 608483 546177 (.three 52 568233 653591 578835
  (.three 51 543107 684792 608090 (.tip 50) (.tip 51) (.tip 51)) (.tip 54) (.tip 54))
  (.three 60 679998 558630 495414 (.tip 53) (.tip 57) (.tip 57)) (.three 60 679998 559397
  494647 (.tip 53) (.tip 57) (.tip 57))))) (.pair 97 (.three 69 743182 513990 456727 (.three
  53 637020 603756 538150 (.three 52 574463 647361 578835 (.tip 51) (.tip 54) (.tip 54))
  (.tip 29) (.three 57 698412 557757 493380 (.tip 53) (.tip 57) (.tip 57))) (.pair 34
  (.tip 29) (.tip 29)) (.pair 33 (.pair 202 (.pair 182 (.pair 196 (.three 65 777718
  511827 440610 (.three 65 769660 511827 448669 (.pair 170 (.tip 65) (.tip 65)) (.tip 65)
  (.pair 170 (.tip 65) (.tip 65))) (.tip 65) (.three 67 782346 482728 427514 (.pair 170
  (.tip 64) (.tip 64)) (.tip 66) (.pair 170 (.tip 66) (.pair 193 (.tip 66) (.tip
  66))))) (.three 67 782346 482728 427514 (.tip 65) (.tip 66) (.pair 176 (.tip 66) (.tip
  66)))) (.three 66 792108 481019 422209 (.tip 65) (.tip 66) (.pair 195 (.pair 176 (.tip
  0) (.tip 0)) (.pair 178 (.tip 0) (.tip 15))))) (.pair 194 (.three 66 792108 481019
  422209 (.tip 65) (.tip 66) (.tip 0)) (.pair 206 (.tip 65) (.pair 34 (.tip 65)
  (.tip 65))))) (.pair 34 (.tip 65) (.tip 65)))) (.pair 34 (.three 66 792108 477227 426001
  (.tip 29) (.tip 29) (.tip 66)) (.pair 191 (.tip 29) (.three 66 792108 477227 426001
  (.tip 65) (.tip 47) (.tip 66))))))))

private theorem left_ok : inspect rows base accept (tighten (fun _ => 1000000) 2 610000) left = true :=
  by decide +kernel

private theorem right_ok : inspect rows base accept (tighten (fun _ => 1000000) 3 610000) right = true :=
  by decide +kernel

private theorem upper_ok : inspect rows extra accept (fun _ => 1000000) upperTree = true :=
  by decide +kernel

private theorem cap {n : ℕ} (hn14 : 14 ≤ n) (p : ℕ) (_ : 0 < p) :
    low 9 1000000 n p ≤ 1000000 :=
  (Nat.sub_le _ _).trans (Nine.level_max ((show 9 ≤ 14 by decide).trans hn14) 1000000 p)

private theorem cap_one {n p : ℕ} (hn14 : 14 ≤ n) (hp : low 9 1000000 n p ≤ 610000)
    (q : ℕ) (hq : 0 < q) :
    low 9 1000000 n q ≤ tighten (fun _ => 1000000) p 610000 q := by
  unfold tighten
  split
  · rename_i heq
    subst q
    exact le_min (cap hn14 p hq) hp
  · exact cap hn14 q hq

private theorem info : ∀ v ∈ excluded, v.b + v.d = 2*v.a ∧ v.b ≠ v.d ∧
    (v.map P68.m).sum ≤ 368 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P68.m).dot (levels n) ≤ 151999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P68.m).dot (levels n) ≤ 151999000 := by
    intro A o r hx ht h
    unfold accept at h
    exact test_le hx ht (List.all_eq_true.mp h v hv)
  have he := base_hold hn hn14
  by_cases h2 : (levels n).a ≤ 610000
  · exact sound hr he finish (cap_one (p:=2) hn14 h2) left_ok
  by_cases h3 : (levels n).b ≤ 610000
  · exact sound hr he finish (cap_one (p:=3) hn14 h3) right_ok
  have hh := SumSharp.height_of_two_three hn hn14 (lt_of_not_ge h2) (lt_of_not_ge h3)
  exact sound hr (extra_holds hh hn14) finish (cap hn14) upper_ok

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  obtain ⟨hap,hne,hsmall⟩ := info _ h
  have hr := rows_hold hij hj hbad ht hd hap hne
  have hu := upper (large hij hj hbad) (by omega) h hr
  obtain ⟨F,hF,hb,hv⟩ := P68.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=368) (E:=152) (C:=4672) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.WideFour
