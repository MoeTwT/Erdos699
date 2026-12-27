module

public import Erdos699.EightEarlyMiddleTree
public import Erdos699.EightEarlyOnlyFourRows
public import Erdos699.EightEarlyOnlyFourPairs
public import Erdos699.EightEarlyOnlyFourPoly50

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OnlyFour
open Slots Nine Fourteen Grid
open LastFive (Branch test test_le)
open MiddleTwo (inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 55000000

def excluded : List Quad := [⟨1,0,4,2⟩]

private def accept (U : Quad) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P50.m) U r 156999000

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
  (.pair 40 (.pair 155 (.pair 143 (.pair 68 (.three 55 463627 738967 657972 (.pair 119
  (.three 53 374467 798300 716770 (.three 51 331913 843150 764555 (.tip 51) (.tip 53) (.tip
  52)) (.tip 54) (.tip 54)) (.three 53 374467 798300 716770 (.pair 6 (.tip 52) (.three
  51 331913 843150 764555 (.tip 51) (.tip 53) (.tip 52))) (.pair 6 (.tip 54) (.tip
  54)) (.tip 54))) (.pair 119 (.three 58 549466 678433 608090 (.three 56 496295 700437 623855
  (.tip 55) (.tip 67) (.tip 49)) (.three 59 576696 645129 578835 (.tip 58) (.tip 64)
  (.tip 64)) (.tip 58)) (.pair 6 (.three 58 549466 678433 608090 (.tip 49) (.three 59
  576696 645129 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58)) (.three 58 549466 678433
  608090 (.three 56 496295 700437 623855 (.tip 55) (.tip 67) (.tip 49)) (.three 59 576696
  645129 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58)))) (.tip 49)) (.three 55 463627
  738967 657972 (.pair 37 (.pair 95 (.three 54 426669 785654 698925 (.three 53 374467 798300
  716770 (.tip 53) (.tip 54) (.tip 53)) (.tip 54) (.tip 54)) (.pair 0 (.pair 93
  (.three 54 426669 785654 698925 (.tip 53) (.tip 54) (.tip 54)) (.three 54 426669 785654
  698925 (.tip 53) (.tip 54) (.tip 54))) (.tip 54))) (.three 53 374467 798300 716770 (.pair
  92 (.three 51 331913 843150 764555 (.tip 51) (.tip 53) (.tip 52)) (.tip 52)) (.pair
  92 (.tip 54) (.tip 54)) (.tip 54))) (.pair 93 (.pair 92 (.three 58 549466 678433
  608090 (.three 56 496295 700437 623855 (.tip 55) (.tip 67) (.tip 49)) (.three 59 576696
  645129 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58)) (.three 58 549466 678433 608090
  (.three 56 496295 700437 623855 (.tip 55) (.tip 67) (.tip 49)) (.three 59 576696 645129
  578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58))) (.pair 0 (.three 58 549466 678433
  608090 (.tip 49) (.three 59 576696 645129 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip
  58)) (.three 58 549466 678433 608090 (.tip 49) (.tip 50) (.tip 58)))) (.pair 12 (.three
  58 550696 686625 598668 (.tip 49) (.tip 58) (.tip 50)) (.three 58 550696 686625 598668
  (.tip 49) (.tip 58) (.tip 50))))) (.pair 67 (.three 55 474991 727603 657972 (.pair 93
  (.pair 92 (.three 53 374467 798300 716770 (.tip 52) (.three 54 444507 767816 698925 (.tip
  54) (.tip 55) (.tip 54)) (.tip 54)) (.three 53 374467 798300 716770 (.tip 52) (.tip
  54) (.tip 54))) (.pair 37 (.pair 0 (.three 54 432351 779972 698925 (.tip 53) (.tip
  54) (.tip 54)) (.three 54 432351 779972 698925 (.tip 53) (.tip 54) (.tip 54))) (.three
  53 374467 798300 716770 (.tip 52) (.tip 54) (.tip 54)))) (.pair 93 (.pair 92 (.three
  58 555148 672751 608090 (.three 67 525605 697196 617452 (.tip 49) (.tip 67) (.tip 67))
  (.three 59 577318 644506 578835 (.tip 59) (.tip 64) (.tip 64)) (.tip 58)) (.three 58
  555148 672751 608090 (.tip 49) (.three 59 577318 644506 578835 (.tip 59) (.tip 64) (.tip
  64)) (.tip 58))) (.pair 0 (.three 58 555148 672751 608090 (.tip 49) (.tip 50) (.tip
  58)) (.three 58 555148 672751 608090 (.tip 49) (.tip 50) (.tip 58)))) (.pair 37 (.three
  58 550696 686625 598668 (.tip 49) (.tip 58) (.tip 50)) (.three 58 550696 686625 598668
  (.tip 49) (.tip 58) (.tip 50)))) (.three 54 432103 780219 698925 (.three 51 324525 850538
  764555 (.pair 18 (.pair 36 (.tip 51) (.tip 51)) (.tip 51)) (.three 53 374467 798300
  716770 (.tip 52) (.tip 54) (.tip 53)) (.pair 18 (.tip 52) (.tip 52))) (.three 67
  526291 696510 617452 (.three 55 474333 728261 657972 (.tip 54) (.tip 49) (.tip 55)) (.three
  59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58)) (.pair 18 (.three
  67 527066 697196 615991 (.three 55 472879 742950 644738 (.tip 54) (.tip 55) (.tip 49))
  (.tip 58) (.three 59 570539 653591 576530 (.tip 58) (.tip 64) (.pair 36 (.tip 64)
  (.three 64 599095 646922 565625 (.three 59 577318 653591 569750 (.tip 59) (.tip 64) (.tip
  64)) (.tip 64) (.tip 64))))) (.three 67 527066 697196 615991 (.three 55 472879 742950 644738
  (.tip 54) (.tip 55) (.tip 49)) (.tip 58) (.pair 156 (.tip 58) (.three 59 570539
  653591 576530 (.tip 58) (.tip 64) (.tip 64)))))))) (.pair 67 (.three 56 496295 704426 619866
  (.tip 54) (.tip 58) (.pair 37 (.tip 58) (.tip 58))) (.pair 18 (.three 56 496295
  704426 619866 (.three 54 445355 789191 676702 (.tip 54) (.tip 54) (.tip 55)) (.tip 58)
  (.three 59 568601 653591 578467 (.tip 58) (.tip 64) (.pair 36 (.tip 64) (.three 64
  598126 646922 566593 (.three 59 577318 653591 569750 (.tip 59) (.tip 59) (.tip 64)) (.tip
  64) (.tip 64))))) (.pair 156 (.pair 129 (.three 55 476561 742950 641055 (.tip 54) (.tip
  49) (.three 67 533439 697196 609619 (.tip 49) (.tip 58) (.tip 58))) (.three 55 476561
  742950 641055 (.tip 54) (.tip 49) (.tip 49))) (.three 56 496295 704426 619866 (.tip 54)
  (.tip 58) (.three 59 568601 653591 578467 (.tip 58) (.tip 64) (.tip 64))))))) (.pair 61
  (.pair 81 (.pair 46 (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64))
  (.pair 79 (.pair 23 (.three 59 574606 647218 578835 (.tip 58) (.tip 64) (.tip 64))
  (.three 59 574606 647218 578835 (.tip 58) (.tip 64) (.tip 64))) (.three 59 568233 653591
  578835 (.tip 58) (.tip 64) (.tip 64)))) (.pair 124 (.pair 4 (.pair 157 (.tip 71)
  (.tip 71)) (.tip 71)) (.pair 88 (.pair 82 (.tip 64) (.tip 50)) (.tip 58)))) (.pair
  12 (.pair 43 (.three 56 496295 700437 623855 (.three 54 455503 756820 698925 (.tip 54)
  (.tip 55) (.tip 54)) (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64))
  (.pair 14 (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58)))
  (.three 56 492306 704426 623855 (.tip 54) (.tip 58) (.three 59 568233 653591 578835 (.tip
  58) (.tip 64) (.tip 64)))) (.pair 18 (.three 56 492306 704426 623855 (.three 54 429632
  789191 692424 (.tip 52) (.tip 54) (.tip 54)) (.tip 58) (.pair 36 (.three 59 568233
  653591 578835 (.tip 58) (.tip 64) (.tip 64)) (.three 59 568233 653591 578835 (.tip 58)
  (.tip 64) (.three 64 597942 646922 566777 (.three 59 577318 653591 569750 (.tip 59) (.tip
  59) (.tip 64)) (.tip 64) (.tip 64))))) (.three 56 492306 704426 623855 (.pair 129 (.three
  54 429632 789191 692424 (.tip 52) (.tip 54) (.tip 54)) (.three 54 429632 789191 692424
  (.tip 52) (.tip 54) (.tip 54))) (.tip 58) (.pair 156 (.pair 129 (.pair 108 (.three
  67 542039 697196 601019 (.tip 67) (.tip 58) (.tip 58)) (.tip 58)) (.tip 58)) (.three
  59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64))))))))

private def right : Branch :=
  (.pair 21 (.pair 40 (.pair 94 (.pair 68 (.pair 119 (.tip 70) (.tip 70)) (.pair
  93 (.tip 70) (.tip 70))) (.pair 0 (.pair 93 (.three 66 687995 563374 498936 (.pair
  95 (.three 63 663235 585240 522459 (.tip 60) (.tip 62) (.tip 63)) (.three 63 663235
  585240 522459 (.tip 60) (.tip 62) (.tip 63))) (.pair 95 (.three 68 702639 543202 483469
  (.tip 66) (.tip 29) (.tip 68)) (.three 68 702639 543202 483469 (.tip 66) (.tip 29)
  (.tip 68))) (.tip 66)) (.three 66 687995 563374 498936 (.three 63 663235 585240 522459 (.tip
  60) (.tip 62) (.tip 63)) (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip
  68)) (.tip 66))) (.three 66 687995 563374 498936 (.three 63 663235 585240 522459 (.tip 60)
  (.tip 62) (.tip 63)) (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip 68))
  (.tip 66)))) (.pair 81 (.pair 23 (.pair 46 (.three 66 687995 563374 498936 (.pair 3
  (.three 63 663235 585240 522459 (.tip 60) (.tip 62) (.tip 63)) (.three 63 663235 585240
  522459 (.tip 60) (.tip 62) (.tip 63))) (.pair 3 (.three 68 702639 543202 483469 (.tip
  66) (.tip 29) (.tip 68)) (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip
  68))) (.tip 66)) (.three 66 687995 563374 498936 (.three 63 663235 585240 522459 (.tip 60)
  (.tip 62) (.tip 63)) (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip 68))
  (.tip 66))) (.three 66 687995 563374 498936 (.three 63 663235 585240 522459 (.tip 60) (.tip
  62) (.tip 63)) (.pair 35 (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip
  68)) (.tip 66)) (.tip 66))) (.pair 91 (.pair 4 (.pair 157 (.tip 60) (.tip 60))
  (.tip 60)) (.pair 83 (.pair 157 (.three 62 683302 573190 513226 (.tip 63) (.tip 66)
  (.tip 62)) (.pair 114 (.three 63 668792 579682 522459 (.tip 60) (.tip 62) (.tip 62))
  (.three 62 683302 573190 513226 (.tip 63) (.tip 66) (.tip 62)))) (.three 66 687995 563374
  498936 (.tip 63) (.tip 66) (.tip 66)))))) (.pair 80 (.pair 91 (.pair 4 (.pair 81
  (.tip 60) (.pair 157 (.tip 60) (.tip 60))) (.tip 60)) (.pair 83 (.pair 157 (.pair
  35 (.three 62 683302 573190 513226 (.tip 63) (.tip 66) (.tip 62)) (.three 62 683302
  573190 513226 (.tip 63) (.tip 66) (.tip 62))) (.pair 114 (.three 63 668792 579682 522459
  (.tip 60) (.tip 62) (.tip 62)) (.three 62 683302 573190 513226 (.tip 63) (.tip 66)
  (.tip 62)))) (.three 66 694491 556879 498936 (.three 63 666483 581992 522459 (.tip 60) (.tip
  62) (.tip 62)) (.three 68 702639 543202 483469 (.tip 68) (.tip 29) (.tip 68)) (.tip
  66)))) (.pair 34 (.pair 50 (.three 68 702639 543202 483469 (.tip 62) (.tip 69) (.tip
  69)) (.three 69 783416 508304 461735 (.three 68 702639 543202 483469 (.tip 62) (.tip 29)
  (.tip 69)) (.pair 54 (.tip 61) (.three 61 817336 471396 434574 (.tip 61) (.tip 73)
  (.tip 73))) (.tip 73))) (.pair 97 (.three 61 808921 479811 434574 (.three 68 702639 543202
  483469 (.tip 62) (.tip 69) (.tip 69)) (.three 73 881781 431534 408044 (.tip 73) (.tip
  29) (.tip 73)) (.tip 73)) (.pair 101 (.three 61 817336 471396 434574 (.tip 69) (.tip
  73) (.tip 73)) (.three 73 881781 431534 408044 (.three 61 811461 477271 434574 (.tip 69)
  (.tip 73) (.tip 73)) (.pair 30 (.tip 24) (.tip 47)) (.tip 73)))))))

private def upperTree : Branch :=
  (.pair 187 (.pair 40 (.pair 155 (.pair 94 (.pair 143 (.pair 68 (.three 55 473680
  728915 657972 (.pair 119 (.three 53 374467 798300 716770 (.three 51 331913 843150 764555 (.tip
  51) (.tip 53) (.tip 52)) (.tip 54) (.tip 54)) (.three 53 374467 798300 716770 (.pair
  6 (.tip 52) (.three 51 331913 843150 764555 (.tip 51) (.tip 53) (.tip 52))) (.pair
  6 (.tip 54) (.three 54 443851 768471 698925 (.tip 54) (.tip 55) (.tip 54))) (.tip
  54))) (.pair 119 (.three 58 563175 664723 608090 (.three 67 528531 694271 617452 (.tip 49)
  (.tip 58) (.tip 58)) (.three 64 602048 636666 572928 (.three 59 577318 644506 578835 (.tip
  59) (.tip 64) (.tip 64)) (.tip 64) (.tip 64)) (.tip 50)) (.pair 6 (.three 58
  563175 664723 608090 (.tip 49) (.tip 50) (.tip 50)) (.three 58 563175 664723 608090 (.three
  67 528531 694271 617452 (.tip 49) (.tip 58) (.tip 58)) (.three 64 602048 636666 572928
  (.three 59 577318 644506 578835 (.tip 59) (.tip 64) (.tip 64)) (.tip 64) (.tip 64))
  (.tip 50)))) (.three 58 560748 686625 588615 (.tip 49) (.tip 50) (.tip 50))) (.three 55
  473680 728915 657972 (.pair 37 (.pair 93 (.pair 92 (.three 54 431695 780627 698925 (.three
  53 374467 798300 716770 (.tip 53) (.tip 54) (.tip 53)) (.tip 54) (.tip 54)) (.three
  54 431695 780627 698925 (.tip 53) (.tip 54) (.tip 54))) (.pair 0 (.three 54 431695
  780627 698925 (.tip 53) (.tip 54) (.tip 54)) (.three 54 431695 780627 698925 (.tip 53)
  (.tip 54) (.tip 54)))) (.three 53 374467 798300 716770 (.pair 92 (.three 51 331913 843150
  764555 (.tip 51) (.tip 53) (.tip 52)) (.tip 52)) (.pair 92 (.three 54 443851 768471
  698925 (.tip 54) (.tip 55) (.tip 54)) (.tip 54)) (.tip 54))) (.pair 93 (.pair 92
  (.three 58 563175 664723 608090 (.three 67 528531 694271 617452 (.tip 49) (.tip 58) (.tip
  58)) (.three 64 602048 636666 572928 (.three 59 577318 644506 578835 (.tip 59) (.tip 64)
  (.tip 64)) (.three 71 612800 619361 552627 (.tip 64) (.tip 65) (.tip 65)) (.tip 64))
  (.tip 50)) (.three 58 563175 664723 608090 (.three 67 528531 694271 617452 (.tip 49) (.tip
  58) (.tip 58)) (.three 64 602048 636666 572928 (.tip 64) (.tip 64) (.tip 64)) (.tip
  50))) (.pair 0 (.three 58 563175 664723 608090 (.tip 49) (.tip 50) (.tip 50)) (.three
  58 563175 664723 608090 (.tip 49) (.tip 50) (.tip 50)))) (.pair 12 (.three 58 560748
  686625 588615 (.tip 49) (.tip 50) (.tip 50)) (.three 58 560748 686625 588615 (.tip 49)
  (.tip 50) (.tip 50))))) (.pair 67 (.three 56 492306 704426 623855 (.pair 93 (.three 54
  423131 789191 698925 (.pair 92 (.three 53 366643 806124 716770 (.tip 52) (.tip 53) (.tip
  53)) (.three 53 366643 806124 716770 (.tip 52) (.tip 53) (.tip 53))) (.pair 92 (.three
  54 456430 755892 698925 (.tip 54) (.tip 55) (.tip 54)) (.three 54 456430 755892 698925
  (.tip 54) (.tip 55) (.tip 54))) (.tip 54)) (.pair 37 (.pair 0 (.three 54 441008
  771314 698925 (.tip 54) (.tip 55) (.tip 54)) (.three 54 441008 771314 698925 (.tip 54)
  (.tip 55) (.tip 54))) (.three 54 423131 789191 698925 (.tip 52) (.tip 54) (.tip 54))))
  (.pair 93 (.pair 92 (.three 59 573752 648073 578835 (.three 58 548612 679286 608090 (.tip
  67) (.tip 58) (.tip 58)) (.three 71 608162 623999 552627 (.tip 64) (.tip 65) (.tip
  65)) (.tip 50)) (.three 59 573752 648073 578835 (.tip 58) (.tip 64) (.tip 50))) (.pair
  0 (.three 59 573752 648073 578835 (.tip 58) (.tip 64) (.tip 50)) (.three 59 573752
  648073 578835 (.tip 58) (.tip 64) (.tip 50)))) (.pair 37 (.tip 50) (.three 59 576659
  653591 570409 (.tip 58) (.tip 50) (.tip 64)))) (.three 54 442156 770167 698925 (.three 51
  329552 845512 764555 (.pair 18 (.pair 36 (.tip 51) (.tip 51)) (.tip 51)) (.three 53
  374467 798300 716770 (.tip 52) (.tip 54) (.tip 54)) (.pair 18 (.tip 52) (.tip 52)))
  (.three 67 541370 681432 617452 (.three 56 492306 704426 623855 (.tip 55) (.tip 67) (.tip
  67)) (.three 59 577318 644506 578835 (.tip 58) (.tip 64) (.tip 50)) (.tip 50)) (.pair
  18 (.three 67 537119 697196 605939 (.three 55 476561 742950 641055 (.tip 54) (.tip 49)
  (.tip 49)) (.tip 50) (.pair 36 (.tip 50) (.three 59 577318 653591 569750 (.tip 58)
  (.tip 50) (.three 71 610572 623999 550217 (.tip 64) (.tip 65) (.three 65 620200 616715
  540312 (.three 65 615248 616715 545265 (.tip 71) (.tip 65) (.tip 65)) (.tip 65) (.three
  70 624069 604946 534276 (.tip 65) (.tip 70) (.three 72 626708 599606 530879 (.tip 70)
  (.tip 72) (.tip 72)))))))) (.three 67 537119 697196 605939 (.three 55 476561 742950 641055 (.tip
  54) (.tip 49) (.tip 49)) (.tip 50) (.pair 156 (.tip 58) (.three 59 577318 653591
  569750 (.tip 58) (.tip 50) (.tip 64)))))))) (.pair 99 (.pair 67 (.three 56 496295 700437
  623855 (.pair 37 (.pair 93 (.three 54 443003 769320 698925 (.three 53 374467 798300 716770
  (.tip 53) (.tip 54) (.tip 54)) (.three 55 464785 737810 657972 (.tip 54) (.tip 55)
  (.tip 55)) (.tip 54)) (.pair 0 (.three 54 443003 769320 698925 (.tip 54) (.tip 55)
  (.tip 54)) (.three 54 443003 769320 698925 (.tip 54) (.tip 55) (.tip 54)))) (.three 54
  423131 789191 698925 (.three 53 366643 806124 716770 (.tip 52) (.tip 53) (.tip 53)) (.three
  55 459644 742950 657972 (.tip 54) (.tip 55) (.tip 55)) (.tip 54))) (.pair 0 (.pair
  93 (.three 64 607193 631520 572928 (.three 59 568233 653591 578835 (.tip 58) (.tip 64)
  (.tip 64)) (.pair 95 (.three 60 642683 598093 538150 (.tip 60) (.tip 63) (.tip 63))
  (.three 60 642683 598093 538150 (.tip 60) (.tip 63) (.tip 63))) (.tip 64)) (.three 64
  607193 631520 572928 (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64)) (.three
  60 642683 598093 538150 (.tip 60) (.tip 63) (.tip 63)) (.tip 64))) (.three 64 607193
  631520 572928 (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64)) (.three 60
  642683 598093 538150 (.tip 60) (.tip 63) (.tip 63)) (.tip 64))) (.pair 37 (.three 71
  608162 623999 552627 (.tip 58) (.tip 63) (.three 60 645366 607652 525907 (.tip 60) (.tip
  63) (.tip 63))) (.three 71 608162 623999 552627 (.tip 58) (.tip 63) (.pair 12 (.tip
  63) (.three 60 645366 607652 525907 (.tip 60) (.tip 63) (.tip 63)))))) (.three 55 460294
  742300 657972 (.three 51 331913 843150 764555 (.pair 18 (.tip 51) (.tip 51)) (.three 53
  374467 798300 716770 (.tip 53) (.tip 54) (.tip 54)) (.pair 18 (.tip 57) (.tip 57)))
  (.three 59 577318 644506 578835 (.three 67 528910 693892 617452 (.tip 55) (.tip 58) (.tip
  58)) (.three 72 627993 598175 531024 (.tip 64) (.tip 63) (.tip 63)) (.tip 50)) (.pair
  69 (.pair 18 (.three 59 568233 653591 578835 (.three 67 526659 697196 616398 (.tip 55)
  (.tip 58) (.tip 58)) (.tip 50) (.pair 39 (.pair 36 (.tip 50) (.three 71 608162
  623999 552627 (.three 64 597023 646922 567696 (.tip 59) (.tip 64) (.tip 64)) (.tip 65)
  (.three 65 620249 616715 540264 (.three 71 614172 623999 546617 (.tip 71) (.tip 71) (.tip
  65)) (.tip 65) (.three 70 625347 604946 532999 (.three 70 622592 604946 535753 (.tip 65)
  (.tip 70) (.tip 70)) (.tip 70) (.three 72 627993 599606 529593 (.tip 72) (.tip 72)
  (.tip 10)))))) (.three 71 613533 623999 547256 (.tip 64) (.tip 60) (.pair 36 (.tip 60)
  (.three 72 627721 599606 529865 (.tip 65) (.tip 60) (.tip 31)))))) (.pair 156 (.three 67
  525605 697196 617452 (.tip 55) (.tip 58) (.tip 58)) (.three 59 568233 653591 578835 (.tip
  49) (.tip 50) (.pair 39 (.tip 50) (.tip 50))))) (.three 59 577318 653591 569750 (.tip
  49) (.tip 50) (.three 72 627993 599606 529593 (.tip 64) (.tip 63) (.tip 63)))))) (.pair
  0 (.three 64 599489 639225 572928 (.pair 93 (.three 67 537485 685317 617452 (.three 56
  493448 703284 623855 (.tip 55) (.tip 67) (.tip 67)) (.three 59 568233 653591 578835 (.tip
  58) (.tip 59) (.tip 59)) (.tip 58)) (.three 67 537485 685317 617452 (.three 56 493448
  703284 623855 (.tip 55) (.tip 67) (.tip 67)) (.tip 58) (.tip 58))) (.pair 93 (.three
  63 658539 589935 522459 (.pair 95 (.three 70 623426 604112 535753 (.tip 64) (.tip 60)
  (.tip 60)) (.three 70 623426 604112 535753 (.tip 64) (.tip 60) (.tip 60))) (.pair 95
  (.three 62 687071 569421 513226 (.tip 63) (.tip 66) (.tip 62)) (.three 62 687071 569421
  513226 (.tip 63) (.tip 66) (.tip 62))) (.tip 62)) (.three 63 658539 589935 522459 (.three
  70 623426 604112 535753 (.tip 64) (.tip 60) (.tip 60)) (.three 62 687071 569421 513226
  (.tip 63) (.tip 66) (.tip 62)) (.tip 62))) (.tip 1)) (.three 64 599489 639225 572928
  (.three 67 537485 685317 617452 (.tip 49) (.tip 58) (.tip 58)) (.three 63 658539 589935
  522459 (.three 70 623426 604112 535753 (.tip 64) (.tip 60) (.tip 60)) (.three 62 687071
  569421 513226 (.tip 63) (.tip 66) (.tip 62)) (.tip 62)) (.tip 1))))) (.pair 99 (.pair
  67 (.three 58 548916 686625 600448 (.three 55 469445 742950 648171 (.tip 54) (.tip 49)
  (.tip 49)) (.tip 50) (.pair 37 (.three 65 618087 616715 542425 (.tip 50) (.tip 63)
  (.tip 63)) (.three 65 618087 616715 542425 (.tip 50) (.tip 63) (.pair 12 (.tip 63)
  (.tip 63))))) (.pair 39 (.pair 18 (.three 56 496295 704426 619866 (.three 54 445355 789191
  676702 (.tip 54) (.tip 54) (.tip 55)) (.tip 50) (.three 59 577318 653591 569750 (.pair
  36 (.tip 58) (.three 58 553408 686625 595956 (.tip 67) (.tip 58) (.tip 58))) (.tip
  50) (.pair 36 (.tip 64) (.three 71 611826 623999 548964 (.tip 64) (.tip 65) (.three
  65 622080 616715 538432 (.three 65 616814 616715 543698 (.tip 65) (.tip 65) (.tip 65))
  (.tip 65) (.three 72 626562 599606 531024 (.tip 70) (.tip 72) (.three 72 627993 599606
  529593 (.tip 72) (.tip 72) (.tip 10)))))))) (.pair 156 (.pair 129 (.three 55 476561 742950
  641055 (.tip 54) (.tip 49) (.three 67 533439 697196 609619 (.tip 49) (.tip 58) (.tip
  58))) (.three 55 476561 742950 641055 (.tip 54) (.tip 49) (.tip 49))) (.three 56 496295
  704426 619866 (.tip 54) (.tip 50) (.three 59 577318 653591 569750 (.tip 58) (.tip 50)
  (.tip 64))))) (.three 58 548916 686625 600448 (.three 55 469445 742950 648171 (.tip 54) (.tip
  49) (.tip 49)) (.tip 50) (.pair 69 (.three 64 604692 646922 560028 (.three 59 575656
  653591 571412 (.tip 58) (.tip 64) (.tip 64)) (.tip 64) (.pair 36 (.tip 60) (.three
  70 622592 604946 535753 (.tip 65) (.tip 60) (.tip 60)))) (.three 65 618087 616715 542425
  (.tip 50) (.tip 63) (.pair 109 (.tip 60) (.tip 63))))))) (.three 64 599489 639225 572928
  (.tip 49) (.tip 62) (.tip 1)))) (.pair 61 (.pair 35 (.three 65 616762 614289 546177
  (.pair 46 (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64)) (.pair 79
  (.pair 23 (.three 59 577318 644506 578835 (.tip 58) (.tip 64) (.tip 64)) (.three 59
  577318 644506 578835 (.tip 58) (.tip 64) (.tip 64))) (.three 59 568233 653591 578835 (.tip
  58) (.tip 64) (.tip 64)))) (.pair 46 (.three 63 670885 577589 522459 (.pair 3 (.tip
  63) (.tip 63)) (.pair 3 (.tip 62) (.tip 62)) (.tip 62)) (.pair 23 (.three 63
  670885 577589 522459 (.three 60 645366 595409 538150 (.tip 60) (.tip 63) (.tip 63)) (.tip
  62) (.tip 62)) (.three 63 670885 577589 522459 (.tip 63) (.tip 62) (.tip 62)))) (.tip
  62)) (.pair 8 (.pair 91 (.pair 4 (.pair 157 (.tip 60) (.tip 60)) (.tip 60))
  (.pair 157 (.three 62 682999 573494 513226 (.tip 63) (.tip 66) (.tip 62)) (.pair 114
  (.three 63 672455 576019 522459 (.tip 63) (.tip 62) (.tip 62)) (.tip 62)))) (.pair 82
  (.pair 157 (.three 60 644124 596651 538150 (.tip 50) (.three 62 683713 572779 513226 (.tip
  63) (.tip 66) (.tip 62)) (.tip 62)) (.three 60 644124 596651 538150 (.three 71 608162
  623999 552627 (.tip 64) (.tip 60) (.tip 60)) (.pair 90 (.three 63 672218 576257 522459
  (.tip 63) (.tip 62) (.tip 62)) (.three 62 683713 572779 513226 (.tip 63) (.tip 66)
  (.tip 62))) (.tip 62))) (.three 65 616762 614289 546177 (.three 59 568233 653591 578835 (.tip
  58) (.tip 64) (.tip 64)) (.three 63 670885 577589 522459 (.tip 63) (.tip 62) (.tip
  62)) (.pair 79 (.tip 62) (.tip 62)))))) (.pair 12 (.pair 99 (.pair 43 (.three 58
  553198 674700 608090 (.three 55 476561 726033 657972 (.tip 54) (.tip 49) (.tip 49)) (.three
  65 616230 614820 546177 (.tip 50) (.three 60 645366 595409 538150 (.tip 60) (.tip 63)
  (.tip 63)) (.tip 63)) (.pair 14 (.three 65 614335 616715 546177 (.tip 50) (.tip 63)
  (.pair 111 (.tip 63) (.tip 63))) (.three 65 614335 616715 546177 (.tip 50) (.tip 63)
  (.tip 63)))) (.three 67 533099 695069 612087 (.three 55 459644 742950 657972 (.tip 54) (.tip
  49) (.tip 49)) (.three 71 608162 623999 552627 (.tip 58) (.tip 63) (.tip 63)) (.three
  71 612406 623999 548383 (.tip 50) (.tip 63) (.pair 37 (.tip 63) (.tip 63))))) (.three
  64 599489 639225 572928 (.three 67 537485 685317 617452 (.three 56 493448 703284 623855 (.tip
  55) (.tip 67) (.tip 67)) (.tip 58) (.tip 58)) (.three 63 658539 589935 522459 (.three
  70 623426 604112 535753 (.tip 64) (.tip 60) (.tip 60)) (.three 62 687071 569421 513226
  (.tip 63) (.tip 66) (.tip 62)) (.tip 62)) (.three 63 658539 589935 522459 (.tip 64)
  (.tip 62) (.tip 1)))) (.pair 99 (.pair 39 (.pair 18 (.three 56 496295 704426 619866
  (.three 54 431627 789191 690430 (.tip 52) (.tip 54) (.tip 54)) (.tip 50) (.pair 36
  (.three 59 577318 653591 569750 (.tip 58) (.tip 50) (.tip 64)) (.three 59 577318 653591
  569750 (.three 58 553408 686625 595956 (.tip 67) (.tip 58) (.tip 58)) (.tip 50) (.three
  71 611826 623999 548964 (.tip 64) (.tip 65) (.three 65 622080 616715 538432 (.three 65
  616814 616715 543698 (.tip 65) (.tip 65) (.tip 65)) (.tip 65) (.three 72 626562 599606
  531024 (.tip 70) (.tip 72) (.three 72 627993 599606 529593 (.tip 72) (.tip 72) (.tip
  10)))))))) (.pair 156 (.pair 129 (.three 55 463697 742950 653920 (.three 53 374467 809341 705729
  (.tip 52) (.tip 54) (.tip 54)) (.tip 49) (.three 67 527006 697196 616051 (.three 56
  494624 704426 621538 (.tip 55) (.tip 56) (.tip 56)) (.tip 58) (.pair 108 (.tip 58)
  (.tip 58)))) (.three 55 463697 742950 653920 (.tip 57) (.tip 49) (.three 67 527006 697196
  616051 (.tip 49) (.tip 58) (.tip 58)))) (.three 56 496295 704426 619866 (.tip 48) (.tip
  50) (.three 59 577318 653591 569750 (.tip 58) (.tip 50) (.tip 64))))) (.three 67 532035
  697196 611023 (.three 54 449497 789191 672560 (.tip 54) (.tip 54) (.pair 67 (.tip 49)
  (.tip 49))) (.tip 50) (.pair 69 (.pair 36 (.three 64 599404 646922 565315 (.tip 58)
  (.tip 64) (.tip 64)) (.three 64 599404 646922 565315 (.three 59 568233 653591 578835 (.tip
  58) (.tip 59) (.tip 59)) (.tip 64) (.three 65 620155 616715 540358 (.tip 64) (.tip
  60) (.tip 60)))) (.three 71 612938 623999 547851 (.three 59 574492 653591 572577 (.tip 58)
  (.tip 64) (.tip 64)) (.tip 63) (.pair 67 (.tip 63) (.pair 109 (.three 60 645366
  607652 525907 (.tip 60) (.tip 60) (.tip 17)) (.tip 63))))))) (.three 64 599489 639225 572928
  (.tip 49) (.tip 62) (.tip 1)))))) (.pair 21 (.pair 40 (.pair 94 (.pair 68 (.pair
  119 (.three 59 571006 650819 578835 (.three 67 541945 680857 617452 (.tip 67) (.tip 58)
  (.tip 58)) (.three 71 608162 623999 552627 (.tip 64) (.tip 65) (.tip 65)) (.tip 50))
  (.pair 6 (.three 59 571006 650819 578835 (.tip 58) (.tip 64) (.tip 50)) (.three 59
  571006 650819 578835 (.three 67 541945 680857 617452 (.tip 67) (.tip 58) (.tip 58)) (.three
  71 608162 623999 552627 (.tip 64) (.tip 65) (.tip 65)) (.tip 50)))) (.pair 93 (.pair
  92 (.three 59 571006 650819 578835 (.three 67 541945 680857 617452 (.tip 67) (.tip 58)
  (.tip 58)) (.three 71 608162 623999 552627 (.tip 64) (.tip 65) (.tip 65)) (.tip 50))
  (.three 59 571006 650819 578835 (.three 67 541945 680857 617452 (.tip 67) (.tip 58) (.tip
  58)) (.tip 64) (.tip 50))) (.pair 0 (.three 59 571006 650819 578835 (.tip 58) (.tip
  64) (.tip 50)) (.three 59 571006 650819 578835 (.tip 58) (.tip 64) (.tip 50))))) (.pair
  0 (.three 70 625850 601688 535753 (.pair 93 (.three 59 568878 652946 578835 (.three 67
  540881 681921 617452 (.tip 67) (.tip 58) (.tip 58)) (.pair 95 (.tip 64) (.tip 64))
  (.tip 50)) (.three 59 568878 652946 578835 (.tip 58) (.tip 64) (.tip 50))) (.pair 93
  (.three 66 691881 559489 498936 (.pair 95 (.three 63 669334 579141 522459 (.tip 63) (.tip
  62) (.tip 62)) (.three 63 669334 579141 522459 (.tip 63) (.tip 62) (.tip 62))) (.pair
  95 (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip 68)) (.three 68 702639
  543202 483469 (.tip 66) (.tip 29) (.tip 68))) (.tip 66)) (.three 66 691881 559489 498936
  (.three 63 669334 579141 522459 (.tip 63) (.tip 62) (.tip 62)) (.three 68 702639 543202
  483469 (.tip 66) (.tip 29) (.tip 68)) (.tip 66))) (.tip 62)) (.three 70 625850 601688
  535753 (.three 59 568878 652946 578835 (.tip 58) (.tip 64) (.tip 50)) (.three 66 691881
  559489 498936 (.tip 62) (.tip 29) (.tip 66)) (.tip 62)))) (.pair 35 (.three 70 625850
  601688 535753 (.pair 46 (.three 59 568878 652946 578835 (.three 67 540881 681921 617452 (.tip
  67) (.tip 58) (.tip 58)) (.tip 64) (.tip 50)) (.three 59 568878 652946 578835 (.pair
  79 (.tip 58) (.tip 58)) (.pair 23 (.tip 64) (.tip 64)) (.tip 50))) (.pair 46
  (.three 66 691881 559489 498936 (.pair 3 (.three 63 669334 579141 522459 (.tip 63) (.tip
  62) (.tip 62)) (.three 63 669334 579141 522459 (.tip 63) (.tip 62) (.tip 62))) (.pair
  3 (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip 68)) (.three 68 702639
  543202 483469 (.tip 66) (.tip 29) (.tip 68))) (.tip 66)) (.pair 23 (.three 66 691881
  559489 498936 (.three 63 669334 579141 522459 (.tip 63) (.tip 62) (.tip 62)) (.three 68
  702639 543202 483469 (.tip 66) (.tip 29) (.tip 68)) (.tip 66)) (.three 66 691881 559489
  498936 (.three 63 669334 579141 522459 (.tip 63) (.tip 62) (.tip 62)) (.three 68 702639
  543202 483469 (.tip 66) (.tip 29) (.tip 68)) (.tip 66)))) (.three 66 692629 563374 494302
  (.tip 62) (.tip 66) (.tip 66))) (.pair 8 (.pair 91 (.pair 4 (.pair 157 (.tip
  60) (.tip 60)) (.tip 60)) (.pair 83 (.pair 157 (.three 66 687995 563374 498936 (.tip
  63) (.tip 66) (.tip 66)) (.pair 114 (.three 63 672455 576019 522459 (.tip 63) (.tip
  62) (.tip 62)) (.three 66 687995 563374 498936 (.tip 63) (.tip 66) (.tip 66)))) (.three
  66 693685 557685 498936 (.tip 62) (.tip 66) (.tip 66)))) (.pair 82 (.pair 83 (.pair
  157 (.three 60 645366 595409 538150 (.three 71 608708 623454 552627 (.tip 64) (.tip 60)
  (.tip 60)) (.three 66 688036 563333 498936 (.tip 63) (.tip 66) (.tip 66)) (.tip 62))
  (.three 60 645366 595409 538150 (.three 71 608708 623454 552627 (.tip 64) (.tip 60) (.tip
  60)) (.pair 114 (.pair 91 (.tip 60) (.three 63 672455 576019 522459 (.tip 63) (.tip
  62) (.tip 62))) (.three 66 688036 563333 498936 (.tip 63) (.tip 66) (.tip 66))) (.pair
  114 (.tip 62) (.tip 62)))) (.three 63 661221 587253 522459 (.three 65 616080 614971 546177
  (.tip 64) (.tip 60) (.tip 60)) (.three 68 699931 545910 483469 (.tip 62) (.tip 68)
  (.tip 68)) (.tip 62))) (.three 70 625850 601688 535753 (.pair 79 (.tip 50) (.tip 50))
  (.three 66 691881 559489 498936 (.tip 62) (.tip 66) (.tip 66)) (.pair 79 (.three 66
  692629 563374 494302 (.tip 62) (.tip 66) (.tip 66)) (.three 66 692629 563374 494302 (.tip
  62) (.tip 66) (.tip 66)))))))) (.pair 80 (.pair 8 (.pair 91 (.pair 4 (.pair 81
  (.tip 60) (.pair 157 (.tip 60) (.tip 60))) (.tip 60)) (.pair 83 (.pair 157 (.pair
  35 (.three 66 687995 563374 498936 (.tip 63) (.tip 66) (.tip 66)) (.three 66 687995
  563374 498936 (.tip 63) (.tip 66) (.tip 66))) (.pair 114 (.three 63 672455 576019 522459
  (.tip 63) (.tip 62) (.tip 62)) (.three 66 687995 563374 498936 (.tip 63) (.tip 66)
  (.tip 66)))) (.three 68 699931 545910 483469 (.tip 62) (.tip 29) (.tip 68)))) (.pair 82
  (.pair 83 (.pair 157 (.three 60 645366 595409 538150 (.three 71 608708 623454 552627 (.tip
  64) (.tip 60) (.tip 60)) (.pair 35 (.three 66 688036 563333 498936 (.tip 63) (.tip
  66) (.tip 66)) (.three 66 688036 563333 498936 (.tip 63) (.tip 66) (.tip 66))) (.tip
  62)) (.three 60 645366 595409 538150 (.three 71 608708 623454 552627 (.tip 64) (.tip 60)
  (.tip 60)) (.pair 114 (.pair 91 (.tip 60) (.three 63 672455 576019 522459 (.tip 63)
  (.tip 62) (.tip 62))) (.three 66 688036 563333 498936 (.tip 63) (.tip 66) (.tip 66)))
  (.pair 114 (.tip 62) (.tip 62)))) (.three 63 667987 580487 522459 (.three 65 619463 611588
  546177 (.tip 50) (.tip 60) (.tip 60)) (.three 68 702639 543202 483469 (.tip 62) (.tip
  29) (.tip 68)) (.tip 62))) (.three 72 627993 598175 531024 (.pair 79 (.three 59 577318
  644506 578835 (.tip 58) (.tip 64) (.tip 50)) (.three 59 569950 651875 578835 (.tip 58)
  (.tip 64) (.tip 50))) (.three 68 699931 545910 483469 (.pair 35 (.tip 62) (.tip 62))
  (.tip 29) (.tip 68)) (.pair 79 (.three 68 699994 545910 483406 (.tip 62) (.tip 68)
  (.tip 68)) (.three 68 699994 545910 483406 (.tip 62) (.tip 68) (.tip 68)))))) (.pair 97
  (.pair 175 (.three 72 627993 598175 531024 (.three 59 569950 651875 578835 (.tip 58) (.tip
  64) (.tip 50)) (.three 68 699931 545910 483469 (.tip 62) (.tip 29) (.tip 68)) (.three
  68 701371 545910 482030 (.tip 62) (.tip 68) (.tip 68))) (.pair 33 (.three 68 702639
  543202 483469 (.three 71 612441 619720 552627 (.tip 50) (.tip 62) (.tip 62)) (.pair 178
  (.pair 180 (.tip 69) (.tip 69)) (.three 61 817336 471396 434574 (.tip 69) (.tip 73)
  (.tip 73))) (.pair 176 (.pair 166 (.pair 180 (.three 69 771226 521368 460860 (.tip 68)
  (.tip 69) (.tip 69)) (.tip 69)) (.three 69 794341 521368 437745 (.tip 69) (.tip 69)
  (.tip 61))) (.pair 178 (.tip 69) (.three 61 817336 490699 415271 (.tip 69) (.tip 73)
  (.tip 73))))) (.pair 178 (.pair 180 (.three 68 702639 543202 483469 (.tip 62) (.tip 69)
  (.tip 69)) (.three 68 702639 543202 483469 (.tip 62) (.tip 69) (.tip 69))) (.three 61
  805155 483578 434574 (.three 68 702639 543202 483469 (.tip 62) (.tip 69) (.tip 69)) (.pair
  34 (.tip 73) (.tip 73)) (.tip 73))))) (.pair 34 (.pair 175 (.tip 29) (.pair 178
  (.pair 180 (.tip 69) (.three 69 787957 503763 461735 (.tip 69) (.tip 61) (.tip 69)))
  (.three 61 813127 475606 434574 (.tip 69) (.tip 73) (.tip 73)))) (.pair 169 (.pair 175
  (.tip 29) (.three 61 808753 479979 434574 (.tip 69) (.tip 73) (.tip 73))) (.three 73
  881781 431534 408044 (.tip 73) (.pair 30 (.tip 73) (.tip 47)) (.tip 73))))))))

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
    (v.map P50.m).sum ≤ 377 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : Valid rows (levels n).a (levels n).b (levels n).d) :
    (v.map P50.m).dot (levels n) ≤ 156999000 := by
  have finish : ∀ {A r}, (levels n).LE A →
      Cut.holds r (levels n).a (levels n).b (levels n).d → accept A r = true →
      (v.map P50.m).dot (levels n) ≤ 156999000 := by
    intro A r hx ht h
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
  obtain ⟨F,hF,hb,hv⟩ := P50.witness hij hj
  have hl := numerical (M:=377) (E:=157) (C:=3992) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.OnlyFour
