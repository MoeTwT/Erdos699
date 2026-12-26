module

public import Erdos699.EightEarlyMiddleTree
public import Erdos699.EightEarlyLaterRows
public import Erdos699.EightEarlyLaterPairs
public import Erdos699.EightEarlyLaterPoly35

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Later
open Slots Nine Fourteen Grid
open LastFive (Branch test test_le)
open MiddleTwo (inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 55000000

def excluded : List Quad := [⟨1,0,5,2⟩,⟨1,2,5,0⟩,⟨1,0,6,2⟩,⟨1,2,6,0⟩]

private def accept (U : Quad) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P35.m) U r 90999000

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
  (.pair 40 (.pair 142 (.pair 68 (.three 55 463298 739297 657972 (.pair 119 (.three 53
  374467 798300 716770 (.tip 52) (.three 54 438660 773662 698925 (.tip 54) (.tip 54) (.tip
  54)) (.tip 54)) (.three 53 374467 798300 716770 (.three 51 331766 843298 764555 (.tip 51)
  (.tip 53) (.tip 52)) (.pair 6 (.tip 54) (.tip 54)) (.tip 54))) (.pair 119 (.pair
  156 (.three 56 496295 700437 623855 (.pair 160 (.tip 55) (.tip 55)) (.pair 160 (.three
  67 541370 681432 617452 (.tip 67) (.tip 58) (.tip 58)) (.three 67 541370 681432 617452
  (.tip 67) (.tip 58) (.tip 58))) (.tip 58)) (.three 58 549301 678598 608090 (.tip 49)
  (.three 59 576613 645211 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58))) (.pair 6
  (.three 58 549301 678598 608090 (.three 56 496295 700437 623855 (.tip 55) (.tip 67) (.tip
  49)) (.three 59 576613 645211 578835 (.pair 161 (.tip 58) (.tip 58)) (.pair 161 (.tip
  64) (.tip 64)) (.tip 64)) (.tip 58)) (.three 58 549301 678598 608090 (.three 56 496295
  700437 623855 (.tip 55) (.tip 67) (.tip 49)) (.three 59 576613 645211 578835 (.pair 162
  (.tip 58) (.tip 58)) (.pair 162 (.tip 64) (.tip 64)) (.tip 64)) (.tip 58)))) (.tip
  49)) (.three 55 463298 739297 657972 (.pair 37 (.pair 93 (.pair 92 (.tip 54) (.tip
  54)) (.tip 54)) (.three 53 374467 798300 716770 (.tip 52) (.tip 54) (.tip 54))) (.pair
  95 (.three 58 549301 678598 608090 (.three 56 496295 700437 623855 (.tip 55) (.tip 67)
  (.tip 49)) (.three 59 576613 645211 578835 (.pair 162 (.tip 58) (.tip 58)) (.pair 162
  (.tip 64) (.tip 64)) (.tip 64)) (.tip 58)) (.pair 0 (.three 58 549301 678598 608090
  (.tip 49) (.three 59 576613 645211 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58))
  (.three 58 549301 678598 608090 (.tip 49) (.tip 50) (.tip 58)))) (.pair 37 (.tip 49)
  (.tip 49)))) (.pair 18 (.pair 67 (.three 55 474991 727603 657972 (.pair 93 (.three 53
  374467 798300 716770 (.tip 52) (.tip 54) (.tip 54)) (.three 53 374467 798300 716770 (.tip
  52) (.tip 54) (.tip 54))) (.pair 93 (.pair 92 (.three 58 555148 672751 608090 (.tip
  49) (.three 59 577318 644506 578835 (.tip 59) (.tip 64) (.tip 64)) (.tip 58)) (.three
  58 555148 672751 608090 (.tip 49) (.three 59 577318 644506 578835 (.tip 59) (.tip 64)
  (.tip 64)) (.tip 58))) (.three 58 555148 672751 608090 (.tip 49) (.pair 0 (.tip 50)
  (.tip 50)) (.tip 58))) (.tip 49)) (.three 54 448121 764201 698925 (.three 52 356918 834877
  762260 (.tip 52) (.tip 54) (.tip 52)) (.three 67 534300 688501 617452 (.three 56 492306
  704426 623855 (.tip 55) (.tip 67) (.tip 67)) (.three 59 571662 650163 578835 (.tip 58)
  (.tip 64) (.tip 64)) (.tip 58)) (.three 67 527066 697196 615991 (.tip 54) (.tip 58)
  (.tip 58)))) (.pair 155 (.three 54 432103 780219 698925 (.three 51 324525 850538 764555 (.tip
  51) (.tip 52) (.tip 52)) (.three 67 526291 696510 617452 (.tip 54) (.tip 58) (.tip
  58)) (.three 67 527066 697196 615991 (.tip 54) (.tip 58) (.tip 58))) (.three 56 496295
  704426 619866 (.pair 129 (.tip 54) (.tip 54)) (.tip 58) (.pair 129 (.tip 58) (.tip
  58)))))) (.pair 61 (.pair 81 (.pair 23 (.three 59 568233 653591 578835 (.tip 58) (.tip
  64) (.tip 64)) (.tip 58)) (.pair 8 (.tip 65) (.tip 58))) (.pair 12 (.three 56
  492306 704426 623855 (.tip 54) (.tip 58) (.tip 58)) (.pair 18 (.three 56 492306 704426
  623855 (.tip 48) (.tip 58) (.pair 36 (.tip 58) (.tip 58))) (.three 56 492306 704426
  623855 (.three 54 429632 789191 692424 (.tip 52) (.tip 54) (.tip 54)) (.tip 58) (.pair
  129 (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64)) (.tip 58)))))))

private def right : Branch :=
  (.pair 21 (.pair 40 (.pair 94 (.pair 68 (.pair 119 (.pair 156 (.tip 20) (.tip
  65)) (.pair 6 (.pair 161 (.tip 65) (.tip 65)) (.pair 162 (.tip 65) (.tip 65))))
  (.pair 93 (.pair 92 (.pair 162 (.tip 65) (.tip 65)) (.tip 65)) (.tip 65))) (.pair
  93 (.pair 157 (.pair 95 (.three 63 672455 576019 522459 (.three 60 645366 595409 538150
  (.tip 60) (.tip 63) (.tip 63)) (.three 66 694738 556632 498936 (.pair 92 (.three 62
  687606 568887 513226 (.tip 62) (.tip 66) (.tip 62)) (.tip 62)) (.pair 92 (.three 68
  701667 544174 483469 (.tip 66) (.three 68 702639 543202 483469 (.tip 68) (.tip 19) (.tip
  68)) (.tip 68)) (.three 68 701667 544174 483469 (.tip 66) (.tip 19) (.tip 68))) (.tip
  66)) (.tip 62)) (.three 63 672455 576019 522459 (.three 60 645366 595409 538150 (.tip 60)
  (.tip 63) (.tip 63)) (.three 66 694738 556632 498936 (.pair 63 (.tip 62) (.tip 62))
  (.three 68 701667 544174 483469 (.tip 66) (.pair 63 (.tip 19) (.tip 19)) (.tip 68))
  (.tip 66)) (.tip 62))) (.three 66 687995 563374 498936 (.tip 63) (.tip 66) (.tip 66)))
  (.pair 0 (.three 66 687995 563374 498936 (.three 63 663235 585240 522459 (.tip 60) (.tip
  62) (.tip 63)) (.pair 157 (.three 68 699931 545910 483469 (.tip 66) (.tip 68) (.tip
  68)) (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip 68))) (.tip 66)) (.three
  66 687995 563374 498936 (.tip 63) (.three 68 702639 543202 483469 (.tip 66) (.tip 29)
  (.tip 68)) (.tip 66))))) (.pair 35 (.pair 46 (.three 66 687995 563374 498936 (.tip 63)
  (.tip 66) (.tip 66)) (.three 66 687995 563374 498936 (.tip 63) (.tip 66) (.tip 66)))
  (.pair 91 (.pair 4 (.tip 60) (.tip 60)) (.pair 83 (.three 62 683302 573190 513226
  (.tip 63) (.tip 66) (.tip 62)) (.tip 62))))) (.pair 80 (.pair 91 (.pair 4 (.tip
  60) (.tip 60)) (.pair 83 (.pair 81 (.tip 62) (.three 62 683302 573190 513226 (.tip
  63) (.tip 66) (.tip 62))) (.three 66 694491 556879 498936 (.tip 62) (.tip 29) (.tip
  66)))) (.pair 34 (.pair 52 (.three 68 702639 543202 483469 (.tip 62) (.pair 50 (.tip
  29) (.tip 61)) (.tip 61)) (.three 61 798033 490699 434574 (.three 68 702639 543202 483469
  (.tip 62) (.tip 29) (.tip 68)) (.tip 61) (.tip 61))) (.pair 97 (.three 61 808921
  479811 434574 (.tip 29) (.pair 101 (.tip 29) (.tip 61)) (.tip 61)) (.pair 103 (.three
  61 817336 471396 434574 (.tip 61) (.tip 29) (.tip 61)) (.pair 30 (.three 61 817336
  471396 434574 (.tip 61) (.tip 24) (.tip 61)) (.three 61 817336 471396 434574 (.tip 61)
  (.pair 159 (.pair 158 (.tip 61) (.tip 47)) (.tip 47)) (.tip 61))))))))

private def upperTree : Branch :=
  (.pair 192 (.pair 40 (.pair 142 (.pair 94 (.pair 68 (.three 55 473350 729244 657972
  (.pair 119 (.three 53 374467 798300 716770 (.tip 52) (.three 54 443686 768636 698925 (.tip
  54) (.pair 160 (.tip 55) (.tip 55)) (.tip 54)) (.tip 54)) (.three 53 374467 798300
  716770 (.three 51 331766 843298 764555 (.tip 51) (.tip 53) (.tip 52)) (.pair 6 (.tip
  54) (.tip 54)) (.tip 54))) (.pair 119 (.pair 156 (.three 67 526966 695835 617452 (.three
  56 496295 700437 623855 (.pair 160 (.tip 56) (.tip 56)) (.pair 160 (.tip 67) (.tip
  67)) (.tip 56)) (.pair 160 (.three 67 542520 680281 617452 (.tip 67) (.tip 58) (.tip
  58)) (.tip 58)) (.tip 58)) (.three 58 563175 664723 608090 (.three 67 528366 694435 617452
  (.tip 49) (.tip 58) (.tip 58)) (.three 64 602048 636666 572928 (.three 59 577318 644506
  578835 (.tip 59) (.tip 64) (.tip 64)) (.three 65 614335 616715 546177 (.tip 64) (.tip
  65) (.tip 65)) (.tip 64)) (.tip 50))) (.pair 6 (.three 58 563175 664723 608090 (.three
  67 528366 694435 617452 (.tip 49) (.tip 58) (.tip 58)) (.three 64 602048 636666 572928
  (.pair 161 (.three 59 577318 644506 578835 (.tip 59) (.tip 64) (.tip 64)) (.three 59
  577318 644506 578835 (.tip 59) (.tip 64) (.tip 64))) (.pair 161 (.three 65 614335 616715
  546177 (.tip 64) (.tip 65) (.tip 65)) (.three 65 614335 616715 546177 (.tip 64) (.tip
  65) (.tip 65))) (.tip 64)) (.tip 50)) (.three 58 563175 664723 608090 (.three 67 528366
  694435 617452 (.three 56 496295 700437 623855 (.tip 56) (.tip 67) (.tip 56)) (.pair 162
  (.tip 58) (.tip 58)) (.tip 58)) (.pair 162 (.three 64 602048 636666 572928 (.three 59
  577318 644506 578835 (.tip 59) (.tip 64) (.tip 64)) (.three 65 614335 616715 546177 (.tip
  64) (.tip 65) (.tip 65)) (.tip 64)) (.tip 50)) (.tip 50)))) (.tip 50)) (.three 55
  473350 729244 657972 (.pair 37 (.pair 93 (.pair 92 (.three 54 431530 780792 698925 (.tip
  53) (.tip 54) (.tip 54)) (.tip 54)) (.tip 54)) (.three 53 374467 798300 716770 (.tip
  52) (.pair 92 (.tip 54) (.tip 54)) (.tip 54))) (.pair 95 (.three 58 563175 664723
  608090 (.three 67 528366 694435 617452 (.tip 49) (.tip 58) (.tip 58)) (.three 64 602048
  636666 572928 (.pair 162 (.tip 64) (.three 59 577318 644506 578835 (.tip 59) (.tip 64)
  (.tip 64))) (.pair 162 (.tip 64) (.pair 92 (.three 65 614335 616715 546177 (.tip 64)
  (.tip 65) (.tip 65)) (.tip 64))) (.tip 64)) (.tip 50)) (.pair 0 (.three 58 563175
  664723 608090 (.tip 49) (.pair 93 (.tip 50) (.tip 50)) (.tip 50)) (.three 58 563175
  664723 608090 (.tip 49) (.tip 50) (.tip 50)))) (.pair 37 (.tip 50) (.three 58 560748
  686625 588615 (.tip 49) (.tip 50) (.tip 50))))) (.three 56 496295 700437 623855 (.pair 37
  (.pair 0 (.three 54 443003 769320 698925 (.tip 54) (.tip 55) (.tip 54)) (.tip 54))
  (.three 53 374467 798300 716770 (.tip 52) (.tip 54) (.tip 54))) (.pair 0 (.three 65
  619099 611951 546177 (.pair 93 (.three 59 570243 651581 578835 (.tip 58) (.pair 95 (.tip
  64) (.tip 64)) (.tip 64)) (.three 59 570243 651581 578835 (.tip 58) (.tip 64) (.tip
  64))) (.pair 93 (.pair 95 (.three 63 672054 576420 522459 (.three 60 645366 595409 538150
  (.tip 60) (.tip 63) (.tip 63)) (.three 66 691267 560102 498936 (.pair 92 (.tip 62)
  (.tip 62)) (.pair 92 (.three 68 699931 545910 483469 (.tip 66) (.tip 68) (.tip 68))
  (.three 68 699931 545910 483469 (.tip 66) (.tip 68) (.tip 68))) (.tip 66)) (.tip 62))
  (.three 63 672054 576420 522459 (.three 60 645366 595409 538150 (.tip 60) (.tip 63) (.tip
  63)) (.three 66 691267 560102 498936 (.tip 62) (.pair 63 (.three 68 699931 545910 483469
  (.tip 66) (.tip 68) (.tip 68)) (.three 68 699931 545910 483469 (.tip 66) (.tip 68)
  (.tip 68))) (.tip 66)) (.tip 62))) (.three 63 672054 576420 522459 (.three 60 645366 595409
  538150 (.tip 60) (.tip 63) (.tip 63)) (.three 66 691267 560102 498936 (.tip 62) (.tip
  66) (.tip 66)) (.tip 62))) (.tip 62)) (.three 65 619099 611951 546177 (.tip 50) (.three
  63 672054 576420 522459 (.tip 63) (.tip 62) (.tip 62)) (.tip 62))) (.pair 99 (.pair
  37 (.tip 50) (.three 64 608487 646922 556232 (.tip 58) (.tip 64) (.tip 63))) (.tip
  50)))) (.pair 69 (.pair 36 (.three 56 492306 704426 623855 (.pair 93 (.three 53 374467
  798300 716770 (.tip 52) (.three 54 453164 759158 698925 (.tip 54) (.tip 55) (.tip 54))
  (.tip 54)) (.three 53 374467 798300 716770 (.tip 52) (.tip 54) (.tip 54))) (.pair 95
  (.three 59 577318 644506 578835 (.three 58 550395 677503 608090 (.tip 67) (.pair 162 (.tip
  58) (.tip 58)) (.tip 58)) (.pair 94 (.pair 92 (.pair 162 (.tip 64) (.three 64
  612156 626557 572928 (.tip 64) (.three 65 617299 613751 546177 (.tip 65) (.tip 65) (.tip
  65)) (.tip 64))) (.tip 64)) (.three 65 615828 615222 546177 (.tip 64) (.tip 60) (.tip
  60))) (.tip 50)) (.pair 0 (.three 59 577318 644506 578835 (.pair 93 (.tip 58) (.tip
  58)) (.pair 93 (.three 65 615828 615222 546177 (.tip 64) (.tip 60) (.tip 60)) (.three
  65 615828 615222 546177 (.tip 64) (.tip 60) (.tip 60))) (.tip 50)) (.three 59 577318
  644506 578835 (.tip 58) (.tip 64) (.tip 50)))) (.pair 37 (.tip 50) (.tip 50))) (.pair
  155 (.three 54 449659 762663 698925 (.three 51 331913 843150 764555 (.tip 51) (.tip 54)
  (.tip 57)) (.three 58 555174 672725 608090 (.three 56 494622 702111 623855 (.tip 55) (.tip
  67) (.tip 49)) (.pair 94 (.three 64 598047 640667 572928 (.three 59 573573 648251 578835
  (.tip 58) (.tip 64) (.tip 59)) (.pair 162 (.tip 64) (.tip 64)) (.tip 64)) (.three
  64 605550 633163 572928 (.tip 50) (.tip 60) (.tip 64))) (.tip 50)) (.three 67 542520
  697196 600537 (.three 55 476561 742950 641055 (.tip 54) (.tip 49) (.tip 49)) (.tip 50)
  (.pair 18 (.tip 50) (.tip 50)))) (.pair 108 (.three 67 530264 697196 612794 (.three 55
  460119 742950 657497 (.tip 54) (.tip 49) (.tip 49)) (.tip 50) (.pair 18 (.tip 50)
  (.three 64 598519 646922 566201 (.tip 58) (.tip 64) (.tip 64)))) (.three 67 530264 697196
  612794 (.tip 48) (.tip 50) (.pair 39 (.three 59 577318 653591 569750 (.tip 58) (.tip
  50) (.tip 64)) (.tip 50)))))) (.three 56 496295 700437 623855 (.pair 12 (.pair 93 (.three
  54 435269 777054 698925 (.three 53 374467 798300 716770 (.tip 53) (.tip 54) (.tip 54))
  (.pair 92 (.tip 54) (.tip 54)) (.tip 54)) (.three 54 435269 777054 698925 (.tip 54)
  (.tip 54) (.tip 54))) (.three 53 374467 798300 716770 (.tip 52) (.three 54 455159 757164
  698925 (.tip 54) (.tip 55) (.tip 54)) (.tip 54))) (.pair 93 (.pair 94 (.pair 92
  (.three 59 575746 646078 578835 (.three 58 551604 676295 608090 (.tip 67) (.tip 58) (.tip
  58)) (.pair 162 (.tip 64) (.three 64 611370 627343 572928 (.tip 64) (.three 65 616906
  614144 546177 (.tip 65) (.tip 65) (.tip 65)) (.tip 64))) (.tip 50)) (.three 59 575746
  646078 578835 (.tip 58) (.tip 64) (.tip 50))) (.three 65 619099 611951 546177 (.three 59
  570243 651581 578835 (.tip 58) (.pair 95 (.tip 64) (.tip 64)) (.tip 64)) (.pair 95
  (.three 63 672054 576420 522459 (.three 60 645366 595409 538150 (.tip 60) (.tip 63) (.tip
  63)) (.three 66 691267 560102 498936 (.pair 92 (.tip 62) (.tip 62)) (.pair 92 (.three
  68 699931 545910 483469 (.tip 66) (.tip 68) (.tip 68)) (.three 68 699931 545910 483469
  (.tip 66) (.tip 68) (.tip 68))) (.tip 66)) (.tip 62)) (.three 63 672054 576420 522459
  (.three 60 645366 595409 538150 (.tip 60) (.tip 63) (.tip 63)) (.three 66 691267 560102
  498936 (.tip 62) (.pair 63 (.three 68 699931 545910 483469 (.tip 66) (.tip 68) (.tip
  68)) (.three 68 699931 545910 483469 (.tip 66) (.tip 68) (.tip 68))) (.tip 66)) (.tip
  62))) (.tip 62))) (.three 65 619099 611951 546177 (.three 59 570243 651581 578835 (.tip 58)
  (.tip 64) (.tip 64)) (.pair 0 (.three 63 672054 576420 522459 (.three 60 645366 595409
  538150 (.tip 60) (.tip 63) (.tip 63)) (.three 66 691267 560102 498936 (.tip 62) (.tip
  66) (.tip 66)) (.tip 62)) (.three 63 672054 576420 522459 (.tip 63) (.tip 62) (.tip
  62))) (.tip 62))) (.pair 99 (.pair 37 (.tip 50) (.three 64 608487 646922 556232 (.tip
  58) (.tip 64) (.tip 63))) (.tip 50))))) (.pair 37 (.pair 79 (.pair 35 (.three 60
  633123 607652 538150 (.pair 46 (.tip 50) (.tip 50)) (.pair 46 (.three 63 672455 576019
  522459 (.tip 63) (.tip 62) (.tip 62)) (.three 63 672455 576019 522459 (.tip 63) (.tip
  62) (.tip 62))) (.tip 62)) (.pair 8 (.pair 91 (.pair 4 (.tip 60) (.tip 60))
  (.tip 62)) (.three 60 633123 607652 538150 (.tip 50) (.three 63 672455 576019 522459 (.tip
  63) (.tip 62) (.tip 62)) (.tip 62)))) (.three 58 557816 672843 605329 (.pair 60 (.tip
  49) (.three 55 468899 733695 657972 (.tip 54) (.tip 49) (.tip 49))) (.three 60 637759
  603017 538150 (.tip 50) (.pair 46 (.three 62 680530 575962 513226 (.tip 63) (.tip 62)
  (.tip 62)) (.tip 62)) (.tip 62)) (.pair 99 (.pair 60 (.tip 50) (.pair 43 (.tip
  50) (.tip 50))) (.tip 50)))) (.pair 39 (.pair 18 (.three 56 496295 704426 619866 (.tip
  48) (.tip 50) (.pair 67 (.tip 50) (.tip 50))) (.three 56 496295 704426 619866 (.three
  54 431627 789191 690430 (.tip 52) (.tip 54) (.tip 54)) (.tip 50) (.pair 129 (.three
  59 577318 653591 569750 (.tip 58) (.tip 50) (.tip 64)) (.tip 50)))) (.pair 99 (.three
  67 532035 697196 611023 (.tip 48) (.tip 50) (.pair 67 (.tip 50) (.three 65 614335
  616715 546177 (.tip 50) (.tip 63) (.tip 63)))) (.three 64 599489 639225 572928 (.tip 49)
  (.tip 62) (.tip 1)))))) (.pair 21 (.pair 40 (.pair 94 (.pair 68 (.pair 119 (.pair
  156 (.pair 160 (.three 67 536629 686172 617452 (.three 67 525605 697196 617452 (.tip 56)
  (.tip 67) (.tip 67)) (.tip 58) (.tip 58)) (.three 67 536629 686172 617452 (.tip 67)
  (.tip 58) (.tip 58))) (.three 59 571006 650819 578835 (.three 67 541945 680857 617452 (.tip
  67) (.tip 58) (.tip 58)) (.three 64 609000 629714 572928 (.tip 64) (.three 65 615721
  615330 546177 (.tip 64) (.tip 65) (.tip 65)) (.tip 64)) (.tip 50))) (.pair 6 (.three
  59 571006 650819 578835 (.three 67 541945 680857 617452 (.tip 67) (.tip 58) (.tip 58))
  (.pair 161 (.three 64 609000 629714 572928 (.tip 64) (.three 65 615721 615330 546177 (.tip
  64) (.tip 65) (.tip 65)) (.tip 64)) (.three 64 609000 629714 572928 (.tip 64) (.three
  65 615721 615330 546177 (.tip 64) (.tip 65) (.tip 65)) (.tip 64))) (.tip 50)) (.three
  59 571006 650819 578835 (.three 67 541945 680857 617452 (.tip 67) (.pair 162 (.tip 58)
  (.tip 58)) (.tip 58)) (.pair 162 (.three 64 609000 629714 572928 (.three 64 598447 640266
  572928 (.tip 64) (.tip 64) (.tip 64)) (.three 65 615721 615330 546177 (.three 64 612243
  626470 572928 (.tip 64) (.tip 65) (.tip 64)) (.tip 65) (.tip 65)) (.tip 64)) (.tip
  64)) (.tip 50)))) (.pair 95 (.three 59 571006 650819 578835 (.three 67 541945 680857 617452
  (.tip 67) (.tip 58) (.tip 58)) (.pair 162 (.tip 64) (.three 64 609000 629714 572928
  (.tip 64) (.pair 92 (.three 65 615721 615330 546177 (.tip 64) (.tip 65) (.tip 65))
  (.tip 65)) (.tip 64))) (.tip 50)) (.pair 0 (.three 59 571006 650819 578835 (.three 67
  541945 680857 617452 (.tip 67) (.tip 58) (.tip 58)) (.pair 93 (.tip 64) (.tip 64))
  (.tip 50)) (.three 59 571006 650819 578835 (.tip 58) (.tip 64) (.tip 50))))) (.pair 0
  (.three 65 622567 608483 546177 (.pair 93 (.three 59 568233 653591 578835 (.three 67 540558
  682243 617452 (.tip 67) (.tip 58) (.tip 58)) (.pair 95 (.tip 64) (.tip 64)) (.tip
  64)) (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64))) (.pair 93 (.pair
  157 (.pair 95 (.three 62 681067 575425 513226 (.three 63 660529 587945 522459 (.tip 60)
  (.three 63 670798 577676 522459 (.tip 63) (.pair 92 (.tip 62) (.tip 62)) (.tip 63))
  (.tip 63)) (.three 66 695035 556335 498936 (.pair 92 (.three 66 687995 563374 498936 (.tip
  62) (.tip 66) (.tip 66)) (.tip 62)) (.pair 92 (.three 68 701816 544026 483469 (.tip
  68) (.three 68 702639 543202 483469 (.tip 68) (.tip 19) (.tip 68)) (.tip 68)) (.three
  68 701816 544026 483469 (.tip 68) (.tip 19) (.tip 68))) (.tip 66)) (.tip 62)) (.three
  62 681067 575425 513226 (.three 63 660529 587945 522459 (.tip 60) (.tip 63) (.tip 63))
  (.three 66 695035 556335 498936 (.pair 63 (.tip 62) (.tip 62)) (.three 68 701816 544026
  483469 (.tip 68) (.pair 63 (.tip 19) (.tip 19)) (.tip 68)) (.tip 66)) (.tip 62)))
  (.three 66 688483 562886 498936 (.tip 63) (.tip 29) (.tip 66))) (.three 66 688483 562886
  498936 (.three 63 664237 584237 522459 (.tip 60) (.tip 62) (.tip 63)) (.pair 157 (.three
  68 699931 545910 483469 (.tip 66) (.tip 68) (.tip 68)) (.three 68 702639 543202 483469
  (.tip 66) (.tip 29) (.tip 68))) (.tip 66))) (.tip 62)) (.three 65 622567 608483 546177
  (.three 59 568233 653591 578835 (.tip 58) (.tip 64) (.tip 64)) (.three 66 688483 562886
  498936 (.tip 63) (.three 68 702639 543202 483469 (.tip 66) (.tip 29) (.tip 68)) (.tip
  66)) (.tip 62)))) (.pair 81 (.three 65 622567 608483 546177 (.three 59 568233 653591 578835
  (.tip 58) (.tip 64) (.tip 64)) (.pair 46 (.three 66 688483 562886 498936 (.tip 63)
  (.tip 29) (.tip 66)) (.three 66 688483 562886 498936 (.tip 63) (.pair 23 (.tip 29)
  (.tip 29)) (.tip 66))) (.tip 62)) (.pair 8 (.pair 91 (.pair 4 (.tip 60) (.tip
  60)) (.pair 26 (.tip 62) (.tip 62))) (.pair 82 (.three 63 661221 587253 522459 (.tip
  50) (.pair 26 (.tip 62) (.tip 62)) (.tip 62)) (.three 65 622567 608483 546177 (.tip
  50) (.tip 62) (.tip 62)))))) (.pair 185 (.pair 26 (.pair 8 (.pair 4 (.pair 91
  (.tip 60) (.pair 81 (.tip 62) (.tip 62))) (.tip 62)) (.pair 82 (.three 60 645366
  595409 538150 (.tip 50) (.pair 81 (.tip 62) (.tip 62)) (.tip 62)) (.three 65 615606
  615444 546177 (.tip 50) (.tip 62) (.tip 62)))) (.pair 80 (.three 60 639235 601541 538150
  (.tip 50) (.three 68 699931 545910 483469 (.tip 62) (.tip 29) (.tip 68)) (.tip 62))
  (.three 63 666196 582279 522459 (.tip 50) (.pair 180 (.tip 29) (.tip 62)) (.tip 62))))
  (.pair 33 (.three 68 702639 543202 483469 (.three 65 614335 616715 546177 (.tip 50) (.tip
  62) (.tip 62)) (.pair 180 (.tip 29) (.three 61 817336 471396 434574 (.tip 61) (.tip
  61) (.tip 61))) (.pair 191 (.tip 61) (.tip 61))) (.pair 97 (.pair 180 (.tip 29)
  (.three 61 805155 483578 434574 (.three 68 702639 543202 483469 (.tip 62) (.tip 61) (.tip
  61)) (.pair 34 (.tip 61) (.tip 61)) (.tip 61))) (.pair 174 (.pair 180 (.tip 29)
  (.three 61 808753 479979 434574 (.tip 61) (.tip 61) (.tip 61))) (.pair 34 (.three 61
  813127 475606 434574 (.tip 61) (.tip 61) (.tip 61)) (.pair 30 (.three 61 817336 471396
  434574 (.tip 61) (.tip 61) (.tip 61)) (.three 61 817336 471396 434574 (.tip 61) (.pair
  159 (.tip 47) (.tip 47)) (.tip 61))))))))))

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
    (v.map P35.m).sum ≤ 226 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : Valid rows (levels n).a (levels n).b (levels n).d) :
    (v.map P35.m).dot (levels n) ≤ 90999000 := by
  have finish : ∀ {A r}, (levels n).LE A →
      Cut.holds r (levels n).a (levels n).b (levels n).d → accept A r = true →
      (v.map P35.m).dot (levels n) ≤ 90999000 := by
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
  obtain ⟨F,hF,hb,hv⟩ := P35.witness hij hj
  have hl := numerical (M:=226) (E:=91) (C:=2352) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.Later
