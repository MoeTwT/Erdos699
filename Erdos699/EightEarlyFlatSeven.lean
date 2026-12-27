module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlyFlatSevenUpperPairs
public import Erdos699.EightEarlyFlatSevenRows
public import Erdos699.EightEarlyFlatSevenPairs
public import Erdos699.EightEarlyFlatSevenPoly96

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨4,1,0,2⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P96.m) U o r 234999000

private def base := Grid.edges ++ pairs

private theorem base_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (Grid.edges_hold hn hn14) (pairs_verified hn hn14)

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges ++ FlatSevenUpper.pairs

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (holds_append (base_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)) (FlatSevenUpper.pairs_verified hn hn14)

private def left : Branch :=
  (.pair 40 (.pair 67 (.pair 6 (.pair 119 (.tip 36) (.tip 36)) (.pair 95 (.pair
  68 (.three 49 890559 383562 247786 (.three 48 838744 449724 304567 (.tip 48) (.tip 43)
  (.tip 48)) (.tip 14) (.tip 49)) (.three 57 820079 458113 303686 (.three 69 775919 495945
  321099 (.three 58 754396 518582 337348 (.tip 59) (.tip 66) (.tip 58)) (.tip 57) (.tip
  57)) (.three 35 576964 829576 868750 (.tip 43) (.tip 46) (.tip 43)) (.tip 48))) (.pair
  37 (.pair 0 (.three 69 775602 496262 321099 (.three 67 728866 543344 351757 (.tip 64)
  (.tip 59) (.tip 59)) (.tip 48) (.tip 48)) (.three 67 732320 539889 351757 (.three 65
  688331 581123 377621 (.three 51 661160 597992 386383 (.tip 52) (.tip 62) (.tip 62)) (.tip
  55) (.tip 64)) (.three 69 774817 497047 321099 (.tip 59) (.tip 57) (.tip 57)) (.tip
  59))) (.three 60 786988 474900 306792 (.pair 12 (.three 58 750778 522199 337348 (.tip 59)
  (.tip 58) (.tip 58)) (.three 58 756827 516151 337348 (.pair 162 (.tip 59) (.tip 58))
  (.tip 69) (.tip 58))) (.three 48 838744 449724 304567 (.tip 48) (.tip 43) (.tip 48))
  (.tip 48))))) (.pair 155 (.pair 119 (.pair 143 (.tip 2) (.tip 40)) (.pair 142 (.pair
  6 (.three 49 896622 377499 247786 (.tip 11) (.tip 36) (.tip 49)) (.pair 68 (.three
  49 890559 383562 247786 (.three 48 838744 449724 304567 (.three 57 813412 464780 303686 (.three
  70 797128 473828 306468 (.tip 56) (.tip 70) (.tip 70)) (.tip 48) (.tip 48)) (.tip
  11) (.tip 48)) (.tip 14) (.tip 49)) (.three 48 837804 450665 304567 (.three 60 787452
  474436 306792 (.pair 191 (.three 66 767923 501355 324908 (.tip 58) (.tip 69) (.tip 69))
  (.three 69 775043 496822 321099 (.tip 66) (.tip 69) (.tip 69))) (.tip 48) (.tip 48))
  (.three 35 567090 843089 865113 (.three 49 890559 383562 247786 (.tip 41) (.tip 11) (.tip
  49)) (.tip 37) (.tip 11)) (.tip 48)))) (.pair 18 (.pair 192 (.three 48 836822 451646
  304567 (.three 60 787452 474436 306792 (.pair 164 (.pair 191 (.three 66 767923 501355 324908
  (.tip 58) (.tip 69) (.tip 69)) (.three 69 775043 496822 321099 (.tip 66) (.tip 69)
  (.tip 69))) (.tip 56)) (.three 57 820079 458113 303686 (.three 57 811918 466275 303686 (.tip
  70) (.tip 57) (.tip 57)) (.tip 48) (.tip 48)) (.tip 48)) (.three 35 567262 844706
  863322 (.three 30 540102 872641 849486 (.three 49 890559 383562 247786 (.tip 5) (.tip 49)
  (.tip 49)) (.tip 11) (.tip 5)) (.tip 37) (.three 25 543476 881275 844796 (.tip 5)
  (.tip 11) (.tip 3))) (.tip 48)) (.three 30 540343 872399 849486 (.pair 193 (.three 49
  890559 383562 247786 (.tip 41) (.tip 41) (.tip 49)) (.tip 27)) (.tip 11) (.three 39
  547443 895421 818827 (.tip 39) (.tip 3) (.tip 39)))) (.pair 193 (.three 34 545056 871285
  856895 (.pair 192 (.three 49 890559 383562 247786 (.tip 5) (.tip 5) (.tip 49)) (.three
  5 528284 891105 863168 (.three 49 890559 383562 247786 (.tip 41) (.tip 49) (.tip 49))
  (.tip 5) (.tip 39))) (.three 35 572649 833934 868709 (.tip 12) (.tip 46) (.tip 12))
  (.three 39 547443 894583 819664 (.tip 39) (.three 25 543476 881879 844191 (.tip 34) (.tip
  11) (.tip 3)) (.tip 39))) (.three 39 546955 895071 819664 (.pair 153 (.tip 6) (.tip
  45)) (.tip 11) (.tip 39)))))) (.pair 18 (.pair 192 (.tip 0) (.tip 0)) (.tip 18))))
  (.pair 61 (.pair 35 (.three 53 606387 646046 419998 (.three 61 529493 707185 456851 (.tip
  0) (.tip 61) (.tip 61)) (.tip 59) (.pair 23 (.three 64 702601 582561 367501 (.tip
  64) (.tip 59) (.tip 59)) (.pair 79 (.tip 64) (.tip 64)))) (.pair 8 (.pair 4
  (.three 61 529662 707185 456683 (.pair 180 (.pair 179 (.tip 61) (.tip 61)) (.tip 61))
  (.tip 61) (.pair 81 (.tip 61) (.three 50 629480 639900 405918 (.three 61 570020 707185
  416324 (.tip 61) (.tip 61) (.tip 50)) (.tip 50) (.pair 180 (.pair 123 (.tip 62)
  (.pair 179 (.tip 52) (.tip 52))) (.tip 62))))) (.pair 177 (.pair 166 (.three 61 529493
  707185 456851 (.pair 176 (.pair 175 (.tip 0) (.tip 0)) (.tip 0)) (.tip 61) (.pair
  176 (.tip 61) (.tip 61))) (.three 61 529493 707185 456851 (.tip 0) (.tip 61) (.tip
  61))) (.three 61 529493 707185 456851 (.pair 179 (.pair 178 (.tip 0) (.tip 0)) (.tip
  0)) (.tip 61) (.tip 61)))) (.pair 82 (.three 61 529662 707185 456683 (.pair 185 (.pair
  181 (.tip 61) (.tip 61)) (.tip 61)) (.tip 61) (.pair 185 (.three 50 629995 639900
  405402 (.tip 61) (.tip 62) (.pair 181 (.tip 62) (.tip 62))) (.three 50 629995 639900
  405402 (.tip 61) (.tip 62) (.tip 62)))) (.three 61 555024 681655 456851 (.pair 79 (.tip
  61) (.tip 61)) (.tip 61) (.pair 79 (.tip 61) (.tip 61)))))) (.pair 12 (.pair 43
  (.three 52 647526 617445 401187 (.pair 14 (.three 61 570020 666658 456851 (.tip 61) (.tip
  50) (.tip 61)) (.tip 50)) (.three 63 709398 556625 359588 (.tip 64) (.tip 59) (.tip
  59)) (.pair 112 (.three 63 711449 556625 357538 (.tip 64) (.tip 59) (.tip 59)) (.three
  63 711449 556625 357538 (.tip 64) (.tip 59) (.tip 59)))) (.pair 37 (.three 64 704353
  571967 376343 (.three 62 676903 593789 386028 (.tip 52) (.tip 64) (.tip 64)) (.tip 59)
  (.tip 59)) (.three 67 730891 541319 351757 (.tip 55) (.tip 59) (.tip 59)))) (.pair 18
  (.pair 36 (.pair 67 (.tip 59) (.tip 58)) (.pair 192 (.pair 164 (.tip 0) (.tip
  0)) (.tip 0))) (.pair 129 (.tip 18) (.tip 18))))))

private def right : Branch :=
  (.pair 40 (.pair 21 (.pair 92 (.three 49 890559 383562 247786 (.tip 48) (.tip 49)
  (.tip 49)) (.three 68 759528 506733 327356 (.tip 59) (.tip 48) (.tip 48))) (.pair 97
  (.tip 29) (.tip 29))) (.pair 80 (.pair 35 (.three 53 606387 646046 419998 (.tip 61)
  (.tip 29) (.tip 59)) (.pair 91 (.pair 4 (.three 61 529493 707185 456851 (.pair 180
  (.pair 168 (.pair 179 (.pair 178 (.tip 0) (.tip 0)) (.tip 0)) (.tip 0)) (.pair
  181 (.tip 0) (.tip 0))) (.tip 61) (.pair 180 (.three 50 629995 639900 405402 (.tip
  61) (.tip 62) (.pair 81 (.tip 62) (.pair 123 (.tip 62) (.pair 179 (.tip 52)
  (.tip 52))))) (.three 50 629995 639900 405402 (.tip 61) (.tip 62) (.tip 62)))) (.pair 177
  (.pair 166 (.three 61 529493 707185 456851 (.pair 176 (.pair 175 (.tip 0) (.tip 0))
  (.tip 0)) (.tip 61) (.pair 176 (.tip 61) (.tip 61))) (.three 61 529493 707185 456851
  (.pair 167 (.tip 0) (.tip 0)) (.tip 61) (.tip 61))) (.pair 180 (.three 61 529493
  707185 456851 (.pair 168 (.pair 178 (.pair 167 (.tip 0) (.tip 0)) (.pair 179 (.tip
  0) (.tip 0))) (.tip 0)) (.tip 61) (.tip 61)) (.three 61 529493 707185 456851 (.pair
  181 (.tip 0) (.tip 0)) (.tip 61) (.tip 61))))) (.three 61 529493 707185 456851 (.pair
  83 (.pair 114 (.pair 181 (.pair 170 (.pair 159 (.pair 169 (.pair 180 (.tip 0)
  (.tip 0)) (.tip 0)) (.tip 0)) (.pair 171 (.tip 0) (.tip 0))) (.pair 171 (.tip
  0) (.pair 172 (.tip 0) (.tip 0)))) (.pair 26 (.pair 158 (.pair 172 (.tip 0)
  (.tip 0)) (.tip 0)) (.tip 0))) (.tip 0)) (.tip 61) (.three 50 629995 639900 405402
  (.tip 61) (.tip 62) (.pair 81 (.tip 62) (.tip 62)))))) (.pair 34 (.pair 21 (.three
  50 629995 631918 413384 (.tip 61) (.tip 59) (.tip 59)) (.pair 52 (.three 53 602921
  649513 419998 (.tip 61) (.tip 29) (.tip 62)) (.three 50 629293 632620 413384 (.tip 61)
  (.tip 29) (.tip 62)))) (.pair 21 (.tip 59) (.pair 97 (.three 51 661049 598103 386383
  (.tip 50) (.tip 29) (.tip 62)) (.tip 29))))))

private def upperTree : Branch :=
  (.pair 40 (.pair 223 (.pair 67 (.pair 6 (.pair 94 (.pair 119 (.tip 2) (.three
  49 896622 377499 247786 (.tip 12) (.tip 36) (.tip 49))) (.three 44 630934 798207 818848
  (.tip 13) (.tip 13) (.tip 1))) (.pair 95 (.pair 99 (.pair 68 (.pair 94 (.three
  46 579666 812173 885629 (.three 49 890559 383562 247786 (.three 48 838744 449724 304567 (.tip
  48) (.tip 43) (.tip 48)) (.tip 14) (.tip 49)) (.three 49 890559 383562 247786 (.tip
  13) (.tip 13) (.tip 49)) (.three 48 838744 449724 304567 (.three 57 813412 464780 303686
  (.tip 70) (.tip 48) (.tip 48)) (.tip 13) (.tip 48))) (.three 26 623158 804372 827268
  (.three 48 838744 449724 304567 (.three 57 813412 464780 303686 (.tip 70) (.tip 48) (.tip
  48)) (.tip 43) (.tip 48)) (.three 48 838744 449724 304567 (.tip 48) (.tip 13) (.tip
  48)) (.pair 231 (.three 70 803010 467946 306468 (.three 60 787393 474495 306792 (.tip 9)
  (.tip 70) (.tip 70)) (.tip 0) (.tip 57)) (.three 70 803010 467946 306468 (.tip 8)
  (.tip 0) (.tip 57))))) (.three 57 820079 458113 303686 (.three 69 775919 495945 321099 (.pair
  162 (.three 58 754396 518582 337348 (.pair 231 (.pair 161 (.three 59 748365 534074 351463
  (.tip 59) (.tip 58) (.tip 59)) (.three 58 750778 522199 337348 (.three 59 749481 532958
  351463 (.three 59 748833 533607 351463 (.tip 59) (.tip 59) (.tip 59)) (.tip 59) (.tip
  59)) (.tip 58) (.tip 58))) (.pair 120 (.three 59 748365 534074 351463 (.pair 122 (.three
  59 745350 537090 351463 (.three 59 743842 538597 351463 (.tip 8) (.tip 8) (.tip 59))
  (.tip 8) (.tip 59)) (.three 59 745350 537090 351463 (.tip 8) (.tip 8) (.tip 59)))
  (.three 58 750778 522199 337348 (.tip 8) (.tip 8) (.tip 58)) (.tip 59)) (.three 59
  748365 534074 351463 (.tip 59) (.tip 1) (.tip 59)))) (.three 68 761463 504798 327356 (.tip
  16) (.tip 16) (.tip 66)) (.tip 58)) (.pair 231 (.three 68 759528 506733 327356 (.pair
  190 (.three 58 752092 520886 337348 (.pair 163 (.tip 58) (.pair 229 (.three 58 750778
  522199 337348 (.tip 0) (.tip 58) (.tip 58)) (.three 58 750778 522199 337348 (.pair 230
  (.tip 0) (.tip 0)) (.tip 58) (.tip 58)))) (.tip 58) (.tip 58)) (.tip 9)) (.three
  66 769232 500046 324908 (.tip 9) (.tip 9) (.tip 66)) (.tip 66)) (.three 68 759528
  506733 327356 (.tip 8) (.tip 8) (.tip 66)))) (.pair 231 (.three 70 797545 473411 306468
  (.three 56 784035 483868 315314 (.tip 69) (.tip 9) (.tip 56)) (.tip 57) (.tip 57))
  (.three 70 797545 473411 306468 (.tip 8) (.tip 57) (.tip 57))) (.tip 57)) (.three 28
  613535 782363 845448 (.three 35 578732 827809 868750 (.tip 43) (.tip 46) (.tip 43)) (.tip
  38) (.tip 0)) (.tip 48))) (.pair 94 (.three 48 838744 449724 304567 (.tip 48) (.tip
  49) (.tip 49)) (.three 57 810670 467522 303686 (.tip 1) (.tip 1) (.tip 48)))) (.pair
  37 (.pair 0 (.pair 99 (.three 69 775602 496262 321099 (.three 67 728866 543344 351757
  (.three 63 709398 556625 359588 (.three 65 691040 578414 377621 (.three 65 685207 584247 377621
  (.tip 1) (.tip 1) (.tip 65)) (.three 64 703652 572668 376343 (.tip 1) (.tip 1)
  (.tip 64)) (.tip 64)) (.tip 55) (.tip 55)) (.three 58 752618 520360 337348 (.tip 59)
  (.tip 1) (.tip 58)) (.tip 59)) (.three 48 830813 457655 304567 (.tip 0) (.tip 0)
  (.tip 48)) (.tip 48)) (.three 69 775602 496262 321099 (.three 67 728866 543344 351757 (.tip
  1) (.tip 1) (.tip 59)) (.tip 1) (.tip 48))) (.pair 99 (.three 67 732320 539889
  351757 (.three 65 688331 581123 377621 (.pair 74 (.three 51 661160 597992 386383 (.pair 43
  (.tip 52) (.tip 52)) (.tip 62) (.tip 62)) (.three 51 661160 597992 386383 (.pair 72
  (.three 54 651788 608304 393012 (.tip 1) (.tip 1) (.tip 54)) (.pair 84 (.three 54
  653570 606523 393012 (.tip 1) (.tip 1) (.tip 54)) (.three 54 653822 606270 393012 (.tip
  1) (.tip 1) (.tip 54)))) (.three 62 680516 590177 386028 (.three 62 676608 594084 386028
  (.three 62 674654 596038 386028 (.tip 1) (.tip 1) (.tip 62)) (.tip 1) (.tip 62))
  (.three 65 684914 584540 377621 (.tip 1) (.tip 1) (.tip 65)) (.tip 62)) (.tip 62)))
  (.three 63 709398 556625 359588 (.three 64 702298 574023 376343 (.three 64 698748 577573 376343
  (.tip 1) (.tip 1) (.tip 64)) (.tip 1) (.tip 64)) (.tip 55) (.tip 55)) (.tip
  64)) (.three 69 774817 497047 321099 (.three 58 753953 519025 337348 (.tip 59) (.tip 1)
  (.tip 58)) (.tip 57) (.tip 57)) (.tip 59)) (.three 67 732320 539889 351757 (.three 65
  688331 581123 377621 (.tip 1) (.tip 1) (.tip 64)) (.tip 1) (.tip 59)))) (.pair 99
  (.three 60 786988 474900 306792 (.pair 12 (.three 58 750778 522199 337348 (.three 67 728731
  543479 351757 (.pair 160 (.three 63 711451 554572 359588 (.pair 120 (.three 63 709398 556625
  359588 (.tip 8) (.tip 8) (.tip 63)) (.tip 1)) (.pair 120 (.three 55 725719 551560
  359588 (.tip 8) (.tip 8) (.tip 55)) (.three 55 725719 551560 359588 (.tip 1) (.tip
  1) (.tip 55))) (.tip 55)) (.tip 8)) (.pair 120 (.three 59 744869 537570 351463 (.three
  67 733579 538630 351757 (.tip 8) (.tip 8) (.tip 59)) (.three 59 747824 534616 351463
  (.tip 8) (.tip 8) (.tip 59)) (.tip 59)) (.three 59 744869 537570 351463 (.three 67
  733579 538630 351757 (.tip 1) (.tip 1) (.tip 59)) (.tip 1) (.tip 59))) (.tip 59))
  (.three 66 767033 502244 324908 (.tip 8) (.tip 8) (.tip 69)) (.tip 58)) (.pair 162
  (.three 58 756827 516151 337348 (.pair 161 (.pair 120 (.three 59 746477 535962 351463 (.pair
  231 (.three 67 733579 538630 351757 (.tip 67) (.tip 59) (.tip 59)) (.three 67 733579
  538630 351757 (.tip 8) (.tip 8) (.tip 59))) (.pair 231 (.three 58 750778 522199 337348
  (.tip 59) (.tip 58) (.tip 58)) (.three 58 750778 522199 337348 (.pair 122 (.three 59
  748628 533812 351463 (.tip 8) (.tip 8) (.tip 59)) (.tip 8)) (.tip 8) (.tip 58)))
  (.tip 59)) (.three 59 746477 535962 351463 (.three 67 733579 538630 351757 (.tip 1) (.tip
  1) (.tip 59)) (.three 58 750778 522199 337348 (.tip 1) (.tip 58) (.tip 58)) (.tip
  59))) (.pair 231 (.three 58 750778 522199 337348 (.three 59 749481 532958 351463 (.three 59
  748833 533607 351463 (.tip 59) (.tip 59) (.tip 59)) (.tip 59) (.tip 59)) (.tip 58)
  (.tip 58)) (.three 58 750778 522199 337348 (.tip 8) (.tip 8) (.tip 58)))) (.three 66
  770057 499220 324908 (.tip 16) (.tip 16) (.tip 69)) (.tip 58)) (.pair 231 (.three 68
  761463 504798 327356 (.pair 190 (.three 58 753059 519918 337348 (.pair 163 (.tip 58) (.pair
  229 (.three 58 750778 522199 337348 (.tip 0) (.tip 58) (.tip 58)) (.three 58 750778
  522199 337348 (.pair 230 (.tip 0) (.tip 0)) (.tip 58) (.tip 58)))) (.three 58 757261
  515716 337348 (.tip 58) (.tip 68) (.tip 58)) (.tip 58)) (.tip 9)) (.three 69 777027
  494837 321099 (.tip 9) (.tip 9) (.tip 69)) (.tip 69)) (.three 68 761463 504798 327356
  (.tip 8) (.tip 8) (.tip 69))))) (.three 44 627336 800007 820646 (.three 48 838744 449724
  304567 (.tip 48) (.tip 13) (.tip 48)) (.tip 13) (.pair 231 (.tip 57) (.tip 57)))
  (.tip 48)) (.three 60 786988 474900 306792 (.tip 1) (.tip 1) (.tip 48)))))) (.pair 155
  (.pair 119 (.pair 143 (.pair 94 (.tip 2) (.tip 38)) (.pair 99 (.three 3 606872
  843064 837481 (.tip 40) (.tip 38) (.tip 45)) (.tip 1))) (.pair 99 (.pair 142 (.pair
  6 (.pair 94 (.three 46 566894 816580 893992 (.three 49 896622 377499 247786 (.tip 41)
  (.tip 36) (.tip 49)) (.tip 36) (.tip 11)) (.three 26 623158 804372 827268 (.tip 11)
  (.tip 13) (.tip 0))) (.pair 94 (.pair 68 (.three 35 575323 831217 868750 (.three 49
  890559 383562 247786 (.three 48 838744 449724 304567 (.tip 48) (.tip 43) (.tip 48)) (.tip
  14) (.tip 49)) (.three 49 890559 383562 247786 (.three 48 838744 449724 304567 (.tip 48)
  (.tip 13) (.tip 48)) (.tip 38) (.tip 49)) (.three 48 833553 454915 304567 (.three 57
  810817 467376 303686 (.three 60 787452 474436 306792 (.tip 56) (.tip 70) (.tip 70)) (.three
  3 620453 843064 823901 (.tip 48) (.tip 48) (.tip 57)) (.tip 48)) (.three 3 602854
  843064 841499 (.tip 11) (.tip 13) (.tip 3)) (.tip 48))) (.three 48 837804 450665 304567
  (.three 60 787452 474436 306792 (.pair 191 (.three 66 767923 501355 324908 (.tip 58) (.tip
  69) (.tip 69)) (.three 69 775043 496822 321099 (.three 66 767545 501733 324908 (.pair 164
  (.three 68 761463 504798 327356 (.tip 68) (.tip 66) (.tip 68)) (.tip 0)) (.three 66
  770248 499029 324908 (.tip 66) (.tip 69) (.tip 66)) (.tip 66)) (.three 56 779812 488091
  315314 (.tip 69) (.tip 56) (.tip 56)) (.tip 69))) (.three 57 820079 458113 303686 (.tip
  57) (.tip 3) (.tip 48)) (.tip 48)) (.three 35 580227 836520 858544 (.three 43 557853
  863625 885649 (.three 49 890559 383562 247786 (.tip 5) (.tip 49) (.tip 49)) (.tip 43)
  (.tip 43)) (.tip 38) (.tip 3)) (.tip 48))) (.three 57 820079 458113 303686 (.pair 109
  (.three 56 783549 484354 315314 (.pair 231 (.pair 191 (.three 66 766334 502943 324908 (.pair
  190 (.three 68 759528 506733 327356 (.tip 58) (.tip 68) (.tip 68)) (.pair 229 (.three
  68 759528 506733 327356 (.tip 17) (.tip 17) (.tip 68)) (.tip 68))) (.three 69 776235
  495629 321099 (.tip 9) (.tip 9) (.tip 69)) (.tip 69)) (.pair 157 (.three 66 770248
  499029 324908 (.pair 164 (.three 68 761463 504798 327356 (.three 68 759528 506733 327356 (.tip
  31) (.tip 68) (.tip 68)) (.three 66 767364 501914 324908 (.three 66 766334 502943 324908
  (.tip 31) (.tip 66) (.tip 66)) (.tip 66) (.tip 66)) (.tip 66)) (.tip 31)) (.three
  69 778192 493672 321099 (.three 69 775514 496351 321099 (.pair 164 (.three 69 774817 497047
  321099 (.tip 31) (.tip 69) (.tip 69)) (.tip 31)) (.tip 69) (.tip 69)) (.tip 56)
  (.tip 69)) (.tip 69)) (.pair 229 (.three 66 770248 499029 324908 (.three 68 761463 504798
  327356 (.tip 17) (.tip 17) (.tip 66)) (.three 69 778192 493672 321099 (.tip 17) (.tip
  17) (.tip 69)) (.tip 69)) (.three 66 770248 499029 324908 (.tip 66) (.tip 69) (.tip
  69))))) (.three 66 766334 502943 324908 (.tip 58) (.tip 69) (.tip 69))) (.pair 231 (.pair
  157 (.three 70 803010 467946 306468 (.three 60 787452 474436 306792 (.tip 31) (.tip 70)
  (.tip 70)) (.tip 57) (.tip 57)) (.three 70 803010 467946 306468 (.three 60 787452 474436
  306792 (.tip 17) (.tip 17) (.tip 70)) (.tip 17) (.tip 57))) (.tip 57)) (.tip 57))
  (.three 56 783549 484354 315314 (.three 66 766334 502943 324908 (.tip 16) (.tip 16) (.tip
  69)) (.tip 16) (.tip 57))) (.three 26 623158 804372 827268 (.three 35 580227 844706 850357
  (.tip 43) (.tip 13) (.tip 3)) (.tip 13) (.pair 231 (.three 0 645652 820035 813545
  (.tip 0) (.tip 0) (.tip 17)) (.tip 0))) (.tip 48)))) (.pair 18 (.pair 192 (.three
  48 836822 451646 304567 (.pair 109 (.three 60 787452 474436 306792 (.pair 164 (.pair 231
  (.pair 191 (.three 66 767923 501355 324908 (.pair 190 (.three 68 759528 506733 327356 (.tip
  58) (.tip 68) (.tip 68)) (.three 68 759739 506523 327356 (.pair 229 (.tip 17) (.tip
  68)) (.tip 9) (.tip 68))) (.three 69 778981 492884 321099 (.pair 229 (.tip 69) (.tip
  69)) (.tip 9) (.tip 69)) (.tip 69)) (.pair 157 (.three 69 775043 496822 321099 (.three
  66 767545 501733 324908 (.three 68 761463 504798 327356 (.three 68 759528 506733 327356 (.tip
  31) (.tip 68) (.tip 68)) (.three 66 766334 502943 324908 (.tip 31) (.tip 66) (.tip
  66)) (.tip 68)) (.three 66 770248 499029 324908 (.tip 66) (.tip 31) (.tip 66)) (.tip
  66)) (.three 56 779812 488091 315314 (.tip 69) (.tip 56) (.tip 56)) (.tip 69)) (.three
  69 775043 496822 321099 (.pair 229 (.three 66 767545 501733 324908 (.three 68 761463 504798
  327356 (.tip 17) (.tip 17) (.tip 68)) (.tip 17) (.tip 66)) (.tip 66)) (.pair 229
  (.three 56 779812 488091 315314 (.tip 17) (.tip 17) (.tip 56)) (.tip 69)) (.tip 69))))
  (.three 66 767923 501355 324908 (.tip 58) (.tip 69) (.tip 69))) (.pair 157 (.pair 165
  (.pair 156 (.three 56 783922 483982 315314 (.tip 56) (.three 60 786988 474900 306792 (.tip
  10) (.tip 60) (.tip 60)) (.tip 56)) (.tip 56)) (.pair 156 (.three 60 786988 474900
  306792 (.tip 10) (.tip 60) (.tip 60)) (.tip 10))) (.tip 17))) (.pair 157 (.three 57
  820079 458113 303686 (.pair 156 (.three 57 811918 466275 303686 (.three 70 803010 467946 306468
  (.three 70 799765 471191 306468 (.three 70 798143 472814 306468 (.tip 70) (.tip 70) (.tip
  70)) (.tip 70) (.tip 70)) (.three 4 538597 896287 806420 (.tip 4) (.three 57 811082
  467110 303686 (.tip 57) (.tip 57) (.tip 57)) (.tip 4)) (.tip 70)) (.three 57 815998
  462194 303686 (.three 4 538597 896287 806420 (.tip 57) (.three 57 813958 464235 303686 (.tip
  57) (.tip 57) (.tip 57)) (.tip 4)) (.three 4 538597 896287 806420 (.tip 57) (.tip
  57) (.tip 4)) (.tip 57)) (.tip 57)) (.three 57 811918 466275 303686 (.tip 70) (.tip
  57) (.tip 57))) (.three 3 619953 843064 824400 (.three 3 613742 843064 830611 (.three 39
  547443 894583 819664 (.tip 48) (.tip 48) (.tip 39)) (.tip 3) (.tip 3)) (.tip 3)
  (.three 39 547443 894824 819423 (.tip 39) (.tip 26) (.tip 39))) (.tip 48)) (.three 0
  645742 820035 813454 (.three 44 628451 800007 819531 (.tip 48) (.tip 48) (.tip 57)) (.tip
  0) (.pair 231 (.tip 17) (.tip 70)))) (.tip 48)) (.three 60 787452 474436 306792 (.three
  66 767923 501355 324908 (.three 68 759528 506733 327356 (.tip 16) (.tip 16) (.tip 68))
  (.tip 16) (.tip 69)) (.tip 0) (.tip 48))) (.three 3 611259 834950 841209 (.three 35
  567892 844706 862693 (.three 30 540343 872399 849486 (.three 49 890559 383562 247786 (.tip 5)
  (.tip 49) (.tip 49)) (.tip 11) (.tip 5)) (.tip 37) (.three 25 543476 881589 844481
  (.tip 5) (.tip 11) (.tip 3))) (.tip 38) (.pair 69 (.three 44 625942 800007 822039
  (.tip 3) (.tip 7) (.tip 0)) (.three 0 646729 820035 812467 (.tip 0) (.tip 0)
  (.tip 16)))) (.tip 48)) (.three 3 607202 843064 837152 (.three 30 540343 872399 849486 (.pair
  193 (.three 49 890559 383562 247786 (.tip 41) (.tip 41) (.tip 49)) (.tip 27)) (.tip
  11) (.three 39 547443 895421 818827 (.tip 39) (.tip 3) (.tip 39))) (.tip 38) (.pair
  69 (.three 4 538597 896287 806420 (.tip 39) (.tip 0) (.tip 39)) (.three 0 646729
  820035 812467 (.tip 0) (.tip 0) (.tip 16))))) (.pair 69 (.pair 193 (.three 35 580227
  844706 850357 (.three 42 537932 873624 847045 (.pair 192 (.three 49 890559 383562 247786 (.tip
  5) (.tip 49) (.tip 49)) (.three 49 890559 383562 247786 (.tip 41) (.tip 41) (.tip
  49))) (.tip 11) (.tip 39)) (.tip 38) (.pair 157 (.three 39 547443 894583 819664 (.tip
  39) (.three 3 613186 843064 831168 (.tip 3) (.tip 3) (.tip 26)) (.tip 39)) (.tip
  0))) (.three 5 549046 891105 842406 (.pair 153 (.tip 6) (.tip 45)) (.tip 38) (.three
  4 538597 909209 793499 (.tip 39) (.tip 0) (.tip 18)))) (.three 28 614517 782363 844467
  (.three 35 570744 842261 862287 (.three 43 553008 865793 888324 (.three 49 890559 383562 247786
  (.tip 5) (.tip 5) (.tip 49)) (.tip 43) (.tip 43)) (.tip 37) (.tip 11)) (.tip
  38) (.three 0 645420 820035 813777 (.tip 0) (.tip 0) (.tip 16)))))) (.pair 94 (.pair
  68 (.tip 49) (.tip 48)) (.three 57 820079 458113 303686 (.tip 1) (.tip 1) (.tip
  48))))) (.pair 18 (.pair 99 (.pair 192 (.pair 69 (.pair 164 (.tip 31) (.tip 31))
  (.pair 231 (.tip 17) (.tip 8))) (.tip 16)) (.tip 1)) (.pair 99 (.pair 129 (.pair
  69 (.tip 18) (.tip 16)) (.tip 16)) (.tip 1))))) (.pair 211 (.pair 6 (.tip 29)
  (.pair 95 (.pair 94 (.three 48 838744 449724 304567 (.tip 48) (.tip 49) (.tip 49))
  (.three 57 810670 467522 303686 (.tip 29) (.tip 29) (.tip 48))) (.three 68 759528 506733
  327356 (.three 64 704353 571967 376343 (.tip 29) (.tip 29) (.tip 59)) (.tip 29) (.tip
  48)))) (.pair 33 (.pair 222 (.pair 196 (.tip 52) (.three 54 653822 606270 393012 (.tip
  52) (.tip 62) (.tip 62))) (.pair 205 (.three 54 653822 606270 393012 (.tip 52) (.tip
  62) (.tip 62)) (.pair 206 (.tip 52) (.tip 52)))) (.pair 97 (.tip 52) (.tip 52)))))
  (.pair 37 (.pair 80 (.pair 41 (.pair 35 (.three 53 606387 646046 419998 (.three 61
  529493 707185 456851 (.pair 79 (.pair 173 (.pair 188 (.tip 0) (.pair 189 (.tip 0)
  (.tip 0))) (.tip 0)) (.pair 189 (.tip 0) (.tip 0))) (.tip 61) (.tip 61)) (.three
  65 689253 580201 377621 (.tip 29) (.tip 29) (.tip 59)) (.pair 23 (.three 64 702601
  582561 367501 (.tip 64) (.tip 59) (.tip 59)) (.three 62 673295 597554 385872 (.tip 50)
  (.tip 64) (.tip 64)))) (.pair 8 (.pair 91 (.pair 4 (.three 61 529493 707185 456851
  (.pair 180 (.pair 168 (.pair 179 (.pair 178 (.tip 0) (.tip 0)) (.tip 0)) (.tip
  0)) (.tip 0)) (.tip 61) (.pair 81 (.tip 61) (.three 50 629396 639900 406002 (.three
  61 570020 707185 416324 (.tip 61) (.tip 61) (.tip 50)) (.tip 50) (.pair 180 (.pair
  123 (.tip 62) (.pair 179 (.tip 52) (.tip 52))) (.tip 62))))) (.pair 177 (.pair 166
  (.three 61 529493 707185 456851 (.pair 176 (.pair 175 (.tip 0) (.tip 0)) (.tip 0))
  (.tip 61) (.pair 176 (.tip 61) (.tip 61))) (.three 61 529493 707185 456851 (.pair 167
  (.tip 0) (.tip 0)) (.tip 61) (.tip 61))) (.three 61 529493 707185 456851 (.pair 180
  (.pair 168 (.pair 178 (.pair 167 (.tip 0) (.tip 0)) (.pair 179 (.tip 0) (.tip
  0))) (.tip 0)) (.tip 0)) (.tip 61) (.tip 61)))) (.three 61 529493 707185 456851 (.pair
  83 (.pair 114 (.pair 170 (.pair 169 (.pair 159 (.pair 180 (.tip 0) (.tip 0))
  (.tip 0)) (.pair 159 (.tip 0) (.tip 0))) (.pair 234 (.tip 0) (.tip 0))) (.pair
  236 (.tip 0) (.tip 0))) (.tip 0)) (.tip 61) (.three 50 629995 639900 405402 (.tip
  61) (.tip 62) (.tip 62)))) (.pair 82 (.three 61 529493 707185 456851 (.pair 83 (.pair
  185 (.pair 114 (.pair 181 (.pair 170 (.pair 91 (.pair 159 (.tip 0) (.tip 0))
  (.pair 159 (.pair 169 (.pair 180 (.tip 0) (.tip 0)) (.tip 0)) (.tip 0))) (.pair
  234 (.tip 0) (.tip 0))) (.pair 234 (.pair 183 (.pair 233 (.pair 232 (.pair 182
  (.tip 0) (.tip 0)) (.pair 182 (.tip 0) (.tip 0))) (.tip 0)) (.pair 233 (.pair
  184 (.tip 0) (.tip 0)) (.tip 0))) (.tip 0))) (.pair 235 (.pair 234 (.pair 233
  (.pair 183 (.tip 0) (.pair 184 (.tip 0) (.tip 0))) (.tip 0)) (.tip 0)) (.tip
  0))) (.pair 188 (.pair 237 (.pair 187 (.pair 235 (.pair 186 (.tip 0) (.tip 0))
  (.pair 236 (.tip 0) (.tip 0))) (.pair 236 (.tip 0) (.tip 0))) (.tip 0)) (.tip
  0))) (.pair 173 (.tip 0) (.tip 0))) (.three 53 606387 646046 419998 (.tip 61) (.tip
  62) (.tip 62)) (.pair 185 (.three 50 629995 639900 405402 (.tip 61) (.tip 62) (.pair
  181 (.tip 62) (.tip 62))) (.three 50 629995 639900 405402 (.tip 61) (.tip 62) (.tip
  62)))) (.three 61 555024 681655 456851 (.pair 79 (.pair 188 (.pair 83 (.three 61 529493
  707185 456851 (.tip 0) (.tip 61) (.tip 61)) (.three 61 529493 707185 456851 (.tip 0)
  (.tip 61) (.tip 61))) (.three 61 529493 707185 456851 (.pair 173 (.pair 189 (.tip 0)
  (.tip 0)) (.tip 0)) (.tip 61) (.tip 61))) (.three 61 529493 707185 456851 (.pair 189
  (.tip 0) (.tip 0)) (.tip 61) (.tip 61))) (.three 50 629995 631918 413384 (.tip 61)
  (.tip 62) (.tip 62)) (.three 50 629995 639900 405402 (.tip 61) (.tip 62) (.pair 79
  (.tip 62) (.tip 62))))))) (.pair 43 (.pair 223 (.three 52 645525 619446 401187 (.pair 14
  (.pair 111 (.three 61 570020 666658 456851 (.three 61 538840 697839 456851 (.tip 1) (.tip
  1) (.tip 61)) (.tip 1) (.tip 61)) (.pair 99 (.three 53 602295 650138 419998 (.three
  61 567169 669509 456851 (.tip 61) (.tip 1) (.tip 61)) (.tip 50) (.tip 50)) (.three
  53 602295 650138 419998 (.tip 61) (.tip 1) (.tip 50)))) (.pair 99 (.three 50 622013
  639900 413384 (.three 53 605059 647374 419998 (.tip 1) (.tip 1) (.tip 53)) (.three 50
  629995 631918 413384 (.tip 50) (.tip 1) (.tip 50)) (.tip 50)) (.tip 1))) (.pair 99
  (.three 64 704353 571967 376343 (.three 62 677800 592893 386028 (.three 51 661049 598103 386383
  (.tip 1) (.tip 1) (.tip 62)) (.tip 64) (.tip 64)) (.three 67 727705 544504 351757
  (.tip 55) (.tip 59) (.tip 59)) (.tip 59)) (.three 64 704353 571967 376343 (.tip 1)
  (.tip 1) (.tip 59))) (.pair 111 (.three 63 711449 556625 357538 (.tip 64) (.tip 59)
  (.tip 59)) (.pair 14 (.three 63 711449 556625 357538 (.tip 64) (.tip 59) (.tip 59))
  (.tip 59)))) (.three 52 645525 619446 401187 (.three 61 570020 666658 456851 (.tip 61) (.tip
  50) (.tip 61)) (.three 64 704353 571967 376343 (.tip 29) (.tip 29) (.tip 59)) (.tip
  59))) (.pair 99 (.three 64 704353 571967 376343 (.three 62 676903 593789 386028 (.pair 48
  (.three 51 661049 598103 386383 (.pair 74 (.tip 52) (.three 54 651733 608360 393012 (.tip
  1) (.tip 1) (.tip 54))) (.tip 1) (.tip 62)) (.three 51 661049 598103 386383 (.pair
  47 (.three 54 652920 607172 393012 (.tip 1) (.tip 1) (.tip 54)) (.three 54 653822
  606270 393012 (.pair 84 (.tip 1) (.tip 1)) (.tip 1) (.tip 54))) (.three 62 674746
  595946 386028 (.tip 1) (.tip 1) (.tip 62)) (.tip 62))) (.three 65 690009 579445 377621
  (.three 65 684914 584540 377621 (.three 62 680909 589784 386028 (.tip 1) (.tip 1) (.tip
  62)) (.tip 1) (.tip 65)) (.three 64 700614 575706 376343 (.tip 1) (.tip 1) (.tip
  64)) (.tip 64)) (.tip 64)) (.three 67 727705 544504 351757 (.three 63 710881 555143 359588
  (.tip 1) (.tip 1) (.tip 55)) (.tip 59) (.tip 59)) (.tip 59)) (.pair 223 (.three
  64 704353 571967 376343 (.tip 1) (.tip 1) (.tip 59)) (.three 64 704353 571967 376343
  (.tip 29) (.tip 29) (.tip 59)))))) (.pair 223 (.pair 43 (.pair 60 (.three 50 629995
  631918 413384 (.three 61 561726 674952 456851 (.tip 61) (.tip 61) (.tip 61)) (.three 64
  699750 576570 376343 (.tip 62) (.tip 59) (.tip 59)) (.tip 59)) (.three 52 648473 616498
  401187 (.pair 14 (.pair 99 (.pair 111 (.three 61 570020 666658 456851 (.tip 61) (.tip
  50) (.tip 61)) (.three 53 602295 650138 419998 (.three 61 567169 669509 456851 (.tip 61)
  (.tip 1) (.tip 61)) (.three 50 629995 631918 413384 (.tip 50) (.tip 1) (.tip 50))
  (.tip 50))) (.three 61 570020 666658 456851 (.tip 61) (.tip 1) (.tip 61))) (.pair 99
  (.three 50 623029 638884 413384 (.three 53 605567 646866 419998 (.tip 1) (.tip 1) (.tip
  53)) (.three 50 629995 631918 413384 (.tip 50) (.tip 1) (.tip 50)) (.tip 50)) (.tip
  1))) (.pair 99 (.three 63 709398 556625 359588 (.three 62 681195 589497 386028 (.three 51
  661160 597992 386383 (.tip 1) (.tip 62) (.tip 62)) (.tip 64) (.tip 64)) (.tip 59)
  (.tip 59)) (.three 63 709398 556625 359588 (.tip 1) (.tip 1) (.tip 59))) (.pair 112
  (.three 63 711449 556625 357538 (.tip 64) (.tip 59) (.tip 59)) (.three 63 711449 556625
  357538 (.tip 64) (.tip 59) (.tip 59))))) (.pair 99 (.three 64 704353 571967 376343 (.three
  62 676903 593789 386028 (.pair 48 (.three 51 661049 598103 386383 (.pair 74 (.tip 52)
  (.three 54 651733 608360 393012 (.tip 1) (.tip 1) (.tip 54))) (.tip 1) (.tip 62))
  (.three 51 661049 598103 386383 (.pair 47 (.three 54 652920 607172 393012 (.tip 1) (.tip
  1) (.tip 54)) (.three 54 653822 606270 393012 (.pair 84 (.tip 1) (.tip 1)) (.tip
  1) (.tip 54))) (.three 62 674746 595946 386028 (.tip 1) (.tip 1) (.tip 62)) (.tip
  62))) (.three 65 690009 579445 377621 (.three 65 684914 584540 377621 (.three 62 680909 589784
  386028 (.tip 1) (.tip 1) (.tip 62)) (.tip 1) (.tip 65)) (.three 64 700614 575706
  376343 (.tip 1) (.tip 1) (.tip 64)) (.tip 64)) (.tip 64)) (.three 67 727705 544504
  351757 (.three 63 710881 555143 359588 (.tip 1) (.tip 1) (.tip 55)) (.tip 59) (.tip
  59)) (.tip 59)) (.three 64 704353 571967 376343 (.tip 1) (.tip 1) (.tip 59)))) (.pair
  211 (.three 50 629995 631918 413384 (.three 61 561726 674952 456851 (.three 61 529493 707185
  456851 (.tip 0) (.tip 61) (.tip 61)) (.tip 61) (.tip 61)) (.three 64 699750 576570
  376343 (.tip 29) (.tip 29) (.tip 59)) (.tip 59)) (.pair 34 (.pair 202 (.three 61
  570020 666658 456851 (.pair 216 (.three 61 531739 704940 456851 (.pair 174 (.tip 61) (.tip
  61)) (.tip 61) (.tip 61)) (.three 61 547125 689553 456851 (.tip 61) (.tip 61) (.tip
  61))) (.three 50 629995 631918 413384 (.three 53 606387 646046 419998 (.tip 53) (.tip 50)
  (.tip 50)) (.three 54 652738 607355 393012 (.tip 52) (.tip 62) (.tip 62)) (.tip 50))
  (.tip 61)) (.pair 222 (.three 53 606387 646046 419998 (.three 61 570020 666658 456851 (.three
  61 552335 684344 456851 (.tip 61) (.tip 61) (.tip 61)) (.pair 215 (.pair 196 (.tip
  53) (.tip 53)) (.tip 53)) (.tip 61)) (.three 52 648113 616858 401187 (.pair 196 (.tip
  50) (.pair 198 (.three 50 629995 631918 413384 (.tip 50) (.tip 52) (.tip 50)) (.tip
  50))) (.pair 196 (.tip 62) (.three 51 661049 598103 386383 (.tip 52) (.tip 62) (.tip
  62))) (.tip 52)) (.tip 50)) (.pair 226 (.three 53 606387 646046 419998 (.pair 214 (.three
  61 570020 666658 456851 (.tip 61) (.tip 53) (.tip 61)) (.three 61 570020 666658 456851
  (.tip 61) (.tip 53) (.tip 61))) (.three 52 648113 616858 401187 (.three 50 629995 631918
  413384 (.tip 50) (.tip 52) (.tip 50)) (.tip 62) (.tip 52)) (.tip 50)) (.three 50
  629995 631918 413384 (.pair 206 (.three 53 605168 647265 419998 (.pair 204 (.tip 61) (.tip
  61)) (.tip 50) (.tip 50)) (.three 53 605168 647265 419998 (.three 61 570020 666658 456851
  (.tip 61) (.tip 53) (.tip 61)) (.tip 50) (.tip 50))) (.three 54 652738 607355 393012
  (.pair 206 (.tip 52) (.tip 52)) (.tip 62) (.tip 62)) (.tip 50))))) (.pair 97 (.pair
  33 (.pair 222 (.pair 196 (.three 52 650738 614233 401187 (.tip 50) (.tip 62) (.tip
  52)) (.three 52 650738 614233 401187 (.pair 198 (.three 50 629995 631918 413384 (.tip 50)
  (.tip 52) (.tip 50)) (.tip 50)) (.tip 62) (.tip 52))) (.pair 205 (.three 52 650738
  614233 401187 (.pair 206 (.tip 50) (.tip 50)) (.tip 62) (.tip 52)) (.pair 206 (.three
  52 643952 621019 401187 (.tip 50) (.tip 52) (.tip 52)) (.three 52 643952 621019 401187
  (.three 50 629995 631918 413384 (.tip 50) (.tip 0) (.tip 50)) (.tip 52) (.tip 52)))))
  (.pair 205 (.tip 50) (.tip 50))) (.tip 50)))))) (.pair 223 (.pair 18 (.pair 67 (.pair
  99 (.pair 12 (.three 67 730891 541319 351757 (.pair 160 (.three 63 711451 554572 359588
  (.pair 120 (.three 63 709398 556625 359588 (.tip 8) (.tip 8) (.tip 63)) (.tip 1))
  (.pair 120 (.three 55 726799 550480 359588 (.three 55 724753 552526 359588 (.tip 8) (.tip
  8) (.tip 55)) (.tip 8) (.tip 55)) (.three 55 726799 550480 359588 (.tip 1) (.tip
  1) (.tip 55))) (.tip 55)) (.tip 8)) (.three 59 748109 534330 351463 (.pair 120 (.three
  59 744615 537825 351463 (.three 67 733579 538630 351757 (.tip 8) (.tip 8) (.tip 59))
  (.tip 8) (.tip 59)) (.tip 59)) (.three 58 750778 522199 337348 (.tip 8) (.tip 8)
  (.tip 58)) (.tip 59)) (.tip 59)) (.pair 162 (.pair 161 (.pair 120 (.three 59 745613
  536827 351463 (.pair 231 (.three 67 733579 538630 351757 (.tip 67) (.tip 59) (.tip 59))
  (.three 67 733579 538630 351757 (.tip 8) (.tip 8) (.tip 59))) (.pair 231 (.three 59
  750355 532084 351463 (.tip 59) (.tip 58) (.tip 59)) (.three 59 750355 532084 351463 (.pair
  122 (.three 59 747984 534456 351463 (.tip 8) (.tip 8) (.tip 59)) (.tip 8)) (.tip
  8) (.tip 59))) (.tip 59)) (.three 59 745613 536827 351463 (.three 67 733579 538630 351757
  (.tip 1) (.tip 1) (.tip 59)) (.three 59 750355 532084 351463 (.tip 1) (.tip 1)
  (.tip 59)) (.tip 59))) (.pair 231 (.three 58 750778 522199 337348 (.three 59 749481 532958
  351463 (.three 59 748833 533607 351463 (.tip 59) (.tip 59) (.tip 59)) (.tip 59) (.tip
  59)) (.tip 58) (.tip 58)) (.pair 122 (.three 58 750778 522199 337348 (.tip 8) (.tip
  8) (.tip 58)) (.tip 8)))) (.pair 231 (.pair 190 (.pair 163 (.tip 58) (.three 58
  750921 522057 337348 (.pair 229 (.tip 58) (.pair 230 (.tip 58) (.tip 58))) (.tip 58)
  (.tip 58))) (.tip 9)) (.tip 8)))) (.tip 1)) (.pair 99 (.pair 192 (.pair 157 (.pair
  36 (.tip 58) (.pair 164 (.pair 191 (.tip 0) (.tip 31)) (.tip 10))) (.pair 231
  (.pair 190 (.tip 58) (.pair 191 (.tip 9) (.tip 17))) (.tip 8))) (.tip 16)) (.tip
  1))) (.pair 39 (.pair 129 (.pair 193 (.tip 10) (.tip 18)) (.tip 18)) (.tip 1)))
  (.pair 211 (.tip 29) (.pair 97 (.tip 15) (.tip 47))))))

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

private theorem info : ∀ v ∈ excluded, v.c + v.a = 2*v.d ∧ v.c ≠ v.a ∧
    (v.map P96.m).sum ≤ 563 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P96.m).dot (levels n) ≤ 234999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P96.m).dot (levels n) ≤ 234999000 := by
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
  obtain ⟨F,hF,hb,hv⟩ := P96.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=563) (E:=235) (C:=8339) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.FlatSeven
