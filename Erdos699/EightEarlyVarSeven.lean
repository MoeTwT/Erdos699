module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlyVarSevenUpperPairs
public import Erdos699.EightEarlyVarSevenRows
public import Erdos699.EightEarlyVarSevenPairs
public import Erdos699.EightEarlyVarSevenPoly74

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.VarSeven
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨2,4,0,1⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P74.m) U o r 161999000

private def base := Grid.edges ++ pairs

private theorem base_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (Grid.edges_hold hn hn14) (pairs_verified hn hn14)

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges ++ VarSevenUpper.pairs

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (holds_append (base_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)) (VarSevenUpper.pairs_verified hn hn14)

private def left : Branch :=
  (.pair 40 (.pair 6 (.pair 142 (.pair 119 (.three 37 554603 830602 932330 (.tip 2)
  (.tip 37) (.tip 37)) (.three 46 556909 816580 903977 (.tip 36) (.tip 37) (.tip 11)))
  (.pair 155 (.tip 40) (.tip 18))) (.pair 67 (.pair 95 (.pair 68 (.three 54 846741
  432059 290842 (.tip 54) (.tip 14) (.tip 54)) (.three 54 828589 450211 290842 (.tip 53)
  (.tip 11) (.tip 54))) (.three 53 744537 500229 337077 (.pair 37 (.tip 52) (.tip 53))
  (.three 54 828589 450211 290842 (.tip 53) (.tip 54) (.tip 54)) (.tip 53))) (.pair 155
  (.pair 18 (.three 54 846741 432059 290842 (.pair 36 (.three 53 757038 487728 337077 (.tip
  53) (.tip 54) (.tip 53)) (.three 4 538597 896287 806420 (.tip 53) (.three 53 757038
  487728 337077 (.tip 53) (.tip 54) (.tip 53)) (.tip 53))) (.three 5 549046 870343 863168
  (.tip 27) (.tip 14) (.tip 45)) (.tip 54)) (.pair 142 (.three 35 565271 841270 868750
  (.three 54 846741 432059 290842 (.tip 54) (.tip 14) (.tip 54)) (.tip 37) (.tip 54))
  (.three 39 546955 895071 819664 (.tip 40) (.tip 11) (.tip 39)))) (.tip 18)))) (.pair 37
  (.pair 41 (.pair 35 (.three 50 593900 626414 414140 (.tip 48) (.tip 52) (.tip 52))
  (.pair 4 (.three 51 527164 676250 436867 (.pair 124 (.pair 8 (.pair 179 (.tip 0)
  (.tip 0)) (.tip 0)) (.pair 183 (.tip 0) (.tip 0))) (.tip 52) (.pair 124 (.pair
  8 (.three 49 627694 602636 381582 (.tip 50) (.tip 52) (.tip 52)) (.tip 52)) (.three
  49 627694 602636 381582 (.tip 50) (.tip 52) (.tip 52)))) (.pair 8 (.pair 160 (.pair
  176 (.three 51 527164 676250 436867 (.pair 175 (.pair 159 (.tip 0) (.tip 0)) (.tip
  0)) (.tip 50) (.tip 50)) (.three 51 527164 676250 436867 (.tip 0) (.tip 50) (.tip
  50))) (.three 51 527164 676250 436867 (.pair 177 (.pair 161 (.tip 0) (.tip 0)) (.pair
  179 (.tip 0) (.tip 0))) (.tip 50) (.tip 50))) (.pair 82 (.three 51 527164 676250
  436867 (.pair 181 (.tip 0) (.tip 0)) (.tip 50) (.tip 50)) (.tip 48))))) (.three 49
  624340 598261 389311 (.tip 48) (.tip 53) (.tip 52))) (.pair 18 (.tip 53) (.tip 18))))

private def right : Branch :=
  (.pair 40 (.pair 21 (.pair 68 (.pair 94 (.pair 119 (.tip 20) (.tip 54)) (.tip
  54)) (.pair 93 (.pair 94 (.tip 53) (.three 53 757038 487728 337077 (.tip 53) (.tip
  54) (.tip 53))) (.three 53 734723 510043 337077 (.tip 52) (.tip 53) (.tip 53)))) (.pair
  174 (.pair 101 (.three 52 655143 583626 392856 (.three 49 626316 596285 389311 (.pair 156
  (.tip 50) (.tip 50)) (.tip 52) (.tip 52)) (.pair 156 (.three 52 668416 570353 392856
  (.tip 52) (.tip 29) (.tip 52)) (.three 52 668416 570353 392856 (.tip 52) (.tip 29)
  (.tip 52))) (.tip 52)) (.pair 97 (.pair 156 (.three 49 628617 593984 389311 (.tip 50)
  (.tip 52) (.tip 52)) (.three 49 628617 593984 389311 (.three 50 604950 615363 414140 (.tip
  50) (.three 49 619965 602636 389311 (.tip 0) (.tip 49) (.tip 49)) (.tip 50)) (.three
  52 657566 581204 392856 (.three 52 651176 587594 392856 (.three 52 647981 590789 392856 (.three
  52 646383 592386 392856 (.tip 52) (.tip 52) (.tip 52)) (.tip 52) (.tip 52)) (.three
  52 654371 584399 392856 (.tip 52) (.tip 52) (.tip 52)) (.tip 52)) (.pair 103 (.tip
  52) (.tip 52)) (.tip 52)) (.tip 52))) (.three 49 628617 593984 389311 (.tip 50) (.tip
  52) (.tip 52)))) (.pair 103 (.tip 29) (.pair 97 (.tip 0) (.tip 47))))) (.pair 80
  (.pair 35 (.three 50 593900 626414 414140 (.three 51 527164 676250 436867 (.tip 0) (.tip
  50) (.tip 48)) (.tip 52) (.tip 52)) (.pair 91 (.pair 4 (.three 51 527164 676250
  436867 (.pair 179 (.pair 163 (.pair 178 (.pair 177 (.tip 0) (.tip 0)) (.tip 0))
  (.tip 0)) (.pair 180 (.tip 0) (.tip 0))) (.tip 52) (.three 49 627694 602636 381582
  (.tip 50) (.tip 52) (.tip 52))) (.pair 160 (.pair 177 (.three 51 527164 676250 436867
  (.pair 176 (.pair 175 (.pair 159 (.tip 0) (.tip 0)) (.tip 0)) (.tip 0)) (.tip
  50) (.pair 176 (.tip 50) (.tip 50))) (.three 51 527164 676250 436867 (.tip 0) (.tip
  50) (.tip 50))) (.pair 8 (.three 51 527164 676250 436867 (.pair 163 (.pair 178 (.pair
  161 (.pair 177 (.tip 0) (.tip 0)) (.pair 162 (.tip 0) (.pair 177 (.tip 0)
  (.tip 0)))) (.tip 0)) (.pair 179 (.tip 0) (.tip 0))) (.tip 50) (.tip 50)) (.three
  51 527164 676250 436867 (.pair 180 (.tip 0) (.tip 0)) (.tip 50) (.tip 50))))) (.three
  51 527164 676250 436867 (.pair 83 (.pair 114 (.pair 166 (.pair 158 (.pair 164 (.tip
  0) (.pair 165 (.tip 0) (.tip 0))) (.pair 180 (.tip 0) (.tip 0))) (.pair 168
  (.pair 180 (.pair 167 (.tip 0) (.tip 0)) (.tip 0)) (.pair 169 (.tip 0) (.tip
  0)))) (.pair 26 (.pair 157 (.pair 169 (.tip 0) (.tip 0)) (.tip 0)) (.tip 0)))
  (.tip 0)) (.tip 52) (.tip 52)))) (.pair 21 (.three 49 619965 602636 389311 (.tip 48)
  (.tip 52) (.tip 52)) (.pair 34 (.pair 58 (.three 50 586861 633453 414140 (.three 51
  527164 676250 436867 (.tip 0) (.tip 50) (.tip 48)) (.tip 52) (.tip 52)) (.three 50
  604950 615363 414140 (.pair 54 (.tip 48) (.pair 170 (.three 55 574441 666965 431998 (.tip
  48) (.tip 50) (.tip 50)) (.tip 50))) (.three 52 660018 578752 392856 (.tip 52) (.tip
  29) (.tip 52)) (.tip 52))) (.pair 174 (.pair 101 (.three 52 647724 591046 392856 (.three
  49 619965 602636 389311 (.three 50 600164 620150 414140 (.tip 50) (.tip 50) (.tip 50))
  (.tip 52) (.tip 52)) (.pair 156 (.three 52 668416 570353 392856 (.tip 52) (.tip 29)
  (.tip 52)) (.three 52 668416 570353 392856 (.tip 52) (.tip 29) (.tip 52))) (.tip 52))
  (.three 49 626498 596103 389311 (.pair 97 (.pair 156 (.tip 50) (.pair 100 (.three 50
  603430 616883 414140 (.tip 50) (.tip 49) (.tip 50)) (.three 50 604950 615363 414140 (.tip
  50) (.tip 49) (.tip 50)))) (.tip 50)) (.pair 97 (.pair 156 (.tip 52) (.three 52
  656506 582263 392856 (.three 52 649586 589183 392856 (.three 52 646126 592643 392856 (.three 49
  628617 593984 389311 (.tip 49) (.tip 52) (.tip 49)) (.tip 52) (.tip 52)) (.three 52
  653046 585723 392856 (.tip 52) (.tip 52) (.tip 52)) (.tip 52)) (.pair 103 (.tip 52)
  (.three 52 660732 578037 392856 (.tip 52) (.tip 52) (.tip 52))) (.tip 52))) (.tip 52))
  (.tip 52))) (.pair 103 (.tip 29) (.pair 97 (.tip 0) (.tip 47))))))))

private def upperTree : Branch :=
  (.pair 40 (.pair 201 (.pair 6 (.pair 94 (.pair 142 (.pair 119 (.three 46 558798
  814692 903977 (.tip 2) (.three 46 590337 783152 903977 (.tip 46) (.tip 13) (.tip 13))
  (.tip 11)) (.three 46 566894 816580 893992 (.three 37 543011 842193 932330 (.tip 34) (.tip
  37) (.tip 37)) (.three 46 590337 783152 903977 (.tip 46) (.three 28 614088 767135 860124
  (.tip 28) (.three 54 846741 432059 290842 (.tip 54) (.tip 13) (.tip 54)) (.tip 28))
  (.tip 13)) (.tip 11))) (.pair 155 (.three 5 549046 891105 842406 (.tip 40) (.tip 11)
  (.tip 45)) (.tip 18))) (.pair 99 (.pair 155 (.pair 44 (.three 39 547443 894583 819664
  (.tip 45) (.tip 13) (.tip 39)) (.three 3 620565 837936 828916 (.tip 11) (.tip 38)
  (.tip 0))) (.tip 16)) (.tip 1))) (.pair 67 (.pair 95 (.pair 94 (.pair 68 (.three
  54 846741 432059 290842 (.tip 54) (.tip 36) (.tip 54)) (.three 54 828589 450211 290842
  (.three 53 757038 487728 337077 (.tip 53) (.tip 26) (.tip 53)) (.tip 38) (.tip 54)))
  (.pair 99 (.three 54 828589 450211 290842 (.three 53 757038 487728 337077 (.tip 53) (.three
  0 646729 820035 812467 (.tip 0) (.tip 0) (.tip 16)) (.tip 53)) (.tip 38) (.tip
  54)) (.pair 21 (.pair 213 (.three 54 828589 450211 290842 (.three 53 757038 487728 337077
  (.tip 53) (.tip 1) (.tip 53)) (.tip 1) (.tip 54)) (.three 54 828589 450211 290842
  (.three 53 757038 487728 337077 (.tip 53) (.tip 29) (.tip 53)) (.tip 54) (.tip 54)))
  (.tip 1)))) (.pair 99 (.pair 0 (.three 53 757038 487728 337077 (.pair 37 (.three 53
  722986 521780 337077 (.tip 52) (.tip 53) (.tip 53)) (.three 53 722986 521780 337077 (.tip
  16) (.tip 53) (.tip 53))) (.three 44 627336 800007 820646 (.three 54 830246 448554 290842
  (.tip 3) (.tip 13) (.tip 54)) (.three 54 830246 448554 290842 (.tip 26) (.tip 13)
  (.tip 54)) (.tip 16)) (.tip 53)) (.pair 37 (.three 53 722986 521780 337077 (.three 52
  668322 570448 392856 (.tip 52) (.tip 1) (.tip 52)) (.tip 53) (.tip 53)) (.three 53
  748392 496375 337077 (.three 53 722986 521780 337077 (.tip 16) (.tip 53) (.tip 53)) (.pair
  109 (.tip 53) (.tip 16)) (.tip 53)))) (.pair 21 (.pair 0 (.three 53 757038 487728
  337077 (.pair 213 (.tip 53) (.tip 53)) (.pair 213 (.tip 1) (.three 54 830246 448554
  290842 (.tip 29) (.tip 54) (.tip 54))) (.tip 53)) (.three 53 722986 521780 337077 (.three
  52 668322 570448 392856 (.tip 52) (.tip 1) (.tip 52)) (.tip 53) (.tip 53))) (.three
  52 655143 583626 392856 (.tip 1) (.tip 1) (.tip 52))))) (.pair 99 (.pair 155 (.pair
  94 (.pair 18 (.pair 68 (.pair 142 (.three 54 846741 432059 290842 (.tip 54) (.three
  35 575323 831217 868750 (.tip 14) (.tip 38) (.tip 13)) (.tip 54)) (.three 54 846741
  432059 290842 (.three 4 538597 896287 806420 (.tip 54) (.three 54 828589 450211 290842 (.tip
  26) (.tip 54) (.tip 54)) (.tip 39)) (.tip 6) (.tip 54))) (.three 54 832970 445831
  290842 (.pair 36 (.three 53 757038 487728 337077 (.tip 53) (.tip 3) (.tip 53)) (.three
  4 538597 897909 804799 (.tip 53) (.three 53 757038 487728 337077 (.tip 53) (.tip 3)
  (.tip 53)) (.tip 53))) (.three 25 543476 872064 854007 (.tip 27) (.tip 11) (.tip 39))
  (.tip 54))) (.pair 142 (.three 35 575323 831217 868750 (.three 54 846741 432059 290842 (.tip
  54) (.tip 14) (.tip 54)) (.three 46 590131 791243 896094 (.tip 37) (.tip 13) (.tip
  38)) (.tip 13)) (.three 5 549046 891105 842406 (.tip 40) (.three 35 579445 840445 855400
  (.tip 11) (.tip 38) (.tip 54)) (.tip 45)))) (.pair 18 (.pair 69 (.three 54 828589
  450211 290842 (.pair 36 (.three 53 757038 487728 337077 (.tip 53) (.tip 0) (.tip 53))
  (.three 53 757038 487728 337077 (.tip 53) (.three 4 538597 900099 802608 (.tip 39) (.three
  26 633475 804372 816952 (.tip 26) (.tip 26) (.tip 31)) (.tip 39)) (.tip 53))) (.three
  3 603106 843064 841247 (.tip 41) (.tip 38) (.tip 39)) (.tip 54)) (.three 54 828589
  450211 290842 (.three 53 757038 487728 337077 (.tip 53) (.pair 109 (.three 0 646729 820035
  812467 (.tip 0) (.tip 0) (.tip 17)) (.tip 0)) (.tip 53)) (.three 26 623158 804372
  827268 (.tip 11) (.tip 13) (.tip 0)) (.tip 54))) (.pair 69 (.three 39 547443 894583
  819664 (.tip 45) (.three 3 603106 843064 841247 (.tip 11) (.tip 38) (.tip 0)) (.tip
  39)) (.three 26 623158 804372 827268 (.tip 11) (.tip 13) (.tip 0))))) (.pair 18 (.tip
  16) (.tip 16))) (.pair 94 (.three 54 846741 432059 290842 (.tip 53) (.tip 0) (.tip
  54)) (.pair 21 (.three 54 828589 450211 290842 (.pair 213 (.tip 53) (.tip 53)) (.tip
  1) (.tip 54)) (.tip 1)))))) (.pair 213 (.pair 12 (.tip 52) (.tip 1)) (.pair 97
  (.pair 212 (.three 52 645479 593290 392856 (.three 49 621484 601117 389311 (.tip 50) (.tip
  52) (.tip 52)) (.tip 52) (.tip 52)) (.pair 33 (.pair 195 (.three 52 645479 593290
  392856 (.three 49 621484 601117 389311 (.pair 196 (.tip 50) (.tip 50)) (.pair 196 (.tip
  52) (.tip 52)) (.tip 52)) (.pair 208 (.tip 52) (.pair 196 (.three 52 658980 579789
  392856 (.tip 52) (.tip 52) (.tip 52)) (.three 52 658980 579789 392856 (.tip 52) (.tip
  52) (.tip 52)))) (.tip 52)) (.pair 156 (.three 49 628617 593984 389311 (.pair 196 (.three
  50 604950 615363 414140 (.tip 50) (.tip 49) (.tip 50)) (.three 50 604950 615363 414140
  (.tip 50) (.three 49 619965 602636 389311 (.tip 0) (.tip 49) (.tip 49)) (.tip 50)))
  (.pair 196 (.tip 52) (.three 52 652535 586234 392856 (.three 52 648660 590109 392856 (.three
  52 646723 592047 392856 (.three 52 645754 593015 392856 (.tip 52) (.tip 52) (.tip 52))
  (.tip 52) (.tip 52)) (.three 52 650598 588172 392856 (.tip 52) (.tip 52) (.tip 52))
  (.tip 52)) (.three 52 656410 582359 392856 (.tip 52) (.tip 52) (.tip 52)) (.tip 52)))
  (.tip 52)) (.three 49 628617 593984 389311 (.tip 50) (.tip 52) (.tip 52)))) (.pair 195
  (.three 52 645479 593290 392856 (.tip 52) (.tip 52) (.tip 52)) (.pair 156 (.three 49
  628617 593984 389311 (.tip 50) (.tip 52) (.tip 52)) (.three 49 628617 593984 389311 (.three
  50 604950 615363 414140 (.tip 50) (.three 49 619965 602636 389311 (.tip 0) (.tip 49)
  (.tip 49)) (.tip 50)) (.three 52 652535 586234 392856 (.three 52 648660 590109 392856 (.three
  52 646723 592047 392856 (.tip 52) (.tip 52) (.tip 52)) (.tip 52) (.tip 52)) (.three
  52 656410 582359 392856 (.tip 52) (.tip 52) (.tip 52)) (.tip 52)) (.tip 52)))))) (.pair
  174 (.pair 195 (.tip 52) (.three 49 628617 593984 389311 (.tip 50) (.tip 52) (.tip
  52))) (.tip 47))))) (.pair 80 (.pair 37 (.pair 41 (.pair 35 (.three 50 593900 626414
  414140 (.three 51 527164 676250 436867 (.pair 79 (.pair 183 (.tip 0) (.tip 0)) (.tip
  0)) (.tip 50) (.tip 48)) (.pair 21 (.three 52 668416 570353 392856 (.tip 52) (.tip
  53) (.tip 52)) (.tip 52)) (.tip 52)) (.pair 91 (.pair 4 (.pair 82 (.three 51
  527164 676250 436867 (.pair 8 (.pair 179 (.pair 163 (.pair 178 (.pair 177 (.tip 0)
  (.tip 0)) (.tip 0)) (.tip 0)) (.tip 0)) (.pair 180 (.tip 0) (.tip 0))) (.tip
  52) (.pair 8 (.three 49 627694 602636 381582 (.tip 50) (.tip 52) (.tip 52)) (.three
  49 627694 602636 381582 (.tip 50) (.tip 52) (.tip 52)))) (.three 51 529331 674083 436867
  (.tip 51) (.tip 52) (.tip 52))) (.pair 8 (.pair 160 (.pair 176 (.three 51 527164
  676250 436867 (.pair 175 (.pair 159 (.tip 0) (.tip 0)) (.tip 0)) (.tip 50) (.tip
  50)) (.three 51 527164 676250 436867 (.tip 0) (.tip 50) (.tip 50))) (.three 51 527164
  676250 436867 (.pair 163 (.pair 178 (.pair 161 (.pair 177 (.tip 0) (.tip 0)) (.pair
  162 (.tip 0) (.pair 177 (.tip 0) (.tip 0)))) (.tip 0)) (.pair 179 (.tip 0)
  (.tip 0))) (.tip 50) (.tip 50))) (.pair 82 (.three 51 527164 676250 436867 (.pair 180
  (.tip 0) (.tip 0)) (.tip 50) (.tip 50)) (.three 51 527164 676250 436867 (.tip 0)
  (.tip 50) (.tip 50))))) (.three 51 527164 676250 436867 (.pair 83 (.pair 82 (.pair 114
  (.pair 181 (.pair 166 (.pair 180 (.pair 164 (.pair 158 (.tip 0) (.tip 0)) (.pair
  158 (.pair 165 (.tip 0) (.tip 0)) (.tip 0))) (.tip 0)) (.pair 221 (.pair 180
  (.tip 0) (.tip 0)) (.pair 223 (.pair 222 (.tip 0) (.tip 0)) (.tip 0)))) (.pair
  183 (.pair 182 (.tip 0) (.tip 0)) (.tip 0))) (.pair 224 (.pair 183 (.pair 181
  (.pair 223 (.pair 222 (.tip 0) (.tip 0)) (.tip 0)) (.pair 182 (.pair 223 (.tip
  0) (.tip 0)) (.tip 0))) (.tip 0)) (.pair 183 (.tip 0) (.tip 0)))) (.pair 38
  (.pair 183 (.tip 0) (.tip 0)) (.tip 0))) (.pair 79 (.pair 183 (.tip 0) (.tip
  0)) (.tip 0))) (.three 49 619965 602636 389311 (.tip 50) (.tip 52) (.tip 52)) (.pair
  82 (.three 49 627694 602636 381582 (.tip 50) (.tip 52) (.tip 52)) (.tip 52))))) (.pair
  43 (.three 49 624340 598261 389311 (.pair 99 (.three 48 564291 669773 452260 (.tip 48)
  (.tip 50) (.tip 48)) (.pair 213 (.three 48 564291 669773 452260 (.tip 48) (.tip 1)
  (.tip 48)) (.three 48 564291 669773 452260 (.tip 48) (.tip 50) (.tip 48)))) (.pair 99
  (.three 53 722986 521780 337077 (.tip 52) (.tip 53) (.tip 53)) (.pair 213 (.three 53
  722986 521780 337077 (.tip 52) (.tip 53) (.tip 53)) (.pair 21 (.three 53 722986 521780
  337077 (.tip 52) (.tip 53) (.tip 53)) (.tip 52)))) (.tip 52)) (.pair 99 (.three 52
  668416 570353 392856 (.tip 52) (.tip 53) (.tip 52)) (.pair 21 (.three 52 668416 570353
  392856 (.tip 52) (.tip 53) (.tip 52)) (.tip 52))))) (.pair 99 (.pair 36 (.pair 12
  (.tip 53) (.tip 53)) (.pair 18 (.tip 53) (.tip 16))) (.tip 53))) (.pair 213 (.pair
  12 (.pair 43 (.three 49 619965 602636 389311 (.pair 60 (.three 51 529331 674083 436867
  (.tip 51) (.tip 50) (.tip 50)) (.pair 99 (.three 48 564291 669773 452260 (.tip 48)
  (.tip 50) (.tip 48)) (.three 48 564291 669773 452260 (.tip 48) (.tip 1) (.tip 48))))
  (.pair 99 (.three 52 668416 570353 392856 (.tip 52) (.tip 53) (.tip 52)) (.three 52
  668416 570353 392856 (.tip 52) (.tip 53) (.tip 52))) (.tip 52)) (.pair 99 (.pair 37
  (.three 52 668416 570353 392856 (.tip 52) (.tip 53) (.tip 52)) (.tip 53)) (.three 52
  668416 570353 392856 (.tip 52) (.tip 53) (.tip 52)))) (.pair 18 (.pair 99 (.pair 36
  (.tip 53) (.tip 53)) (.tip 53)) (.tip 1))) (.pair 201 (.three 49 619965 602636 389311
  (.three 51 529331 674083 436867 (.tip 51) (.tip 50) (.tip 50)) (.pair 21 (.three 52
  668416 570353 392856 (.tip 52) (.tip 53) (.tip 52)) (.tip 52)) (.tip 52)) (.pair 34
  (.pair 192 (.three 50 579243 641070 414140 (.pair 206 (.three 51 527164 676250 436867 (.pair
  217 (.tip 0) (.tip 0)) (.tip 48) (.tip 48)) (.three 51 529331 674083 436867 (.tip
  51) (.tip 48) (.tip 48))) (.three 49 628617 593984 389311 (.tip 50) (.tip 52) (.tip
  52)) (.tip 52)) (.three 50 597793 622521 414140 (.pair 212 (.three 48 564291 669773 452260
  (.three 51 529331 674083 436867 (.tip 51) (.tip 48) (.tip 48)) (.pair 188 (.three 50
  579243 641070 414140 (.tip 55) (.tip 50) (.tip 50)) (.tip 50)) (.tip 48)) (.pair 214
  (.pair 204 (.three 48 564291 669773 452260 (.tip 48) (.tip 50) (.tip 48)) (.three 55
  574224 667182 431998 (.three 51 529331 674083 436867 (.tip 51) (.tip 48) (.tip 48)) (.three
  50 579243 641070 414140 (.tip 15) (.tip 50) (.tip 50)) (.tip 50))) (.pair 216 (.three
  50 579243 641070 414140 (.pair 194 (.tip 48) (.three 48 564291 669773 452260 (.tip 48)
  (.pair 219 (.three 55 574945 666460 431998 (.tip 55) (.tip 15) (.tip 55)) (.three 55
  574945 666460 431998 (.tip 55) (.tip 0) (.tip 55))) (.tip 48))) (.tip 50) (.tip 50))
  (.pair 171 (.three 50 579243 641070 414140 (.pair 194 (.tip 48) (.pair 219 (.three 55
  574278 667127 431998 (.tip 48) (.tip 55) (.tip 55)) (.pair 225 (.three 55 574278 667127
  431998 (.tip 48) (.pair 220 (.tip 55) (.tip 55)) (.tip 55)) (.pair 170 (.pair 220
  (.tip 0) (.tip 0)) (.tip 0))))) (.tip 50) (.tip 50)) (.pair 196 (.three 50 579243
  641070 414140 (.tip 15) (.tip 50) (.tip 50)) (.three 50 579243 641070 414140 (.pair 172
  (.tip 0) (.pair 173 (.tip 0) (.tip 0))) (.tip 50) (.tip 50))))))) (.pair 212 (.three
  52 646775 591995 392856 (.three 49 623428 599174 389311 (.tip 50) (.tip 52) (.tip 52))
  (.tip 52) (.tip 52)) (.pair 208 (.three 52 646775 591995 392856 (.three 49 623428 599174
  389311 (.tip 50) (.tip 52) (.tip 52)) (.tip 52) (.tip 52)) (.three 49 628617 593984
  389311 (.pair 196 (.tip 49) (.three 49 619965 602636 389311 (.three 50 604950 615363 414140
  (.tip 50) (.tip 0) (.tip 50)) (.tip 49) (.tip 49))) (.pair 195 (.pair 196 (.three
  52 658633 580136 392856 (.tip 52) (.tip 52) (.tip 52)) (.three 52 658633 580136 392856
  (.tip 52) (.tip 52) (.tip 52))) (.pair 196 (.tip 52) (.three 52 652535 586234 392856
  (.three 52 648660 590109 392856 (.three 52 646723 592047 392856 (.tip 52) (.tip 52) (.tip
  52)) (.tip 52) (.tip 52)) (.three 52 656410 582359 392856 (.tip 52) (.tip 52) (.tip
  52)) (.tip 52)))) (.tip 52)))) (.tip 52))) (.pair 97 (.pair 212 (.three 49 628617 593984
  389311 (.three 50 604490 615824 414140 (.tip 50) (.tip 49) (.tip 50)) (.tip 52) (.tip
  52)) (.pair 33 (.pair 195 (.three 49 628617 593984 389311 (.three 50 604490 615824 414140
  (.tip 50) (.tip 49) (.tip 50)) (.pair 208 (.tip 52) (.pair 196 (.three 52 658633
  580136 392856 (.tip 52) (.tip 52) (.tip 52)) (.three 52 658633 580136 392856 (.tip 52)
  (.tip 52) (.tip 52)))) (.tip 52)) (.pair 156 (.three 49 621468 601134 389311 (.pair 196
  (.three 50 600915 619398 414140 (.tip 50) (.tip 50) (.tip 50)) (.three 50 600915 619398
  414140 (.tip 50) (.three 50 604950 615363 414140 (.tip 50) (.tip 49) (.tip 50)) (.tip
  50))) (.pair 196 (.tip 52) (.three 52 648960 589809 392856 (.three 49 628617 593984 389311
  (.tip 49) (.three 52 646873 591897 392856 (.three 52 645829 592940 392856 (.tip 52) (.tip
  52) (.tip 52)) (.tip 52) (.tip 52)) (.tip 52)) (.three 52 654623 584147 392856 (.three
  52 651792 586978 392856 (.tip 52) (.tip 52) (.tip 52)) (.three 52 657454 581316 392856
  (.tip 52) (.tip 52) (.tip 52)) (.tip 52)) (.tip 52))) (.tip 52)) (.three 49 621468
  601134 389311 (.tip 50) (.tip 52) (.tip 52)))) (.pair 195 (.three 49 628617 593984 389311
  (.tip 50) (.tip 52) (.tip 52)) (.pair 156 (.three 49 621468 601134 389311 (.tip 50)
  (.tip 52) (.tip 52)) (.three 49 621468 601134 389311 (.pair 100 (.tip 50) (.three 50
  604950 615363 414140 (.tip 50) (.tip 49) (.tip 50))) (.three 52 648960 589809 392856 (.three
  49 628617 593984 389311 (.tip 49) (.three 52 646873 591897 392856 (.tip 52) (.tip 52)
  (.tip 52)) (.tip 52)) (.three 52 654623 584147 392856 (.three 52 651792 586978 392856 (.tip
  52) (.tip 52) (.tip 52)) (.tip 52) (.tip 52)) (.tip 52)) (.tip 52)))))) (.pair 174
  (.pair 195 (.tip 52) (.three 49 621468 601134 389311 (.tip 50) (.tip 52) (.tip 52)))
  (.tip 47))))))))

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
    (v.map P74.m).sum ≤ 392 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P74.m).dot (levels n) ≤ 161999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P74.m).dot (levels n) ≤ 161999000 := by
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
  obtain ⟨F,hF,hb,hv⟩ := P74.witness hij hj
  have hl := numerical (M:=392) (E:=162) (C:=4879) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.VarSeven
