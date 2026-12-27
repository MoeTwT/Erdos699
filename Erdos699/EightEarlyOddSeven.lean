module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlyOddSevenRows
public import Erdos699.EightEarlyOddSevenPairs
public import Erdos699.EightEarlyOddSevenPoly45

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OddSeven
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨2,5,0,1⟩,⟨2,6,0,1⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P45.m) U o r 124999000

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
  (.pair 40 (.pair 68 (.pair 142 (.pair 6 (.pair 119 (.tip 2) (.tip 36)) (.three
  35 565271 841270 868750 (.tip 49) (.tip 37) (.tip 49))) (.pair 155 (.three 39 546955
  895071 819664 (.tip 40) (.tip 11) (.tip 39)) (.tip 18))) (.pair 67 (.pair 93 (.three
  49 817012 471456 304567 (.tip 48) (.tip 11) (.tip 49)) (.pair 0 (.pair 37 (.three
  48 758542 533082 357614 (.tip 48) (.tip 49) (.tip 49)) (.three 49 817012 471456 304567
  (.tip 48) (.tip 49) (.tip 49))) (.pair 37 (.three 48 742028 549597 357614 (.tip 57)
  (.tip 48) (.tip 48)) (.tip 48)))) (.pair 155 (.pair 18 (.three 49 837804 450665 304567
  (.tip 49) (.tip 40) (.tip 49)) (.tip 40)) (.tip 18)))) (.pair 37 (.pair 35 (.pair
  61 (.three 50 617996 650510 425530 (.tip 54) (.tip 48) (.tip 48)) (.three 57 647526
  617445 401187 (.tip 50) (.tip 48) (.tip 48))) (.pair 79 (.pair 4 (.three 53 551011
  687250 443973 (.pair 124 (.tip 0) (.tip 0)) (.tip 50) (.tip 50)) (.pair 8 (.pair
  163 (.pair 158 (.three 53 551011 687250 443973 (.pair 162 (.tip 0) (.tip 0)) (.tip
  54) (.tip 54)) (.three 53 551011 687250 443973 (.tip 0) (.tip 54) (.tip 54))) (.three
  53 551011 687250 443973 (.tip 0) (.tip 54) (.tip 54))) (.pair 89 (.tip 54) (.tip
  54)))) (.pair 60 (.tip 50) (.tip 50)))) (.tip 48)))

private def right : Branch :=
  (.pair 40 (.pair 21 (.pair 68 (.pair 94 (.tip 49) (.tip 49)) (.pair 93 (.pair
  94 (.tip 49) (.three 49 817012 471456 304567 (.tip 48) (.tip 49) (.tip 49))) (.pair
  0 (.three 48 758542 533082 357614 (.tip 48) (.tip 49) (.tip 49)) (.three 48 742028
  549597 357614 (.tip 57) (.tip 48) (.tip 48))))) (.pair 101 (.pair 161 (.tip 29) (.pair
  156 (.three 58 657444 604895 391424 (.tip 57) (.tip 58) (.tip 58)) (.three 58 657444
  604895 391424 (.tip 57) (.three 56 661160 597992 386383 (.tip 58) (.tip 29) (.tip 56))
  (.tip 58)))) (.pair 97 (.pair 156 (.tip 57) (.pair 103 (.three 52 654883 609649 396225
  (.three 57 647371 617600 401187 (.pair 157 (.tip 57) (.tip 57)) (.pair 157 (.tip 52)
  (.tip 52)) (.tip 57)) (.three 56 661049 598103 386383 (.tip 58) (.tip 56) (.tip 56))
  (.tip 52)) (.three 52 652189 612343 396225 (.pair 157 (.three 57 646024 618947 401187 (.tip
  57) (.tip 57) (.tip 57)) (.three 57 646024 618947 401187 (.three 51 634004 621502 401912
  (.tip 51) (.three 57 644747 620225 401187 (.tip 57) (.tip 57) (.tip 57)) (.tip 57))
  (.three 57 649107 615865 401187 (.tip 57) (.three 57 650648 614324 401187 (.tip 57) (.tip
  52) (.tip 57)) (.tip 57)) (.tip 57))) (.pair 157 (.three 58 657477 604862 391424 (.tip
  52) (.tip 58) (.tip 58)) (.three 58 657477 604862 391424 (.three 52 654833 609699 396225
  (.tip 52) (.tip 52) (.tip 52)) (.three 56 661049 598103 386383 (.tip 58) (.tip 56)
  (.tip 56)) (.tip 58))) (.tip 52)))) (.pair 30 (.pair 103 (.three 52 654883 609649 396225
  (.tip 57) (.tip 58) (.tip 52)) (.three 52 652189 612343 396225 (.tip 57) (.tip 52)
  (.tip 52))) (.pair 160 (.pair 103 (.tip 58) (.three 56 661049 598103 386383 (.tip 58)
  (.tip 56) (.tip 56))) (.tip 47)))))) (.pair 80 (.pair 35 (.three 50 617996 650510 425530
  (.tip 54) (.tip 48) (.tip 48)) (.pair 91 (.pair 4 (.three 53 551011 687250 443973
  (.pair 165 (.tip 0) (.tip 0)) (.tip 50) (.tip 50)) (.pair 107 (.pair 8 (.pair
  163 (.pair 158 (.three 53 551011 687250 443973 (.pair 162 (.tip 0) (.tip 0)) (.tip
  54) (.tip 54)) (.three 53 551011 687250 443973 (.tip 0) (.tip 54) (.tip 54))) (.three
  53 551011 687250 443973 (.tip 0) (.tip 54) (.tip 54))) (.tip 54)) (.pair 8 (.three
  53 551011 687250 443973 (.pair 159 (.pair 165 (.pair 164 (.tip 0) (.tip 0)) (.tip
  0)) (.tip 0)) (.tip 54) (.tip 54)) (.three 53 551011 687250 443973 (.tip 0) (.tip
  54) (.tip 54))))) (.pair 83 (.three 53 551011 687250 443973 (.pair 114 (.pair 90 (.tip
  0) (.tip 0)) (.tip 0)) (.tip 50) (.tip 50)) (.three 53 557908 680353 443973 (.tip
  53) (.tip 50) (.tip 50))))) (.pair 21 (.three 51 633692 621815 401912 (.tip 50) (.tip
  48) (.tip 48)) (.pair 34 (.pair 50 (.three 54 601988 657045 432988 (.tip 54) (.tip
  50) (.tip 50)) (.pair 161 (.three 55 622015 639899 413384 (.tip 54) (.tip 29) (.tip
  55)) (.pair 52 (.three 50 615827 652679 425530 (.tip 54) (.tip 50) (.tip 50)) (.three
  55 622013 639900 413384 (.three 54 590545 668488 432988 (.tip 53) (.tip 50) (.tip 54))
  (.three 52 651193 613338 396225 (.tip 55) (.tip 52) (.tip 52)) (.tip 55))))) (.pair 101
  (.pair 161 (.tip 29) (.pair 156 (.three 52 651193 613338 396225 (.tip 55) (.tip 52)
  (.tip 52)) (.three 52 651193 613338 396225 (.three 51 633374 622132 401912 (.tip 55) (.tip
  57) (.tip 57)) (.three 56 661160 597992 386383 (.tip 52) (.tip 29) (.tip 56)) (.tip
  52)))) (.pair 30 (.pair 156 (.three 57 647683 617288 401187 (.tip 55) (.tip 52) (.tip
  57)) (.pair 100 (.three 57 647683 617288 401187 (.three 51 633364 622142 401912 (.tip 55)
  (.tip 57) (.tip 57)) (.three 58 657698 604640 391424 (.tip 52) (.tip 58) (.tip 58))
  (.tip 57)) (.pair 97 (.three 52 651709 612822 396225 (.three 51 634004 621502 401912 (.pair
  157 (.tip 51) (.tip 51)) (.pair 157 (.tip 57) (.three 57 647589 617382 401187 (.three
  57 645529 619442 401187 (.three 57 644499 620472 401187 (.tip 57) (.tip 57) (.tip 57))
  (.tip 57) (.tip 57)) (.three 57 649649 615322 401187 (.tip 57) (.three 57 650679 614292
  401187 (.tip 57) (.tip 52) (.tip 57)) (.tip 57)) (.tip 57))) (.tip 57)) (.pair 103
  (.three 58 659321 603017 391424 (.tip 52) (.pair 157 (.three 56 661160 597992 386383 (.tip
  56) (.tip 0) (.tip 56)) (.three 56 661160 597992 386383 (.tip 56) (.tip 0) (.tip
  56))) (.tip 58)) (.pair 157 (.three 58 657237 605101 391424 (.tip 52) (.tip 58) (.tip
  58)) (.three 58 657237 605101 391424 (.three 52 654473 610058 396225 (.tip 52) (.tip 52)
  (.tip 52)) (.three 56 661049 598103 386383 (.tip 58) (.tip 56) (.tip 56)) (.tip 58))))
  (.tip 52)) (.three 52 651709 612822 396225 (.tip 57) (.tip 52) (.tip 52))))) (.pair 97
  (.pair 156 (.tip 58) (.pair 103 (.three 56 661160 597992 386383 (.tip 58) (.tip 0)
  (.tip 56)) (.pair 157 (.tip 58) (.three 56 661049 598103 386383 (.tip 58) (.tip 56)
  (.tip 56))))) (.pair 160 (.pair 103 (.tip 58) (.three 56 661049 598103 386383 (.tip 58)
  (.tip 56) (.tip 56))) (.tip 47)))))))))

private def upperTree : Branch :=
  (.pair 40 (.pair 183 (.pair 6 (.pair 94 (.pair 143 (.pair 119 (.tip 2) (.tip
  2)) (.tip 45)) (.pair 99 (.tip 45) (.tip 1))) (.pair 18 (.pair 95 (.pair 94
  (.pair 68 (.three 35 562311 844706 868274 (.tip 27) (.three 46 585634 800235 891597 (.tip
  37) (.tip 13) (.tip 13)) (.tip 45)) (.three 49 828193 460275 304567 (.pair 36 (.tip
  49) (.tip 39)) (.tip 40) (.tip 49))) (.pair 99 (.pair 36 (.three 49 817012 471456
  304567 (.pair 67 (.pair 109 (.three 48 758542 533082 357614 (.tip 48) (.tip 16) (.tip
  48)) (.tip 16)) (.tip 16)) (.tip 38) (.tip 49)) (.pair 69 (.three 49 828891 459577
  304567 (.tip 39) (.tip 41) (.tip 49)) (.three 49 828891 459577 304567 (.tip 49) (.tip
  38) (.tip 49)))) (.pair 21 (.three 49 817012 471456 304567 (.tip 1) (.tip 1) (.tip
  49)) (.tip 1)))) (.pair 99 (.pair 67 (.pair 0 (.pair 93 (.three 49 817012 471456
  304567 (.pair 12 (.three 48 758542 533082 357614 (.tip 48) (.tip 8) (.tip 48)) (.pair
  109 (.three 48 758542 533082 357614 (.tip 48) (.tip 16) (.tip 48)) (.three 48 758542
  533082 357614 (.tip 48) (.tip 16) (.tip 48)))) (.tip 38) (.tip 49)) (.pair 12 (.three
  48 758542 533082 357614 (.tip 48) (.three 26 634377 804355 816067 (.tip 49) (.tip 49)
  (.tip 8)) (.tip 49)) (.three 7 640493 812128 814276 (.three 49 817012 471456 304567 (.tip
  48) (.tip 49) (.tip 49)) (.three 49 817012 471456 304567 (.tip 48) (.tip 49) (.tip
  49)) (.pair 109 (.three 48 758542 533082 357614 (.tip 48) (.tip 16) (.tip 48)) (.tip
  48))))) (.pair 37 (.three 48 742028 549597 357614 (.three 56 661160 597992 386383 (.tip 57)
  (.tip 48) (.tip 48)) (.tip 48) (.tip 48)) (.pair 12 (.three 48 758542 533082 357614
  (.tip 48) (.tip 8) (.tip 48)) (.pair 109 (.three 48 758542 533082 357614 (.tip 48)
  (.tip 16) (.tip 48)) (.three 48 758542 533082 357614 (.tip 48) (.tip 16) (.tip 48))))))
  (.pair 69 (.three 49 818502 469966 304567 (.tip 39) (.tip 45) (.tip 49)) (.three 49
  818502 469966 304567 (.tip 16) (.tip 38) (.tip 49)))) (.pair 21 (.pair 0 (.pair 93
  (.pair 195 (.three 49 817012 471456 304567 (.tip 1) (.tip 1) (.tip 49)) (.three 49
  817012 471456 304567 (.tip 48) (.tip 49) (.tip 49))) (.three 48 758542 533082 357614 (.tip
  1) (.pair 195 (.tip 1) (.tip 49)) (.tip 49))) (.three 48 742028 549597 357614 (.pair
  195 (.tip 1) (.tip 57)) (.tip 1) (.tip 48))) (.tip 1)))) (.pair 99 (.pair 155
  (.pair 94 (.three 30 540343 872399 849486 (.tip 40) (.tip 36) (.tip 45)) (.three 39
  547443 894583 819664 (.tip 45) (.tip 38) (.tip 39))) (.tip 16)) (.pair 94 (.tip 49)
  (.tip 1))))) (.pair 195 (.pair 67 (.tip 1) (.tip 1)) (.pair 97 (.pair 194 (.pair
  170 (.tip 57) (.tip 57)) (.pair 177 (.pair 190 (.three 58 657264 605075 391424 (.tip
  57) (.tip 58) (.tip 58)) (.pair 176 (.tip 57) (.three 52 655950 608581 396225 (.pair
  178 (.tip 57) (.tip 57)) (.pair 178 (.tip 58) (.three 56 661160 597992 386383 (.tip
  58) (.tip 0) (.tip 56))) (.tip 52)))) (.pair 33 (.pair 156 (.pair 178 (.tip 57)
  (.three 57 650072 614899 401187 (.three 57 644966 620006 401187 (.tip 57) (.tip 57) (.tip
  57)) (.three 52 654959 609573 396225 (.tip 52) (.tip 58) (.tip 52)) (.tip 57))) (.tip
  57)) (.pair 156 (.tip 57) (.three 57 650072 614899 401187 (.pair 157 (.tip 57) (.three
  57 644966 620006 401187 (.three 51 634004 621502 401912 (.tip 51) (.tip 57) (.tip 57))
  (.three 57 647519 617453 401187 (.tip 57) (.tip 57) (.tip 57)) (.tip 57))) (.pair 157
  (.tip 52) (.three 52 654959 609573 396225 (.three 52 652296 612236 396225 (.three 52 651193
  613338 396225 (.tip 57) (.tip 52) (.tip 52)) (.tip 52) (.tip 52)) (.three 58 656525
  605813 391424 (.tip 52) (.tip 58) (.tip 58)) (.tip 52))) (.tip 57)))))) (.pair 177 (.tip
  57) (.pair 30 (.tip 57) (.pair 160 (.tip 58) (.tip 47))))))) (.pair 80 (.pair 37
  (.pair 35 (.pair 61 (.three 50 617996 650510 425530 (.three 53 551011 687250 443973 (.tip
  0) (.tip 54) (.tip 54)) (.pair 21 (.three 56 661160 597992 386383 (.tip 55) (.tip
  48) (.tip 48)) (.tip 29)) (.tip 48)) (.pair 99 (.pair 43 (.three 57 647526 617445
  401187 (.tip 50) (.tip 48) (.tip 48)) (.three 56 661160 597992 386383 (.tip 57) (.tip
  48) (.tip 48))) (.three 57 647526 617445 401187 (.three 54 590771 668262 432988 (.tip 1)
  (.tip 1) (.tip 50)) (.pair 21 (.pair 195 (.tip 1) (.tip 48)) (.tip 1)) (.tip
  48)))) (.pair 41 (.pair 91 (.pair 4 (.pair 82 (.three 53 551011 687250 443973 (.pair
  8 (.tip 0) (.tip 0)) (.tip 50) (.tip 50)) (.three 53 555815 682446 443973 (.tip
  53) (.tip 50) (.tip 50))) (.pair 8 (.pair 107 (.pair 163 (.pair 158 (.three 53
  551011 687250 443973 (.pair 162 (.tip 0) (.tip 0)) (.tip 54) (.tip 54)) (.three 53
  551011 687250 443973 (.tip 0) (.tip 54) (.tip 54))) (.three 53 551011 687250 443973 (.tip
  0) (.tip 54) (.tip 54))) (.three 53 551011 687250 443973 (.pair 159 (.pair 165 (.pair
  164 (.tip 0) (.tip 0)) (.tip 0)) (.tip 0)) (.tip 54) (.tip 54))) (.pair 82
  (.pair 124 (.three 53 551011 687250 443973 (.tip 0) (.tip 54) (.tip 54)) (.three 53
  551011 687250 443973 (.tip 0) (.tip 54) (.tip 54))) (.tip 54)))) (.pair 83 (.three 53
  551011 687250 443973 (.pair 82 (.pair 114 (.pair 124 (.pair 165 (.tip 0) (.tip 0))
  (.pair 89 (.pair 106 (.tip 0) (.tip 0)) (.tip 0))) (.pair 26 (.pair 89 (.tip
  0) (.tip 0)) (.tip 0))) (.tip 0)) (.tip 50) (.tip 50)) (.three 53 557908 680353
  443973 (.tip 53) (.tip 50) (.tip 50)))) (.pair 99 (.pair 14 (.three 54 601988 657045
  432988 (.tip 54) (.tip 50) (.tip 50)) (.tip 50)) (.three 54 601988 657045 432988 (.tip
  1) (.tip 1) (.tip 50))))) (.pair 99 (.pair 18 (.tip 48) (.tip 16)) (.tip 1)))
  (.pair 195 (.pair 12 (.pair 43 (.three 51 633692 621815 401912 (.three 53 557908 680353
  443973 (.tip 1) (.tip 1) (.tip 50)) (.pair 99 (.tip 48) (.tip 1)) (.tip 48))
  (.pair 99 (.pair 37 (.three 56 661160 597992 386383 (.tip 57) (.tip 48) (.tip 48))
  (.tip 48)) (.tip 1))) (.pair 18 (.tip 1) (.tip 1))) (.pair 183 (.three 51 633692
  621815 401912 (.three 53 557908 680353 443973 (.tip 53) (.tip 50) (.tip 50)) (.pair 21
  (.tip 48) (.tip 29)) (.tip 48)) (.pair 34 (.pair 174 (.three 54 596557 662477 432988
  (.pair 188 (.three 53 551011 687250 443973 (.tip 0) (.tip 54) (.tip 54)) (.tip 54))
  (.three 51 634004 621502 401912 (.tip 50) (.tip 57) (.tip 57)) (.tip 50)) (.pair 194
  (.three 50 621889 646617 425530 (.three 54 589447 669587 432988 (.tip 53) (.tip 54) (.tip
  54)) (.three 57 647828 617144 401187 (.tip 55) (.three 56 661049 598103 386383 (.tip 52)
  (.tip 15) (.tip 56)) (.tip 57)) (.tip 50)) (.pair 196 (.three 50 621889 646617 425530
  (.pair 186 (.three 54 589447 669587 432988 (.tip 53) (.tip 54) (.tip 54)) (.three 54
  595086 663948 432988 (.tip 53) (.tip 50) (.tip 54))) (.three 57 647828 617144 401187 (.tip
  55) (.tip 52) (.tip 57)) (.tip 50)) (.three 55 628742 633172 413384 (.pair 198 (.three
  54 601988 657045 432988 (.tip 54) (.tip 50) (.tip 50)) (.pair 178 (.three 50 612578
  655928 425530 (.tip 54) (.tip 50) (.tip 50)) (.three 50 612578 655928 425530 (.three 54
  599760 659274 432988 (.tip 54) (.three 54 601988 657045 432988 (.tip 54) (.tip 50) (.tip
  50)) (.tip 54)) (.three 50 620660 647846 425530 (.three 50 616619 651887 425530 (.three 50
  614598 653907 425530 (.three 50 613588 654918 425530 (.tip 50) (.tip 50) (.tip 50)) (.three
  50 615609 652897 425530 (.tip 50) (.tip 50) (.tip 50)) (.tip 50)) (.three 50 618639
  649866 425530 (.tip 50) (.tip 50) (.tip 50)) (.tip 50)) (.three 55 622013 639900 413384
  (.tip 50) (.tip 55) (.tip 55)) (.tip 50)) (.tip 50)))) (.pair 190 (.three 52 654330
  610201 396225 (.tip 57) (.tip 58) (.tip 52)) (.pair 177 (.pair 176 (.three 52 651920
  612611 396225 (.tip 57) (.tip 52) (.tip 52)) (.three 52 651920 612611 396225 (.pair 178
  (.tip 57) (.three 51 634004 621502 401912 (.tip 55) (.tip 57) (.tip 57))) (.pair 178
  (.tip 52) (.three 56 661049 598103 386383 (.tip 52) (.tip 56) (.tip 56))) (.tip 52)))
  (.pair 178 (.three 57 646042 618929 401187 (.tip 57) (.tip 52) (.tip 57)) (.three 57
  646042 618929 401187 (.three 51 634004 621502 401912 (.tip 55) (.tip 57) (.tip 57)) (.three
  52 652944 611588 396225 (.tip 57) (.tip 52) (.tip 52)) (.tip 57))))) (.tip 55))))) (.pair
  97 (.pair 194 (.three 52 651193 613338 396225 (.tip 55) (.tip 52) (.tip 52)) (.pair
  177 (.pair 190 (.three 52 651193 613338 396225 (.tip 55) (.tip 52) (.tip 52)) (.three
  57 648751 616221 401187 (.pair 178 (.three 51 633364 622142 401912 (.tip 55) (.tip 57)
  (.tip 57)) (.three 51 633364 622142 401912 (.tip 55) (.tip 57) (.tip 57))) (.pair 178
  (.three 58 659299 603039 391424 (.tip 52) (.tip 15) (.tip 58)) (.three 58 659299 603039
  391424 (.tip 52) (.tip 56) (.tip 58))) (.tip 57))) (.pair 33 (.pair 156 (.pair 178
  (.three 51 634004 621502 401912 (.tip 55) (.tip 57) (.tip 57)) (.three 51 634004 621502
  401912 (.tip 55) (.three 52 651657 612874 396225 (.tip 57) (.tip 52) (.tip 52)) (.tip
  57))) (.three 51 634004 621502 401912 (.tip 55) (.tip 57) (.tip 57))) (.pair 156 (.three
  51 634004 621502 401912 (.tip 55) (.tip 57) (.tip 57)) (.pair 100 (.three 51 634004
  621502 401912 (.tip 55) (.three 52 651657 612874 396225 (.tip 57) (.tip 52) (.tip 52))
  (.tip 57)) (.three 57 646899 618073 401187 (.three 51 634004 621502 401912 (.pair 157 (.tip
  51) (.tip 51)) (.pair 157 (.tip 57) (.three 57 645184 619787 401187 (.tip 57) (.tip
  57) (.tip 57))) (.tip 57)) (.pair 157 (.three 52 653372 611160 396225 (.tip 57) (.tip
  52) (.tip 52)) (.three 52 653372 611160 396225 (.three 57 650135 614836 401187 (.tip 57)
  (.three 52 651534 612998 396225 (.tip 57) (.tip 52) (.tip 52)) (.tip 57)) (.three 58
  656431 605907 391424 (.tip 52) (.tip 58) (.tip 58)) (.tip 52))) (.tip 57))))))) (.pair 30
  (.pair 177 (.tip 55) (.pair 100 (.tip 55) (.three 57 646899 618073 401187 (.tip 57)
  (.tip 52) (.tip 57)))) (.pair 177 (.tip 58) (.pair 160 (.tip 58) (.tip 47))))))))))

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
    (v.map P45.m).sum ≤ 302 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P45.m).dot (levels n) ≤ 124999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P45.m).dot (levels n) ≤ 124999000 := by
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
  obtain ⟨F,hF,hb,hv⟩ := P45.witness hij hj
  have hl := numerical (M:=302) (E:=125) (C:=3318) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.OddSeven
