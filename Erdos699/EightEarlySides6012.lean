module

public import Erdos699.EightFirst
public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlySides6012UpperPairs
public import Erdos699.EightEarlySides6012Rows
public import Erdos699.EightEarlySides6012Pairs
public import Erdos699.EightEarlySides6012Poly89

/-!
# Exclusions from estimates for distinct positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides6012
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨6,0,1,2⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P89.m) U o r 198999000

private def base := Grid.edges ++ pairs

private theorem base_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (Grid.edges_hold hn hn14) (pairs_verified hn hn14)

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges ++ Sides6012Upper.pairs

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (holds_append (base_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)) (Sides6012Upper.pairs_verified hn hn14)

private def left : Branch :=
  (.pair 61 (.pair 40 (.pair 68 (.tip 20) (.tip 0)) (.pair 8 (.pair 4 (.pair
  35 (.tip 0) (.tip 0)) (.pair 158 (.tip 0) (.tip 0))) (.pair 35 (.pair 85
  (.tip 0) (.pair 79 (.tip 0) (.tip 0))) (.pair 82 (.pair 124 (.tip 0) (.pair
  159 (.tip 0) (.tip 0))) (.pair 79 (.tip 0) (.tip 0)))))) (.pair 12 (.pair 40
  (.pair 68 (.pair 119 (.tip 37) (.pair 6 (.tip 37) (.tip 37))) (.pair 93 (.pair
  92 (.pair 186 (.tip 37) (.three 55 588169 758105 867336 (.three 60 568718 828195 879282
  (.tip 60) (.tip 46) (.tip 35)) (.tip 55) (.tip 28))) (.pair 191 (.pair 95 (.tip
  13) (.pair 180 (.three 55 597887 758105 857618 (.three 55 591986 758105 863519 (.three 55
  589036 758105 866470 (.three 55 587561 758105 867945 (.three 35 580227 826539 868525 (.tip 35)
  (.tip 55) (.tip 35)) (.tip 55) (.tip 55)) (.tip 55) (.tip 55)) (.tip 55) (.tip
  55)) (.tip 55) (.tip 51)) (.pair 177 (.three 53 602194 816594 840454 (.pair 199 (.pair
  187 (.tip 52) (.pair 176 (.tip 52) (.tip 52))) (.pair 187 (.tip 51) (.three 51
  600268 822474 848391 (.pair 198 (.tip 0) (.tip 51)) (.tip 51) (.tip 51)))) (.tip 28)
  (.tip 51)) (.tip 51)))) (.three 55 594667 758105 860838 (.three 35 580227 828486 866577 (.three
  35 574344 832197 868750 (.pair 190 (.tip 60) (.tip 60)) (.tip 35) (.tip 35)) (.tip
  55) (.tip 35)) (.tip 55) (.three 51 597831 824911 848391 (.tip 35) (.tip 28) (.tip
  51))))) (.pair 37 (.pair 0 (.pair 183 (.pair 178 (.pair 188 (.pair 176 (.tip 51)
  (.pair 179 (.pair 201 (.three 62 607439 770689 844008 (.three 52 604794 815303 843083 (.three
  53 602908 815879 840454 (.tip 53) (.tip 52) (.tip 53)) (.tip 62) (.tip 52)) (.tip
  62) (.three 52 604794 815723 842664 (.tip 52) (.tip 52) (.tip 52))) (.three 53 602908
  815879 840454 (.tip 53) (.three 52 604794 815517 842870 (.tip 52) (.three 63 609718 773794
  841037 (.three 52 604794 815336 843051 (.tip 52) (.tip 52) (.tip 52)) (.tip 63) (.tip
  63)) (.three 63 609718 773794 841037 (.three 52 604794 815698 842689 (.tip 52) (.three 52
  604794 815607 842779 (.tip 52) (.tip 52) (.tip 52)) (.three 52 604794 815788 842598 (.tip
  52) (.tip 52) (.three 52 604794 815834 842553 (.tip 52) (.tip 52) (.three 52 604794
  815856 842530 (.tip 52) (.tip 52) (.three 52 604794 815868 842519 (.tip 52) (.tip 52)
  (.three 52 604794 815873 842513 (.tip 52) (.tip 52) (.three 52 604794 815876 842510 (.tip
  52) (.tip 52) (.tip 52)))))))) (.tip 63) (.tip 63))) (.tip 53))) (.pair 200 (.tip 0)
  (.tip 0)))) (.tip 0)) (.three 53 602908 815879 840454 (.pair 199 (.pair 176 (.tip 52)
  (.tip 52)) (.tip 51)) (.tip 51) (.tip 52))) (.pair 175 (.pair 195 (.tip 0) (.tip
  0)) (.tip 0))) (.pair 173 (.pair 157 (.tip 0) (.tip 0)) (.pair 178 (.tip 0)
  (.tip 0)))) (.pair 191 (.pair 199 (.three 52 604636 815461 843083 (.pair 176 (.tip 52)
  (.tip 52)) (.tip 62) (.tip 52)) (.three 53 601594 817193 840454 (.pair 177 (.tip 51)
  (.tip 51)) (.tip 51) (.tip 51))) (.tip 51))))) (.pair 43 (.pair 163 (.pair 162 (.tip
  0) (.tip 0)) (.tip 0)) (.pair 37 (.tip 0) (.tip 0)))) (.pair 155 (.pair 143
  (.pair 6 (.pair 119 (.tip 2) (.tip 36)) (.pair 186 (.three 60 558263 833603 884331
  (.three 66 535413 862490 887337 (.three 68 527073 877000 905597 (.pair 139 (.tip 68) (.tip
  68)) (.tip 68) (.tip 68)) (.tip 14) (.tip 48)) (.tip 37) (.tip 11)) (.pair 67
  (.pair 184 (.pair 92 (.three 55 588169 758105 867336 (.three 60 568718 832093 875384 (.three
  60 559530 836688 879979 (.pair 171 (.three 60 553404 839750 883041 (.three 60 549563 841306
  885326 (.pair 170 (.tip 60) (.tip 0)) (.tip 60) (.tip 60)) (.tip 60) (.tip 60))
  (.three 59 553616 839962 871461 (.pair 156 (.tip 59) (.tip 59)) (.tip 60) (.tip 59)))
  (.tip 60) (.three 59 554321 839257 871461 (.tip 59) (.tip 60) (.tip 35))) (.tip 46)
  (.three 35 576790 834497 864005 (.tip 35) (.tip 35) (.tip 35))) (.tip 55) (.three 51
  597831 824911 848391 (.three 35 580227 836802 858262 (.tip 35) (.tip 55) (.tip 35)) (.tip
  28) (.tip 3))) (.pair 191 (.three 55 594667 758105 860838 (.pair 95 (.tip 55) (.tip
  55)) (.tip 55) (.tip 28)) (.three 55 594667 758105 860838 (.three 35 580227 832384 862679
  (.pair 190 (.tip 35) (.three 35 571233 836882 867177 (.three 60 565538 840181 870476 (.three
  59 554321 840212 870507 (.tip 59) (.tip 60) (.tip 35)) (.tip 60) (.tip 35)) (.tip
  35) (.tip 35))) (.three 55 587001 758105 868505 (.tip 35) (.tip 55) (.tip 55)) (.pair
  190 (.tip 35) (.three 35 580227 839130 855933 (.tip 35) (.tip 35) (.tip 35)))) (.tip
  55) (.three 51 597831 824911 848391 (.pair 190 (.tip 55) (.three 35 580227 840051 855013
  (.tip 35) (.tip 35) (.tip 35))) (.tip 28) (.tip 3))))) (.three 35 580227 834254 860809
  (.three 59 554321 842082 868637 (.pair 174 (.pair 185 (.tip 60) (.three 60 550022 841306
  884868 (.three 58 545452 850161 877935 (.tip 58) (.tip 60) (.tip 58)) (.tip 60) (.tip
  60))) (.three 58 543661 851952 877935 (.pair 164 (.three 67 540228 854985 881333 (.tip 67)
  (.tip 58) (.tip 67)) (.tip 66)) (.tip 60) (.pair 164 (.tip 59) (.tip 59)))) (.tip
  60) (.pair 174 (.tip 35) (.tip 35))) (.tip 13) (.pair 174 (.three 51 597831 824911
  848391 (.tip 35) (.tip 28) (.tip 3)) (.three 51 597831 824911 848391 (.three 35 580227
  844706 850357 (.tip 35) (.tip 35) (.tip 43)) (.tip 28) (.tip 3))))) (.pair 172 (.three
  35 577674 840775 856841 (.three 59 554321 843438 867280 (.pair 164 (.three 58 545452 850161
  877935 (.pair 174 (.tip 58) (.three 67 541123 854089 881333 (.tip 67) (.tip 58) (.tip
  67))) (.tip 60) (.tip 59)) (.three 49 541641 860421 866268 (.pair 182 (.pair 181 (.tip
  66) (.tip 66)) (.pair 196 (.tip 49) (.tip 49))) (.three 58 544757 850857 877935 (.tip
  66) (.tip 60) (.tip 59)) (.tip 49))) (.tip 60) (.pair 181 (.pair 164 (.tip 35)
  (.tip 35)) (.three 49 542855 865648 859827 (.tip 49) (.tip 35) (.tip 35)))) (.three 55
  588169 758105 867336 (.tip 60) (.tip 55) (.tip 35)) (.pair 164 (.three 3 598756 843064
  845597 (.tip 35) (.tip 3) (.tip 3)) (.pair 182 (.three 3 598756 843064 845597 (.tip
  43) (.tip 3) (.tip 3)) (.three 3 598756 843064 845597 (.tip 12) (.tip 3) (.tip
  3))))) (.three 35 575709 844706 854876 (.three 49 542855 860824 864651 (.tip 48) (.tip 60)
  (.tip 5)) (.tip 37) (.tip 3)))))) (.pair 18 (.pair 67 (.pair 186 (.tip 11) (.pair
  184 (.pair 92 (.three 55 588169 758105 867336 (.three 60 568718 832093 875384 (.three 60
  559530 836688 879979 (.pair 171 (.three 60 553404 839750 883041 (.three 60 549563 841306 885326
  (.pair 170 (.tip 60) (.tip 0)) (.tip 60) (.tip 60)) (.tip 60) (.tip 60)) (.three
  59 553616 839962 871461 (.pair 156 (.tip 59) (.tip 59)) (.tip 60) (.tip 59))) (.tip
  60) (.three 59 554321 839257 871461 (.tip 59) (.tip 60) (.tip 35))) (.tip 46) (.three
  35 576790 834497 864005 (.tip 35) (.tip 35) (.tip 35))) (.tip 55) (.three 51 597831
  824911 848391 (.three 35 580227 836802 858262 (.tip 35) (.tip 55) (.tip 35)) (.tip 28)
  (.tip 3))) (.pair 191 (.three 55 594667 758105 860838 (.pair 95 (.tip 55) (.tip 55))
  (.tip 55) (.tip 28)) (.three 55 594667 758105 860838 (.three 35 580227 832384 862679 (.pair
  190 (.tip 35) (.three 35 571233 836882 867177 (.three 60 565538 840181 870476 (.three 59
  554321 840212 870507 (.tip 59) (.tip 60) (.tip 35)) (.tip 60) (.tip 35)) (.tip 35)
  (.tip 35))) (.three 55 587001 758105 868505 (.tip 35) (.tip 55) (.tip 55)) (.pair 190
  (.tip 35) (.three 35 580227 839130 855933 (.tip 35) (.tip 35) (.tip 35)))) (.tip 55)
  (.three 51 597831 824911 848391 (.pair 190 (.tip 55) (.three 35 580227 840051 855013 (.tip
  35) (.tip 35) (.tip 35))) (.tip 28) (.tip 3))))) (.three 35 580227 834254 860809 (.three
  59 554321 842082 868637 (.pair 174 (.pair 185 (.tip 60) (.three 60 550022 841306 884868
  (.three 58 545452 850161 877935 (.tip 58) (.tip 60) (.tip 58)) (.tip 60) (.tip 60)))
  (.three 58 543661 851952 877935 (.pair 164 (.three 67 540228 854985 881333 (.tip 67) (.tip
  58) (.tip 67)) (.tip 66)) (.tip 60) (.pair 164 (.tip 59) (.tip 59)))) (.tip 60)
  (.pair 174 (.tip 35) (.tip 35))) (.tip 13) (.pair 174 (.three 51 597831 824911 848391
  (.tip 35) (.tip 28) (.tip 3)) (.three 51 597831 824911 848391 (.three 35 580227 844706
  850357 (.tip 35) (.tip 35) (.tip 43)) (.tip 28) (.tip 3)))))) (.pair 193 (.pair 186
  (.tip 11) (.pair 172 (.three 35 577674 840775 856841 (.three 59 554321 843438 867280 (.pair
  164 (.three 58 545452 850161 877935 (.pair 174 (.tip 58) (.three 67 541123 854089 881333
  (.tip 67) (.tip 58) (.tip 67))) (.tip 60) (.tip 59)) (.three 49 541641 860421 866268
  (.pair 182 (.pair 181 (.tip 66) (.tip 66)) (.pair 196 (.tip 49) (.tip 49))) (.three
  58 544757 850857 877935 (.tip 66) (.tip 60) (.tip 59)) (.tip 49))) (.tip 60) (.pair
  181 (.pair 164 (.tip 35) (.tip 35)) (.three 49 542855 865648 859827 (.tip 49) (.tip
  35) (.tip 35)))) (.three 55 588169 758105 867336 (.tip 60) (.tip 55) (.tip 35)) (.pair
  164 (.three 3 598756 843064 845597 (.tip 35) (.tip 3) (.tip 3)) (.pair 182 (.three
  3 598756 843064 845597 (.tip 43) (.tip 3) (.tip 3)) (.three 3 598756 843064 845597
  (.tip 12) (.tip 3) (.tip 3))))) (.three 35 575709 844706 854876 (.three 49 542855 864004
  861470 (.tip 48) (.tip 43) (.tip 5)) (.tip 37) (.three 3 599739 843064 844615 (.tip
  5) (.tip 3) (.tip 3))))) (.three 30 540343 872399 849486 (.pair 165 (.tip 68) (.tip
  27)) (.tip 11) (.tip 39)))) (.pair 192 (.three 49 542855 869464 856010 (.pair 165 (.tip
  48) (.tip 41)) (.tip 11) (.tip 45)) (.three 34 545056 884629 843551 (.tip 40) (.tip
  11) (.tip 45))))) (.pair 18 (.pair 36 (.tip 0) (.tip 0)) (.tip 18)))))

private def right : Branch :=
  (.pair 40 (.pair 21 (.tip 29) (.tip 29)) (.pair 80 (.pair 81 (.tip 29) (.pair
  4 (.pair 168 (.tip 29) (.pair 91 (.tip 0) (.tip 0))) (.pair 91 (.pair 158
  (.tip 0) (.tip 0)) (.tip 0)))) (.pair 34 (.tip 29) (.tip 29))))

private def upperTree : Branch :=
  (.pair 61 (.pair 40 (.pair 21 (.pair 92 (.tip 29) (.tip 29)) (.tip 29)) (.pair
  80 (.pair 8 (.pair 81 (.tip 29) (.pair 4 (.pair 91 (.pair 168 (.tip 0)
  (.tip 0)) (.pair 83 (.tip 0) (.tip 29))) (.pair 91 (.pair 158 (.tip 0) (.tip
  0)) (.tip 0)))) (.pair 35 (.pair 238 (.tip 29) (.pair 79 (.pair 167 (.tip 29)
  (.pair 159 (.tip 29) (.pair 160 (.tip 29) (.tip 29)))) (.pair 167 (.pair 21 (.pair
  166 (.tip 29) (.pair 161 (.tip 29) (.tip 29))) (.tip 29)) (.pair 160 (.tip 29)
  (.pair 41 (.pair 161 (.tip 29) (.tip 29)) (.tip 29)))))) (.pair 82 (.pair 83 (.pair
  168 (.pair 239 (.pair 81 (.tip 0) (.pair 26 (.tip 0) (.tip 0))) (.tip 0))
  (.pair 124 (.tip 0) (.pair 239 (.tip 0) (.tip 0)))) (.tip 29)) (.pair 79 (.pair
  159 (.tip 29) (.tip 29)) (.pair 160 (.tip 29) (.tip 29)))))) (.pair 220 (.pair 238
  (.tip 29) (.pair 21 (.pair 166 (.tip 29) (.pair 167 (.pair 161 (.tip 29) (.tip
  29)) (.tip 29))) (.tip 29))) (.pair 34 (.pair 230 (.pair 225 (.tip 0) (.tip 0))
  (.tip 15)) (.tip 15))))) (.pair 232 (.pair 12 (.pair 40 (.pair 6 (.three 55 597887
  746860 868863 (.tip 37) (.tip 1) (.tip 1)) (.pair 95 (.pair 186 (.tip 38) (.pair
  99 (.three 65 615602 780567 834646 (.three 55 590970 758105 864535 (.pair 92 (.three 35
  579715 826825 868750 (.three 60 568718 828195 879282 (.tip 60) (.tip 46) (.tip 35)) (.tip
  46) (.tip 35)) (.three 35 580227 828486 866577 (.three 35 574344 832197 868750 (.pair 190
  (.tip 60) (.tip 60)) (.tip 35) (.tip 35)) (.tip 46) (.tip 35))) (.tip 55) (.three
  51 600132 822610 848391 (.three 55 595551 758105 859954 (.three 35 580227 834304 860759 (.tip
  35) (.tip 55) (.tip 35)) (.tip 55) (.tip 35)) (.tip 28) (.tip 3))) (.tip 13)
  (.three 57 638083 808122 804688 (.tip 7) (.tip 7) (.tip 8))) (.tip 1))) (.pair 99
  (.pair 0 (.pair 37 (.pair 93 (.three 64 620460 785578 830160 (.pair 180 (.tip 13)
  (.three 62 607812 770689 843634 (.three 53 601994 816794 840454 (.pair 187 (.tip 51) (.pair
  199 (.pair 176 (.tip 52) (.tip 52)) (.tip 51))) (.tip 28) (.tip 52)) (.tip 28)
  (.three 65 614273 780567 835975 (.tip 52) (.tip 65) (.tip 65)))) (.tip 28) (.three 54
  635736 802814 810362 (.tip 26) (.tip 26) (.tip 1))) (.pair 183 (.three 44 630934 794937
  822117 (.pair 178 (.pair 188 (.three 65 615602 780567 834646 (.pair 176 (.tip 28) (.pair
  179 (.three 63 609894 773794 840861 (.pair 201 (.three 62 607386 770689 844061 (.three 52
  604794 815303 843083 (.three 53 602908 815879 840454 (.tip 53) (.tip 52) (.tip 53)) (.tip
  62) (.tip 52)) (.tip 62) (.three 52 604794 815696 842690 (.tip 52) (.tip 62) (.tip
  52))) (.three 53 602908 815879 840454 (.tip 53) (.three 52 604794 815517 842870 (.tip 52)
  (.three 52 604794 815336 843051 (.tip 52) (.tip 63) (.tip 52)) (.three 52 604794 815698
  842689 (.tip 52) (.three 63 609718 773794 841037 (.three 52 604794 815607 842779 (.tip 52)
  (.tip 52) (.tip 52)) (.tip 63) (.tip 63)) (.three 63 609718 773794 841037 (.three 52
  604794 815788 842598 (.tip 52) (.tip 52) (.three 52 604794 815834 842553 (.tip 52) (.tip
  52) (.three 52 604794 815856 842530 (.tip 52) (.tip 52) (.three 52 604794 815868 842519
  (.tip 52) (.tip 52) (.three 52 604794 815873 842513 (.tip 52) (.tip 52) (.three 52
  604794 815876 842510 (.tip 52) (.tip 52) (.tip 52))))))) (.tip 63) (.tip 63)))) (.tip 53)))
  (.tip 62) (.three 61 612813 777687 838072 (.three 53 602908 816270 840064 (.tip 53) (.three
  53 602908 815879 840454 (.tip 53) (.tip 61) (.tip 53)) (.three 53 602908 816668 839665
  (.tip 53) (.three 61 612423 777687 838462 (.tip 53) (.tip 61) (.tip 61)) (.three 61
  612423 777687 838462 (.three 53 602908 816868 839466 (.tip 53) (.tip 53) (.tip 53)) (.tip
  61) (.tip 61)))) (.tip 61) (.tip 65))) (.pair 200 (.tip 65) (.three 65 614273 780567
  835975 (.tip 61) (.tip 65) (.tip 65))))) (.tip 28) (.three 26 623357 804372 827069 (.three
  64 619312 786726 830160 (.pair 200 (.tip 0) (.tip 0)) (.tip 64) (.tip 64)) (.tip
  26) (.tip 26))) (.pair 200 (.three 44 625203 800007 822778 (.pair 175 (.three 26 623158
  804372 827268 (.three 64 620460 786726 829012 (.tip 64) (.tip 64) (.tip 0)) (.tip 26)
  (.tip 26)) (.tip 26)) (.tip 44) (.tip 44)) (.tip 26))) (.three 65 615602 780567 834646
  (.three 52 604794 815603 842783 (.pair 199 (.pair 176 (.tip 52) (.tip 52)) (.tip 51))
  (.tip 28) (.pair 199 (.tip 52) (.tip 52))) (.tip 28) (.tip 7))) (.three 65 615602
  780179 835034 (.tip 28) (.tip 1) (.three 64 620460 786726 829012 (.tip 64) (.tip 1)
  (.tip 1))) (.pair 178 (.three 54 635736 804063 809113 (.three 56 629410 799292 815124 (.tip
  44) (.tip 44) (.tip 54)) (.three 56 630370 798332 815124 (.tip 44) (.tip 1) (.tip
  1)) (.pair 200 (.three 57 638083 809072 803738 (.tip 57) (.tip 1) (.tip 1)) (.tip
  1))) (.three 57 638083 806712 806098 (.tip 26) (.tip 26) (.tip 1)))) (.pair 178 (.pair
  194 (.pair 189 (.three 56 630370 799292 814164 (.tip 44) (.three 44 630934 797699 819355
  (.tip 44) (.tip 1) (.tip 1)) (.three 54 635736 803250 809925 (.tip 54) (.three 54
  635736 802806 810369 (.tip 54) (.tip 1) (.tip 1)) (.three 54 635736 805370 807806 (.tip
  54) (.tip 1) (.three 57 638083 806712 806098 (.tip 57) (.tip 1) (.tip 1))))) (.pair
  195 (.pair 173 (.tip 1) (.tip 1)) (.three 54 635736 804890 808285 (.tip 54) (.three
  54 635736 803591 809585 (.tip 54) (.tip 1) (.tip 1)) (.three 54 635736 806096 807079
  (.tip 54) (.three 54 635736 805493 807682 (.tip 54) (.tip 1) (.tip 1)) (.three 57
  638083 806712 806098 (.tip 57) (.tip 1) (.tip 1)))))) (.three 54 635736 804647 808528 (.pair
  175 (.tip 26) (.tip 26)) (.three 56 630370 798578 814879 (.tip 44) (.tip 1) (.tip
  1)) (.pair 200 (.pair 175 (.three 57 638083 808896 803915 (.tip 57) (.tip 1) (.three
  50 641023 812262 799815 (.tip 50) (.tip 1) (.tip 1))) (.three 57 638083 809072 803738
  (.tip 57) (.tip 1) (.tip 1))) (.tip 1)))) (.three 57 638083 807237 805573 (.tip 26)
  (.tip 1) (.tip 1))))) (.three 44 630934 794276 822778 (.pair 191 (.pair 180 (.three 62
  606480 770689 844966 (.three 55 596283 758105 859223 (.three 55 591184 758105 864321 (.three 55
  588635 758105 866871 (.three 55 587360 758105 868145 (.three 35 580227 826539 868525 (.tip 35)
  (.tip 55) (.tip 35)) (.tip 55) (.tip 55)) (.tip 55) (.tip 55)) (.tip 55) (.tip
  55)) (.tip 55) (.tip 51)) (.tip 55) (.tip 0)) (.three 61 613080 777687 837805 (.pair
  199 (.pair 93 (.three 62 606397 770689 845049 (.pair 187 (.tip 51) (.three 53 602180
  816608 840454 (.pair 176 (.tip 52) (.tip 52)) (.tip 52) (.tip 52))) (.tip 62) (.tip
  52)) (.three 62 607367 770689 844079 (.three 53 602665 816123 840454 (.pair 176 (.tip 52)
  (.tip 52)) (.tip 62) (.tip 52)) (.tip 62) (.tip 52))) (.three 53 602217 816571 840454
  (.pair 177 (.pair 187 (.tip 51) (.three 51 600280 822463 848391 (.pair 198 (.tip 0)
  (.tip 51)) (.tip 51) (.tip 51))) (.tip 51)) (.tip 28) (.tip 51))) (.tip 28) (.pair
  199 (.tip 7) (.tip 7)))) (.three 62 606480 770689 844966 (.three 55 596283 758105 859223
  (.three 35 580227 831862 863202 (.tip 35) (.tip 55) (.tip 35)) (.tip 55) (.tip 51))
  (.tip 55) (.tip 3))) (.three 62 607812 769590 844734 (.tip 55) (.tip 55) (.tip 1))
  (.pair 191 (.three 57 638083 808733 804077 (.tip 26) (.tip 26) (.tip 1)) (.tip 0))))
  (.pair 37 (.pair 238 (.pair 195 (.pair 157 (.pair 189 (.three 56 630370 798527 814929
  (.tip 56) (.tip 1) (.tip 1)) (.pair 202 (.pair 173 (.tip 1) (.tip 1)) (.pair
  173 (.tip 1) (.tip 1)))) (.pair 197 (.tip 1) (.tip 1))) (.pair 178 (.pair 194
  (.pair 189 (.three 54 635736 802806 810369 (.tip 54) (.three 56 630370 799292 814164 (.tip
  56) (.tip 1) (.tip 1)) (.three 54 635736 805148 808028 (.tip 54) (.tip 1) (.three
  54 635736 806096 807079 (.tip 54) (.tip 1) (.tip 1)))) (.three 54 635736 804890 808285
  (.tip 54) (.three 54 635736 803591 809585 (.tip 54) (.tip 1) (.tip 1)) (.three 54
  635736 806096 807079 (.tip 54) (.three 54 635736 805493 807682 (.tip 54) (.tip 1) (.tip
  1)) (.three 57 638083 806712 806098 (.tip 57) (.tip 1) (.tip 1))))) (.three 54 635736
  806096 807079 (.pair 200 (.tip 54) (.tip 54)) (.three 56 630370 799292 814164 (.tip 56)
  (.tip 1) (.three 54 635736 802806 810369 (.tip 54) (.tip 1) (.tip 1))) (.pair 175
  (.three 57 638083 809072 803738 (.tip 57) (.tip 1) (.three 50 641023 812262 799815 (.tip
  50) (.tip 1) (.tip 1))) (.three 50 641023 812262 799815 (.tip 57) (.tip 1) (.tip
  1))))) (.three 57 638083 808940 803871 (.tip 54) (.tip 1) (.tip 1)))) (.pair 173 (.tip
  1) (.tip 1))) (.pair 191 (.three 50 641023 812262 799815 (.tip 54) (.tip 1) (.tip
  1)) (.tip 8)))) (.pair 0 (.tip 1) (.tip 1))))) (.pair 43 (.pair 163 (.pair 238
  (.tip 1) (.pair 162 (.pair 169 (.tip 0) (.tip 1)) (.tip 1))) (.tip 1)) (.pair
  99 (.pair 37 (.pair 173 (.tip 1) (.tip 1)) (.tip 8)) (.tip 1)))) (.pair 155
  (.pair 143 (.pair 6 (.three 55 586642 758105 868863 (.pair 119 (.tip 2) (.tip 36))
  (.tip 1) (.tip 1)) (.pair 99 (.pair 186 (.three 55 597774 758105 857732 (.three 60
  550816 838382 886998 (.three 49 533769 868293 866268 (.three 68 526251 877822 905597 (.pair 139
  (.tip 68) (.tip 68)) (.tip 68) (.tip 68)) (.tip 66) (.tip 5)) (.tip 37) (.tip
  12)) (.tip 55) (.tip 0)) (.pair 67 (.three 64 619312 786726 830160 (.pair 184 (.pair
  92 (.three 55 592825 758105 862680 (.three 35 576745 829796 868750 (.three 60 564881 834012
  877303 (.three 60 556972 837967 881258 (.pair 171 (.three 60 551699 840603 883894 (.three 60
  548711 841306 886179 (.pair 170 (.tip 60) (.tip 0)) (.tip 60) (.tip 60)) (.tip 60)
  (.tip 60)) (.three 59 552337 841241 871461 (.pair 156 (.tip 59) (.tip 59)) (.tip 60)
  (.tip 59))) (.tip 60) (.three 59 554321 839257 871461 (.tip 59) (.tip 60) (.tip 59)))
  (.tip 60) (.three 35 568705 837836 868750 (.tip 60) (.tip 35) (.tip 35))) (.tip 46)
  (.tip 35)) (.tip 55) (.three 52 600347 819750 843083 (.tip 35) (.tip 28) (.tip 3)))
  (.pair 191 (.three 55 597887 758105 857618 (.pair 95 (.tip 55) (.tip 55)) (.tip 55)
  (.tip 28)) (.three 51 598089 824653 848391 (.three 35 580227 832384 862679 (.pair 190 (.tip
  35) (.three 35 571233 836882 867177 (.three 60 565538 840181 870476 (.three 59 554321 840212
  870507 (.tip 59) (.tip 60) (.tip 35)) (.tip 60) (.tip 35)) (.tip 35) (.tip 35)))
  (.three 55 588712 758105 866794 (.tip 35) (.tip 55) (.tip 55)) (.pair 190 (.tip 55)
  (.three 35 580227 839130 855933 (.tip 35) (.tip 35) (.tip 35)))) (.tip 13) (.tip 3))))
  (.three 35 580227 834254 860809 (.three 59 554321 842082 868637 (.pair 174 (.pair 185 (.tip
  60) (.three 60 550022 841306 884868 (.three 58 545452 850161 877935 (.tip 58) (.tip 60)
  (.tip 58)) (.tip 60) (.tip 60))) (.three 58 543661 851952 877935 (.pair 164 (.three 67
  540228 854985 881333 (.tip 67) (.tip 58) (.tip 67)) (.tip 66)) (.tip 60) (.pair 164
  (.tip 59) (.tip 59)))) (.tip 60) (.pair 174 (.tip 35) (.tip 35))) (.tip 13) (.three
  52 600967 819750 842464 (.pair 174 (.tip 35) (.three 35 580227 844706 850357 (.tip 35)
  (.tip 35) (.tip 51))) (.tip 28) (.tip 3)))) (.tip 13) (.pair 184 (.three 50 641023
  812800 799277 (.pair 191 (.tip 7) (.tip 7)) (.tip 7) (.tip 16)) (.three 50 641023
  812800 799277 (.tip 7) (.tip 7) (.tip 16)))) (.three 64 619312 786726 830160 (.pair 172
  (.three 35 580227 839499 855565 (.three 59 554321 843438 867280 (.pair 164 (.three 58 545452
  850161 877935 (.pair 174 (.tip 58) (.three 67 541123 854089 881333 (.tip 67) (.tip 58)
  (.tip 67))) (.tip 60) (.tip 59)) (.three 49 541641 860421 866268 (.pair 182 (.pair 181
  (.tip 66) (.tip 66)) (.pair 196 (.tip 49) (.tip 49))) (.three 58 544757 850857 877935
  (.tip 66) (.tip 60) (.tip 59)) (.tip 49))) (.tip 60) (.pair 181 (.three 35 571766
  844706 858819 (.pair 164 (.tip 35) (.tip 35)) (.tip 35) (.tip 35)) (.three 35 571766
  844706 858819 (.tip 49) (.tip 35) (.tip 35)))) (.three 55 592825 758105 862680 (.tip 60)
  (.tip 55) (.tip 28)) (.pair 164 (.tip 3) (.three 53 602898 817193 839151 (.pair 182
  (.three 43 594711 862088 850326 (.tip 43) (.tip 43) (.tip 51)) (.tip 12)) (.tip 28)
  (.tip 3)))) (.three 35 580227 844706 850357 (.three 49 542855 860824 864651 (.tip 48) (.tip
  43) (.tip 5)) (.tip 13) (.tip 3))) (.tip 13) (.pair 196 (.three 50 641023 812800
  799277 (.pair 164 (.tip 7) (.tip 7)) (.tip 7) (.tip 16)) (.three 50 641023 812800
  799277 (.tip 7) (.tip 7) (.tip 16)))))) (.tip 1))) (.pair 99 (.pair 18 (.pair 67
  (.three 63 610073 773794 840682 (.pair 186 (.tip 11) (.pair 184 (.pair 92 (.three 55
  588206 758105 867300 (.three 60 568718 832093 875384 (.three 60 559530 836688 879979 (.pair 171
  (.three 60 553404 839750 883041 (.three 60 549563 841306 885326 (.pair 170 (.tip 60) (.tip
  0)) (.tip 60) (.tip 60)) (.tip 60) (.tip 60)) (.three 59 553616 839962 871461 (.pair
  156 (.tip 59) (.tip 59)) (.tip 60) (.tip 59))) (.tip 60) (.three 59 554321 839257
  871461 (.tip 59) (.tip 60) (.tip 35))) (.tip 46) (.three 35 576814 834484 863992 (.tip
  35) (.tip 35) (.tip 35))) (.tip 55) (.three 51 597831 824911 848391 (.three 35 580227
  836820 858244 (.tip 35) (.tip 55) (.tip 35)) (.tip 28) (.tip 3))) (.pair 191 (.three
  55 594704 758105 860802 (.pair 95 (.tip 55) (.tip 55)) (.tip 55) (.tip 28)) (.three
  55 594704 758105 860802 (.three 35 580227 832384 862679 (.pair 190 (.tip 35) (.three 35
  571233 836882 867177 (.three 60 565538 840181 870476 (.three 59 554321 840212 870507 (.tip 59)
  (.tip 60) (.tip 35)) (.tip 60) (.tip 35)) (.tip 35) (.tip 35))) (.three 55 587019
  758105 868486 (.tip 35) (.tip 55) (.tip 55)) (.pair 190 (.tip 35) (.three 35 580227
  839130 855933 (.tip 35) (.tip 35) (.tip 35)))) (.tip 55) (.three 51 597831 824911 848391
  (.pair 190 (.tip 55) (.three 35 580227 840069 854995 (.tip 35) (.tip 35) (.tip 35)))
  (.tip 28) (.tip 3))))) (.three 35 580227 834254 860809 (.three 59 554321 842082 868637 (.pair
  174 (.pair 185 (.tip 60) (.three 60 550022 841306 884868 (.three 58 545452 850161 877935
  (.tip 58) (.tip 60) (.tip 58)) (.tip 60) (.tip 60))) (.three 58 543661 851952 877935
  (.pair 164 (.three 67 540228 854985 881333 (.tip 67) (.tip 58) (.tip 67)) (.tip 66))
  (.tip 60) (.pair 164 (.tip 59) (.tip 59)))) (.tip 60) (.pair 174 (.tip 35) (.tip
  35))) (.tip 13) (.pair 174 (.three 51 597831 824911 848391 (.tip 35) (.tip 28) (.tip
  3)) (.three 51 597831 824911 848391 (.three 35 580227 844706 850357 (.tip 35) (.tip 35)
  (.tip 43)) (.tip 28) (.tip 3)))))) (.tip 38) (.pair 184 (.three 57 638083 809002 803808
  (.pair 191 (.tip 0) (.three 26 623914 804372 826513 (.tip 3) (.tip 26) (.tip 26)))
  (.tip 7) (.tip 16)) (.three 57 638083 809072 803738 (.three 3 620565 843064 823788 (.tip
  3) (.tip 0) (.tip 26)) (.tip 7) (.tip 16)))) (.pair 193 (.three 52 604794 819750
  838636 (.pair 186 (.tip 11) (.pair 172 (.three 35 574204 842511 858577 (.pair 164 (.three
  59 554321 839985 870734 (.three 58 545452 850161 877935 (.pair 174 (.tip 58) (.three 67
  541123 854089 881333 (.tip 67) (.tip 58) (.tip 67))) (.tip 60) (.tip 59)) (.tip 60)
  (.tip 35)) (.three 59 553319 843438 868282 (.pair 182 (.three 58 542616 852997 877935 (.pair
  181 (.tip 66) (.tip 66)) (.tip 60) (.tip 49)) (.three 49 541140 860922 866268 (.pair
  196 (.tip 49) (.tip 49)) (.tip 66) (.tip 49))) (.tip 60) (.pair 182 (.tip 35)
  (.tip 35)))) (.three 55 586642 758105 868863 (.tip 60) (.tip 55) (.tip 35)) (.pair 164
  (.three 35 580227 844706 850357 (.tip 35) (.tip 35) (.tip 51)) (.pair 182 (.three 35
  580227 844706 850357 (.tip 35) (.tip 35) (.tip 51)) (.three 43 594711 863469 848945 (.tip
  43) (.tip 43) (.tip 51))))) (.three 35 573106 844706 857479 (.three 49 542855 864004 861470
  (.tip 48) (.tip 60) (.tip 5)) (.tip 43) (.three 30 540343 876981 844904 (.tip 34)
  (.tip 11) (.tip 3))))) (.three 28 617019 768679 855648 (.tip 46) (.tip 38) (.tip 0))
  (.pair 172 (.three 50 640485 812800 799815 (.pair 181 (.three 44 625203 800007 822778 (.tip
  3) (.tip 7) (.tip 7)) (.tip 7)) (.tip 7) (.tip 16)) (.three 50 640485 812800
  799815 (.tip 7) (.tip 7) (.tip 16)))) (.three 3 606872 843064 837481 (.three 30 540343
  872399 849486 (.pair 165 (.tip 68) (.tip 27)) (.tip 11) (.tip 39)) (.tip 38) (.pair
  69 (.tip 39) (.tip 0))))) (.pair 69 (.pair 192 (.three 35 580227 844706 850357 (.three
  30 536170 876573 849486 (.pair 165 (.tip 68) (.tip 41)) (.tip 11) (.tip 39)) (.tip
  38) (.three 39 547443 894583 819664 (.tip 39) (.tip 0) (.tip 39))) (.three 5 549046
  891105 842406 (.tip 40) (.tip 38) (.tip 45))) (.three 53 602908 817193 839140 (.tip 11)
  (.tip 38) (.tip 0)))) (.tip 1))) (.pair 18 (.pair 36 (.tip 1) (.tip 1)) (.pair
  99 (.pair 129 (.tip 16) (.tip 16)) (.tip 1))))) (.pair 220 (.pair 40 (.pair 92
  (.pair 6 (.tip 29) (.tip 29)) (.pair 0 (.tip 29) (.tip 29))) (.pair 238 (.tip
  29) (.pair 21 (.pair 169 (.tip 29) (.tip 29)) (.tip 29)))) (.pair 34 (.pair 223
  (.tip 0) (.tip 15)) (.tip 15)))))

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

private theorem info : ∀ v ∈ excluded,
    (v.map P89.m).sum ≤ 488 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P89.m).dot (levels n) ≤ 198999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P89.m).dot (levels n) ≤ 198999000 := by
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
  have hsmall := info _ h
  have hr := rows_hold (large hij hj hbad) (by omega)
  have hu := upper (large hij hj hbad) (by omega) h hr
  obtain ⟨F,hF,hb,hv⟩ := P89.witness hij hj
  have hl := numerical (M:=488) (E:=199) (C:=5801) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.Sides6012
