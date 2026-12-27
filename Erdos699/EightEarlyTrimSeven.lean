module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlyTrimSevenRows
public import Erdos699.EightEarlyTrimSevenPairs
public import Erdos699.EightEarlyTrimSevenPoly118

/-!
# Exclusions from an arithmetic progression of three positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.TrimSeven
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨0,5,2,1⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P118.m) U o r 265999000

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
  (.pair 40 (.pair 68 (.pair 155 (.pair 119 (.pair 143 (.three 37 554932 830272 932330
  (.tip 48) (.tip 37) (.tip 37)) (.tip 40)) (.pair 142 (.pair 6 (.three 48 896622
  377499 247786 (.tip 11) (.tip 36) (.tip 48)) (.three 50 866500 420544 299444 (.tip 50)
  (.tip 14) (.tip 50))) (.three 39 546955 895071 819664 (.tip 50) (.three 50 851496 435548
  299444 (.tip 50) (.tip 11) (.tip 50)) (.tip 39)))) (.tip 18)) (.pair 67 (.pair 93
  (.three 50 823518 463526 299444 (.tip 49) (.tip 50) (.tip 50)) (.three 49 733942 509262
  334927 (.tip 55) (.tip 50) (.tip 49))) (.pair 155 (.pair 18 (.three 50 837092 449953
  299444 (.tip 49) (.tip 50) (.tip 50)) (.three 34 545056 884629 843551 (.tip 50) (.tip
  50) (.tip 45))) (.tip 18)))) (.pair 61 (.pair 35 (.three 58 582610 615124 401573 (.tip
  51) (.tip 49) (.tip 49)) (.pair 4 (.pair 89 (.three 51 558261 647421 418243 (.tip
  0) (.tip 51) (.tip 51)) (.three 51 558261 647421 418243 (.tip 0) (.tip 51) (.tip
  51))) (.pair 8 (.three 51 558261 647421 418243 (.tip 0) (.tip 51) (.tip 51)) (.tip
  51)))) (.pair 37 (.three 56 615965 585884 387095 (.tip 51) (.tip 49) (.tip 49)) (.tip
  49))))

private def right : Branch :=
  (.pair 40 (.pair 21 (.pair 94 (.pair 68 (.tip 50) (.three 49 752208 490996 334927
  (.tip 49) (.tip 50) (.tip 50))) (.three 49 750673 492532 334927 (.tip 49) (.tip 50)
  (.tip 50))) (.pair 101 (.pair 159 (.three 52 629995 559092 363187 (.tip 56) (.three 53
  653233 542797 357339 (.tip 53) (.tip 29) (.tip 53)) (.tip 53)) (.three 56 618599 583250
  387095 (.pair 156 (.tip 56) (.three 58 589469 608264 401573 (.tip 58) (.tip 56) (.tip
  56))) (.pair 156 (.tip 55) (.three 57 633772 555361 358771 (.tip 55) (.tip 53) (.tip
  53))) (.tip 55))) (.pair 97 (.pair 159 (.three 54 623766 578532 373982 (.tip 56) (.tip
  55) (.tip 55)) (.pair 156 (.three 56 618599 583250 387095 (.tip 56) (.tip 55) (.tip
  55)) (.pair 164 (.three 56 618599 583250 387095 (.three 58 589469 608264 401573 (.tip 58)
  (.tip 56) (.tip 56)) (.three 57 633772 555361 358771 (.tip 55) (.tip 53) (.tip 53))
  (.tip 55)) (.three 52 626889 562198 363187 (.pair 165 (.three 56 612871 588978 387095 (.three
  56 605862 595987 387095 (.pair 157 (.tip 56) (.tip 56)) (.tip 56) (.tip 56)) (.pair
  157 (.three 56 619880 581969 387095 (.tip 56) (.tip 55) (.tip 56)) (.three 56 619880
  581969 387095 (.tip 56) (.three 54 623609 578689 373982 (.three 55 622366 580481 374998 (.tip
  56) (.tip 55) (.tip 55)) (.tip 54) (.tip 55)) (.tip 56))) (.tip 56)) (.pair 157
  (.tip 0) (.pair 166 (.tip 0) (.tip 0)))) (.pair 160 (.three 53 647147 548884 357339
  (.tip 53) (.tip 53) (.tip 53)) (.pair 157 (.three 57 636126 553007 358771 (.tip 52)
  (.tip 53) (.tip 53)) (.pair 161 (.three 57 636126 553007 358771 (.tip 52) (.tip 53)
  (.tip 53)) (.three 57 634180 554953 358771 (.tip 52) (.tip 57) (.tip 57))))) (.tip 53)))))
  (.pair 167 (.pair 159 (.tip 55) (.pair 165 (.three 56 618599 583250 387095 (.pair 164
  (.tip 56) (.tip 56)) (.three 57 633772 555361 358771 (.tip 55) (.tip 53) (.tip 53))
  (.tip 55)) (.pair 160 (.tip 53) (.tip 55)))) (.pair 162 (.pair 159 (.tip 0) (.tip
  0)) (.pair 158 (.tip 0) (.tip 47))))))) (.pair 80 (.pair 35 (.three 58 582610 615124
  401573 (.tip 51) (.tip 49) (.tip 49)) (.pair 91 (.pair 4 (.three 51 558261 647421
  418243 (.tip 0) (.tip 51) (.tip 51)) (.pair 107 (.pair 8 (.three 51 558261 647421
  418243 (.tip 0) (.tip 51) (.tip 51)) (.tip 51)) (.three 51 558261 647421 418243 (.tip
  0) (.tip 51) (.tip 51)))) (.pair 83 (.three 51 558261 647421 418243 (.pair 114 (.tip
  0) (.tip 0)) (.tip 51) (.tip 51)) (.three 51 558261 647421 418243 (.tip 0) (.tip
  51) (.tip 51))))) (.pair 21 (.three 56 606863 594986 387095 (.tip 51) (.tip 49) (.tip
  49)) (.pair 34 (.pair 50 (.three 58 576116 621617 401573 (.tip 51) (.tip 55) (.tip
  55)) (.three 58 589469 608264 401573 (.pair 54 (.tip 51) (.pair 163 (.tip 51) (.tip
  51))) (.three 57 636126 553007 358771 (.tip 56) (.pair 159 (.tip 29) (.tip 53)) (.tip
  53)) (.tip 55))) (.pair 101 (.pair 159 (.three 52 626889 562198 363187 (.tip 56) (.three
  53 653233 542797 357339 (.tip 53) (.tip 29) (.tip 53)) (.tip 53)) (.three 56 611180
  590670 387095 (.pair 156 (.tip 51) (.three 58 584481 613252 401573 (.tip 51) (.tip 56)
  (.tip 58))) (.pair 156 (.tip 55) (.three 52 629439 559648 363187 (.tip 56) (.tip 53)
  (.tip 53))) (.tip 55))) (.pair 167 (.pair 164 (.three 56 616122 585727 387095 (.pair 156
  (.tip 51) (.three 58 586952 610781 401573 (.tip 51) (.tip 56) (.tip 56))) (.pair 159
  (.tip 55) (.pair 156 (.tip 55) (.three 57 633772 555361 358771 (.tip 55) (.tip 53)
  (.tip 53)))) (.tip 55)) (.pair 159 (.three 52 628219 560869 363187 (.tip 56) (.tip 53)
  (.tip 53)) (.pair 156 (.three 52 626889 562198 363187 (.tip 56) (.tip 53) (.tip 53))
  (.pair 97 (.three 52 626889 562198 363187 (.pair 165 (.three 56 612871 588978 387095 (.three
  56 605862 595987 387095 (.pair 157 (.tip 56) (.tip 56)) (.tip 56) (.tip 56)) (.pair
  157 (.three 56 619880 581969 387095 (.tip 56) (.tip 55) (.tip 56)) (.three 56 619880
  581969 387095 (.tip 56) (.three 54 623609 578689 373982 (.three 55 622366 580481 374998 (.tip
  56) (.tip 55) (.tip 55)) (.tip 54) (.tip 55)) (.tip 56))) (.tip 56)) (.pair 157
  (.tip 0) (.pair 166 (.tip 0) (.tip 0)))) (.pair 160 (.three 53 647147 548884 357339
  (.tip 53) (.tip 53) (.tip 53)) (.pair 157 (.three 57 636126 553007 358771 (.tip 52)
  (.tip 53) (.tip 53)) (.pair 161 (.three 57 636126 553007 358771 (.tip 52) (.tip 53)
  (.tip 53)) (.three 57 634180 554953 358771 (.tip 52) (.tip 57) (.tip 57))))) (.tip 53))
  (.pair 160 (.three 52 626889 562198 363187 (.tip 56) (.tip 53) (.tip 53)) (.pair 165
  (.three 55 623085 579762 374998 (.tip 56) (.tip 55) (.tip 55)) (.tip 55))))))) (.pair 97
  (.pair 159 (.tip 0) (.pair 156 (.tip 0) (.pair 160 (.tip 0) (.tip 0)))) (.pair
  162 (.pair 159 (.tip 0) (.tip 0)) (.pair 158 (.tip 0) (.tip 47))))))))))

private def upperTree : Branch :=
  (.pair 40 (.pair 185 (.pair 94 (.pair 68 (.pair 155 (.pair 119 (.pair 143 (.three
  46 559127 814362 903977 (.tip 48) (.three 48 914252 359869 247786 (.tip 48) (.tip 2)
  (.tip 48)) (.tip 11)) (.tip 40)) (.pair 142 (.pair 6 (.three 46 566894 816580 893992
  (.tip 48) (.three 48 896622 377499 247786 (.tip 50) (.tip 36) (.tip 48)) (.tip 11))
  (.three 50 866500 420544 299444 (.tip 50) (.tip 36) (.tip 50))) (.pair 18 (.three 50
  851496 435548 299444 (.tip 50) (.tip 6) (.tip 50)) (.three 5 549046 891105 842406 (.tip
  50) (.tip 50) (.tip 45))))) (.tip 18)) (.pair 67 (.pair 93 (.pair 92 (.three 50
  831231 455813 299444 (.tip 49) (.tip 50) (.tip 50)) (.three 49 752208 490996 334927 (.tip
  49) (.tip 50) (.tip 50))) (.three 49 733942 509262 334927 (.tip 55) (.tip 50) (.tip
  49))) (.pair 155 (.pair 18 (.three 50 837092 449953 299444 (.three 49 752208 490996 334927
  (.tip 49) (.tip 39) (.tip 49)) (.three 25 543476 872064 854007 (.tip 50) (.tip 50)
  (.tip 50)) (.tip 50)) (.three 5 549046 891105 842406 (.tip 50) (.tip 50) (.tip 45)))
  (.tip 18)))) (.pair 99 (.pair 67 (.pair 0 (.three 49 752208 490996 334927 (.tip 49)
  (.three 26 623158 804372 827268 (.tip 50) (.tip 50) (.pair 109 (.tip 0) (.tip 0)))
  (.tip 50)) (.pair 37 (.three 49 724753 518451 334927 (.tip 55) (.tip 49) (.tip 49))
  (.three 49 747611 495594 334927 (.tip 49) (.pair 109 (.tip 49) (.tip 16)) (.tip 49))))
  (.pair 155 (.pair 69 (.pair 18 (.three 50 824707 462338 299444 (.three 49 752208 490996
  334927 (.tip 49) (.tip 39) (.tip 49)) (.three 3 603106 843064 841247 (.tip 50) (.tip
  50) (.tip 39)) (.tip 50)) (.three 39 547443 894583 819664 (.tip 50) (.tip 50) (.tip
  39))) (.three 50 824707 462338 299444 (.pair 109 (.three 49 752208 490996 334927 (.tip 49)
  (.three 0 646729 820035 812467 (.tip 0) (.tip 0) (.tip 17)) (.tip 49)) (.three 49
  752208 490996 334927 (.tip 49) (.tip 16) (.tip 49))) (.three 26 623158 804372 827268 (.tip
  50) (.tip 50) (.tip 0)) (.tip 50))) (.tip 16))) (.pair 21 (.pair 0 (.three 49
  752208 490996 334927 (.tip 49) (.pair 197 (.three 50 839651 447394 299444 (.tip 1) (.tip
  50) (.tip 50)) (.three 50 839651 447394 299444 (.tip 50) (.tip 50) (.tip 50))) (.tip
  50)) (.three 49 724753 518451 334927 (.three 53 647836 548195 357339 (.tip 1) (.tip 1)
  (.tip 53)) (.pair 197 (.tip 49) (.tip 49)) (.tip 49))) (.tip 1)))) (.pair 197 (.pair
  67 (.tip 1) (.tip 1)) (.pair 97 (.pair 196 (.three 52 626889 562198 363187 (.tip
  56) (.tip 53) (.tip 53)) (.pair 179 (.three 52 626889 562198 363187 (.three 56 602643
  599206 387095 (.tip 58) (.tip 56) (.tip 56)) (.pair 192 (.tip 53) (.pair 180 (.three
  53 653157 542874 357339 (.tip 53) (.tip 15) (.tip 53)) (.three 53 653157 542874 357339
  (.tip 53) (.pair 174 (.tip 53) (.tip 53)) (.tip 53)))) (.tip 53)) (.pair 33 (.pair
  156 (.three 56 618511 583338 387095 (.pair 180 (.tip 56) (.three 58 589469 608264 401573
  (.tip 58) (.tip 56) (.tip 56))) (.pair 180 (.three 57 633772 555361 358771 (.tip 55)
  (.tip 53) (.tip 53)) (.three 57 633772 555361 358771 (.tip 55) (.tip 53) (.tip 53)))
  (.tip 55)) (.three 56 618511 583338 387095 (.tip 56) (.tip 55) (.tip 55))) (.pair 156
  (.three 56 618511 583338 387095 (.tip 56) (.tip 55) (.tip 55)) (.pair 164 (.three 56
  618511 583338 387095 (.three 58 589469 608264 401573 (.tip 58) (.tip 56) (.tip 56)) (.three
  57 633772 555361 358771 (.tip 55) (.tip 53) (.tip 53)) (.tip 55)) (.three 52 626889
  562198 363187 (.pair 165 (.three 56 612871 588978 387095 (.three 56 605862 595987 387095 (.pair
  157 (.tip 56) (.tip 56)) (.tip 56) (.tip 56)) (.pair 157 (.three 56 619880 581969
  387095 (.tip 56) (.tip 55) (.tip 56)) (.three 56 619880 581969 387095 (.tip 56) (.three
  54 623609 578689 373982 (.three 55 622366 580481 374998 (.tip 56) (.tip 55) (.tip 55))
  (.tip 54) (.tip 55)) (.tip 56))) (.tip 56)) (.pair 157 (.tip 0) (.pair 166 (.tip
  0) (.tip 0)))) (.pair 160 (.three 53 647059 548972 357339 (.tip 53) (.tip 53) (.tip
  53)) (.pair 157 (.three 57 636126 553007 358771 (.tip 52) (.tip 53) (.tip 53)) (.pair
  161 (.three 57 636126 553007 358771 (.tip 52) (.tip 53) (.tip 53)) (.three 57 634180
  554953 358771 (.tip 52) (.tip 57) (.tip 57))))) (.tip 53))))))) (.pair 179 (.three 52 626889
  562198 363187 (.tip 56) (.tip 53) (.tip 53)) (.pair 167 (.pair 165 (.three 56 618511
  583338 387095 (.pair 164 (.tip 56) (.tip 56)) (.three 57 633772 555361 358771 (.tip 55)
  (.tip 53) (.tip 53)) (.tip 55)) (.pair 160 (.tip 53) (.tip 55))) (.pair 162 (.tip
  0) (.pair 158 (.tip 0) (.tip 47)))))))) (.pair 80 (.pair 37 (.pair 41 (.pair 35
  (.three 58 582610 615124 401573 (.tip 51) (.three 53 653233 542797 357339 (.tip 55) (.tip
  49) (.tip 49)) (.tip 49)) (.pair 91 (.pair 4 (.pair 82 (.three 51 558261 647421
  418243 (.tip 0) (.tip 51) (.tip 51)) (.three 51 558261 647421 418243 (.tip 0) (.tip
  51) (.tip 51))) (.pair 8 (.pair 107 (.three 51 558261 647421 418243 (.tip 0) (.tip
  51) (.tip 51)) (.three 51 558261 647421 418243 (.tip 0) (.tip 51) (.tip 51))) (.pair
  82 (.tip 51) (.tip 51)))) (.pair 83 (.three 51 558261 647421 418243 (.pair 82 (.pair
  114 (.pair 124 (.tip 0) (.tip 0)) (.pair 26 (.tip 0) (.tip 0))) (.tip 0))
  (.tip 51) (.tip 51)) (.three 51 558261 647421 418243 (.tip 0) (.tip 51) (.tip 51)))))
  (.pair 99 (.three 56 613964 587885 387095 (.tip 51) (.tip 49) (.tip 49)) (.three 56
  613964 587885 387095 (.three 51 558261 647421 418243 (.tip 1) (.tip 51) (.tip 51)) (.pair
  21 (.three 53 653233 542797 357339 (.tip 1) (.tip 49) (.tip 49)) (.tip 1)) (.tip
  49)))) (.pair 99 (.pair 18 (.pair 67 (.tip 49) (.tip 49)) (.tip 16)) (.tip 49)))
  (.pair 197 (.pair 12 (.pair 43 (.three 56 606863 594986 387095 (.tip 51) (.three 53
  653233 542797 357339 (.tip 1) (.tip 49) (.tip 49)) (.tip 49)) (.pair 99 (.three 53
  653233 542797 357339 (.tip 55) (.tip 49) (.tip 49)) (.three 53 653233 542797 357339 (.tip
  1) (.tip 49) (.tip 49)))) (.pair 69 (.tip 49) (.pair 99 (.tip 49) (.tip 49))))
  (.pair 185 (.three 56 606863 594986 387095 (.tip 51) (.three 53 653233 542797 357339 (.tip
  55) (.tip 49) (.tip 49)) (.tip 49)) (.pair 34 (.pair 176 (.three 51 569881 635801
  418243 (.pair 190 (.pair 201 (.tip 51) (.tip 51)) (.tip 51)) (.three 55 622366 580481
  374998 (.tip 56) (.tip 55) (.tip 55)) (.tip 51)) (.pair 196 (.three 58 586503 611231
  401573 (.three 51 558261 647421 418243 (.pair 170 (.tip 0) (.pair 172 (.tip 0) (.tip
  15))) (.tip 51) (.tip 51)) (.three 52 627579 561509 363187 (.tip 56) (.tip 53) (.tip
  53)) (.tip 55)) (.three 58 586503 611231 401573 (.pair 198 (.pair 188 (.tip 51) (.three
  51 558261 647421 418243 (.tip 15) (.tip 51) (.tip 51))) (.pair 200 (.three 51 558261
  647421 418243 (.tip 15) (.tip 51) (.tip 51)) (.pair 180 (.three 51 560047 645636 418243
  (.tip 51) (.tip 51) (.tip 51)) (.three 51 560047 645636 418243 (.pair 163 (.tip 51)
  (.tip 51)) (.tip 51) (.tip 51))))) (.three 52 627579 561509 363187 (.pair 180 (.tip 56)
  (.three 56 609099 592751 387095 (.tip 56) (.tip 56) (.tip 56))) (.pair 174 (.tip 53)
  (.pair 179 (.pair 180 (.three 53 652976 543054 357339 (.tip 53) (.tip 15) (.tip 53))
  (.three 53 652976 543054 357339 (.tip 53) (.tip 53) (.tip 53))) (.pair 180 (.tip 53)
  (.three 53 647403 548627 357339 (.tip 53) (.tip 53) (.tip 53))))) (.tip 53)) (.tip 55))))
  (.pair 97 (.pair 196 (.three 56 619600 582250 387095 (.tip 56) (.three 53 645541 550490
  357339 (.tip 55) (.tip 53) (.tip 53)) (.tip 55)) (.pair 179 (.three 56 619600 582250
  387095 (.three 58 588691 609042 401573 (.tip 51) (.tip 56) (.tip 56)) (.pair 192 (.three
  53 645541 550490 357339 (.tip 55) (.tip 53) (.tip 53)) (.three 53 643131 552900 357339
  (.tip 55) (.pair 180 (.tip 53) (.three 53 653233 542797 357339 (.tip 53) (.pair 174
  (.tip 0) (.tip 0)) (.tip 53))) (.tip 53))) (.tip 55)) (.pair 33 (.pair 156 (.three
  56 611092 590758 387095 (.pair 180 (.three 58 584437 613296 401573 (.tip 51) (.tip 56)
  (.tip 58)) (.three 58 584437 613296 401573 (.tip 51) (.three 56 602643 599206 387095 (.tip
  58) (.tip 56) (.tip 56)) (.tip 58))) (.three 52 629307 559780 363187 (.pair 180 (.tip
  56) (.tip 56)) (.pair 180 (.tip 53) (.three 53 648268 547763 357339 (.tip 53) (.tip
  53) (.tip 53))) (.tip 53)) (.tip 55)) (.three 56 611092 590758 387095 (.tip 51) (.three
  52 629307 559780 363187 (.tip 56) (.tip 53) (.tip 53)) (.tip 55))) (.pair 156 (.three
  56 611092 590758 387095 (.tip 51) (.tip 55) (.tip 55)) (.pair 164 (.three 56 611092
  590758 387095 (.three 58 584437 613296 401573 (.tip 51) (.tip 56) (.tip 58)) (.three 52
  629307 559780 363187 (.tip 56) (.tip 53) (.tip 53)) (.tip 55)) (.three 52 626889 562198
  363187 (.pair 165 (.three 56 612871 588978 387095 (.three 56 605862 595987 387095 (.pair 157
  (.tip 56) (.tip 56)) (.tip 56) (.tip 56)) (.pair 157 (.three 56 619880 581969 387095
  (.tip 56) (.tip 55) (.tip 56)) (.three 56 619880 581969 387095 (.tip 56) (.three 54
  623609 578689 373982 (.three 55 622366 580481 374998 (.tip 56) (.tip 55) (.tip 55)) (.tip
  54) (.tip 55)) (.tip 56))) (.tip 56)) (.pair 157 (.tip 0) (.pair 166 (.tip 0)
  (.tip 0)))) (.pair 160 (.three 53 647059 548972 357339 (.tip 53) (.tip 53) (.tip 53))
  (.pair 157 (.three 57 636126 553007 358771 (.tip 52) (.tip 53) (.tip 53)) (.pair 161
  (.three 57 636126 553007 358771 (.tip 52) (.tip 53) (.tip 53)) (.three 57 634180 554953
  358771 (.tip 52) (.tip 57) (.tip 57))))) (.tip 53))))))) (.pair 179 (.three 56 619600 582250
  387095 (.tip 56) (.tip 55) (.tip 55)) (.pair 167 (.pair 164 (.three 56 611092 590758
  387095 (.tip 51) (.tip 55) (.tip 55)) (.pair 160 (.three 52 626889 562198 363187 (.tip
  56) (.tip 53) (.tip 53)) (.pair 165 (.three 55 623085 579762 374998 (.tip 56) (.tip
  55) (.tip 55)) (.tip 55)))) (.pair 162 (.tip 0) (.pair 158 (.tip 0) (.tip 47)))))))))))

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
    (v.map P118.m).sum ≤ 670 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P118.m).dot (levels n) ≤ 265999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P118.m).dot (levels n) ≤ 265999000 := by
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
  obtain ⟨F,hF,hb,hv⟩ := P118.witness hij hj
  have hl := numerical (M:=670) (E:=266) (C:=7396) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.TrimSeven
