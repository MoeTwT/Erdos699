module

public import Erdos699.SevenJet102BData
public import Erdos699.SevenJetChunks

/-!
# Compact interpolation checks for the order (1,0,2)

The intermediate integers are stored privately. Each equality between
a block of rows and its recorded value is checked by kernel reduction.
-/

@[expose] public section
namespace Erdos699.Seven
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

private noncomputable def yA00Lv114 : Nat := sevenBlock! pos102BA 6329 40 0 0 114 19 0

private theorem yA00Lq114 : Jet.Dense.pack (pos102BA.drop 114) 6329 40 0 0 0 = yA00Lv114 := by decide +kernel

private noncomputable def yA00Lv95 : Nat := sevenBlock! pos102BA 6329 40 0 0 95 19 yA00Lv114

private theorem yA00Lp95 : Jet.Dense.pack ((pos102BA.drop 95).take 19) 6329 40 0 0 yA00Lv114 = yA00Lv95 := by
  decide +kernel

private theorem yA00Lq95 : Jet.Dense.pack (pos102BA.drop 95) 6329 40 0 0 0 = yA00Lv95 :=
  Jet.Dense.suffix (start := 95) (count := 19) yA00Lq114 yA00Lp95

private noncomputable def yA00Lv76 : Nat := sevenBlock! pos102BA 6329 40 0 0 76 19 yA00Lv95

private theorem yA00Lp76 : Jet.Dense.pack ((pos102BA.drop 76).take 19) 6329 40 0 0 yA00Lv95 = yA00Lv76 := by
  decide +kernel

private theorem yA00Lq76 : Jet.Dense.pack (pos102BA.drop 76) 6329 40 0 0 0 = yA00Lv76 :=
  Jet.Dense.suffix (start := 76) (count := 19) yA00Lq95 yA00Lp76

private noncomputable def yA00Lv57 : Nat := sevenBlock! pos102BA 6329 40 0 0 57 19 yA00Lv76

private theorem yA00Lp57 : Jet.Dense.pack ((pos102BA.drop 57).take 19) 6329 40 0 0 yA00Lv76 = yA00Lv57 := by
  decide +kernel

private theorem yA00Lq57 : Jet.Dense.pack (pos102BA.drop 57) 6329 40 0 0 0 = yA00Lv57 :=
  Jet.Dense.suffix (start := 57) (count := 19) yA00Lq76 yA00Lp57

private noncomputable def yA00Lv38 : Nat := sevenBlock! pos102BA 6329 40 0 0 38 19 yA00Lv57

private theorem yA00Lp38 : Jet.Dense.pack ((pos102BA.drop 38).take 19) 6329 40 0 0 yA00Lv57 = yA00Lv38 := by
  decide +kernel

private theorem yA00Lq38 : Jet.Dense.pack (pos102BA.drop 38) 6329 40 0 0 0 = yA00Lv38 :=
  Jet.Dense.suffix (start := 38) (count := 19) yA00Lq57 yA00Lp38

private noncomputable def yA00Lv19 : Nat := sevenBlock! pos102BA 6329 40 0 0 19 19 yA00Lv38

private theorem yA00Lp19 : Jet.Dense.pack ((pos102BA.drop 19).take 19) 6329 40 0 0 yA00Lv38 = yA00Lv19 := by
  decide +kernel

private theorem yA00Lq19 : Jet.Dense.pack (pos102BA.drop 19) 6329 40 0 0 0 = yA00Lv19 :=
  Jet.Dense.suffix (start := 19) (count := 19) yA00Lq38 yA00Lp19

private noncomputable def yA00Lv0 : Nat := sevenBlock! pos102BA 6329 40 0 0 0 19 yA00Lv19

private theorem yA00Lp0 : Jet.Dense.pack (pos102BA.take 19) 6329 40 0 0 yA00Lv19 = yA00Lv0 := by
  decide +kernel

private theorem yA00Lq0 : Jet.Dense.pack pos102BA 6329 40 0 0 0 = yA00Lv0 :=
  Jet.Dense.first (count := 19) yA00Lq19 yA00Lp0

private noncomputable def yA00Rv126 : Nat := sevenBlock! neg102BA 6329 40 0 0 126 20 0

private theorem yA00Rq126 : Jet.Dense.pack (neg102BA.drop 126) 6329 40 0 0 0 = yA00Rv126 := by decide +kernel

private noncomputable def yA00Rv105 : Nat := sevenBlock! neg102BA 6329 40 0 0 105 21 yA00Rv126

private theorem yA00Rp105 : Jet.Dense.pack ((neg102BA.drop 105).take 21) 6329 40 0 0 yA00Rv126 = yA00Rv105 := by
  decide +kernel

private theorem yA00Rq105 : Jet.Dense.pack (neg102BA.drop 105) 6329 40 0 0 0 = yA00Rv105 :=
  Jet.Dense.suffix (start := 105) (count := 21) yA00Rq126 yA00Rp105

private noncomputable def yA00Rv84 : Nat := sevenBlock! neg102BA 6329 40 0 0 84 21 yA00Rv105

private theorem yA00Rp84 : Jet.Dense.pack ((neg102BA.drop 84).take 21) 6329 40 0 0 yA00Rv105 = yA00Rv84 := by
  decide +kernel

private theorem yA00Rq84 : Jet.Dense.pack (neg102BA.drop 84) 6329 40 0 0 0 = yA00Rv84 :=
  Jet.Dense.suffix (start := 84) (count := 21) yA00Rq105 yA00Rp84

private noncomputable def yA00Rv63 : Nat := sevenBlock! neg102BA 6329 40 0 0 63 21 yA00Rv84

private theorem yA00Rp63 : Jet.Dense.pack ((neg102BA.drop 63).take 21) 6329 40 0 0 yA00Rv84 = yA00Rv63 := by
  decide +kernel

private theorem yA00Rq63 : Jet.Dense.pack (neg102BA.drop 63) 6329 40 0 0 0 = yA00Rv63 :=
  Jet.Dense.suffix (start := 63) (count := 21) yA00Rq84 yA00Rp63

private noncomputable def yA00Rv42 : Nat := sevenBlock! neg102BA 6329 40 0 0 42 21 yA00Rv63

private theorem yA00Rp42 : Jet.Dense.pack ((neg102BA.drop 42).take 21) 6329 40 0 0 yA00Rv63 = yA00Rv42 := by
  decide +kernel

private theorem yA00Rq42 : Jet.Dense.pack (neg102BA.drop 42) 6329 40 0 0 0 = yA00Rv42 :=
  Jet.Dense.suffix (start := 42) (count := 21) yA00Rq63 yA00Rp42

private noncomputable def yA00Rv21 : Nat := sevenBlock! neg102BA 6329 40 0 0 21 21 yA00Rv42

private theorem yA00Rp21 : Jet.Dense.pack ((neg102BA.drop 21).take 21) 6329 40 0 0 yA00Rv42 = yA00Rv21 := by
  decide +kernel

private theorem yA00Rq21 : Jet.Dense.pack (neg102BA.drop 21) 6329 40 0 0 0 = yA00Rv21 :=
  Jet.Dense.suffix (start := 21) (count := 21) yA00Rq42 yA00Rp21

private noncomputable def yA00Rv0 : Nat := sevenBlock! neg102BA 6329 40 0 0 0 21 yA00Rv21

private theorem yA00Rp0 : Jet.Dense.pack (neg102BA.take 21) 6329 40 0 0 yA00Rv21 = yA00Rv0 := by
  decide +kernel

private theorem yA00Rq0 : Jet.Dense.pack neg102BA 6329 40 0 0 0 = yA00Rv0 :=
  Jet.Dense.first (count := 21) yA00Rq21 yA00Rp0

theorem yA00 : Jet.Dense.pack pos102BA 6329 40 0 0 0 =
    Jet.Dense.pack neg102BA 6329 40 0 0 0 :=
  yA00Lq0.trans ((show yA00Lv0 = yA00Rv0 by decide +kernel).trans yA00Rq0.symm)

private noncomputable def yA01Lv0 : Nat := sevenBlock! pos102BA 6329 15 0 1 0 133 0

private theorem yA01Lq0 : Jet.Dense.pack pos102BA 6329 15 0 1 0 = yA01Lv0 := by decide +kernel

private noncomputable def yA01Rv0 : Nat := sevenBlock! neg102BA 6329 15 0 1 0 146 0

private theorem yA01Rq0 : Jet.Dense.pack neg102BA 6329 15 0 1 0 = yA01Rv0 := by decide +kernel

theorem yA01 : Jet.Dense.pack pos102BA 6329 15 0 1 0 =
    Jet.Dense.pack neg102BA 6329 15 0 1 0 :=
  yA01Lq0.trans ((show yA01Lv0 = yA01Rv0 by decide +kernel).trans yA01Rq0.symm)

private noncomputable def yA02Lv0 : Nat := sevenBlock! pos102BA 6329 14 0 2 0 133 0

private theorem yA02Lq0 : Jet.Dense.pack pos102BA 6329 14 0 2 0 = yA02Lv0 := by decide +kernel

private noncomputable def yA02Rv0 : Nat := sevenBlock! neg102BA 6329 14 0 2 0 146 0

private theorem yA02Rq0 : Jet.Dense.pack neg102BA 6329 14 0 2 0 = yA02Rv0 := by decide +kernel

theorem yA02 : Jet.Dense.pack pos102BA 6329 14 0 2 0 =
    Jet.Dense.pack neg102BA 6329 14 0 2 0 :=
  yA02Lq0.trans ((show yA02Lv0 = yA02Rv0 by decide +kernel).trans yA02Rq0.symm)

private noncomputable def yA03Lv115 : Nat := sevenBlock! pos102BA 6329 37 0 3 115 18 0

private theorem yA03Lq115 : Jet.Dense.pack (pos102BA.drop 115) 6329 37 0 3 0 = yA03Lv115 := by decide +kernel

private noncomputable def yA03Lv92 : Nat := sevenBlock! pos102BA 6329 37 0 3 92 23 yA03Lv115

private theorem yA03Lp92 : Jet.Dense.pack ((pos102BA.drop 92).take 23) 6329 37 0 3 yA03Lv115 = yA03Lv92 := by
  decide +kernel

private theorem yA03Lq92 : Jet.Dense.pack (pos102BA.drop 92) 6329 37 0 3 0 = yA03Lv92 :=
  Jet.Dense.suffix (start := 92) (count := 23) yA03Lq115 yA03Lp92

private noncomputable def yA03Lv69 : Nat := sevenBlock! pos102BA 6329 37 0 3 69 23 yA03Lv92

private theorem yA03Lp69 : Jet.Dense.pack ((pos102BA.drop 69).take 23) 6329 37 0 3 yA03Lv92 = yA03Lv69 := by
  decide +kernel

private theorem yA03Lq69 : Jet.Dense.pack (pos102BA.drop 69) 6329 37 0 3 0 = yA03Lv69 :=
  Jet.Dense.suffix (start := 69) (count := 23) yA03Lq92 yA03Lp69

private noncomputable def yA03Lv46 : Nat := sevenBlock! pos102BA 6329 37 0 3 46 23 yA03Lv69

private theorem yA03Lp46 : Jet.Dense.pack ((pos102BA.drop 46).take 23) 6329 37 0 3 yA03Lv69 = yA03Lv46 := by
  decide +kernel

private theorem yA03Lq46 : Jet.Dense.pack (pos102BA.drop 46) 6329 37 0 3 0 = yA03Lv46 :=
  Jet.Dense.suffix (start := 46) (count := 23) yA03Lq69 yA03Lp46

private noncomputable def yA03Lv23 : Nat := sevenBlock! pos102BA 6329 37 0 3 23 23 yA03Lv46

private theorem yA03Lp23 : Jet.Dense.pack ((pos102BA.drop 23).take 23) 6329 37 0 3 yA03Lv46 = yA03Lv23 := by
  decide +kernel

private theorem yA03Lq23 : Jet.Dense.pack (pos102BA.drop 23) 6329 37 0 3 0 = yA03Lv23 :=
  Jet.Dense.suffix (start := 23) (count := 23) yA03Lq46 yA03Lp23

private noncomputable def yA03Lv0 : Nat := sevenBlock! pos102BA 6329 37 0 3 0 23 yA03Lv23

private theorem yA03Lp0 : Jet.Dense.pack (pos102BA.take 23) 6329 37 0 3 yA03Lv23 = yA03Lv0 := by
  decide +kernel

private theorem yA03Lq0 : Jet.Dense.pack pos102BA 6329 37 0 3 0 = yA03Lv0 :=
  Jet.Dense.first (count := 23) yA03Lq23 yA03Lp0

private noncomputable def yA03Rv125 : Nat := sevenBlock! neg102BA 6329 37 0 3 125 21 0

private theorem yA03Rq125 : Jet.Dense.pack (neg102BA.drop 125) 6329 37 0 3 0 = yA03Rv125 := by decide +kernel

private noncomputable def yA03Rv100 : Nat := sevenBlock! neg102BA 6329 37 0 3 100 25 yA03Rv125

private theorem yA03Rp100 : Jet.Dense.pack ((neg102BA.drop 100).take 25) 6329 37 0 3 yA03Rv125 = yA03Rv100 := by
  decide +kernel

private theorem yA03Rq100 : Jet.Dense.pack (neg102BA.drop 100) 6329 37 0 3 0 = yA03Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yA03Rq125 yA03Rp100

private noncomputable def yA03Rv75 : Nat := sevenBlock! neg102BA 6329 37 0 3 75 25 yA03Rv100

private theorem yA03Rp75 : Jet.Dense.pack ((neg102BA.drop 75).take 25) 6329 37 0 3 yA03Rv100 = yA03Rv75 := by
  decide +kernel

private theorem yA03Rq75 : Jet.Dense.pack (neg102BA.drop 75) 6329 37 0 3 0 = yA03Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yA03Rq100 yA03Rp75

private noncomputable def yA03Rv50 : Nat := sevenBlock! neg102BA 6329 37 0 3 50 25 yA03Rv75

private theorem yA03Rp50 : Jet.Dense.pack ((neg102BA.drop 50).take 25) 6329 37 0 3 yA03Rv75 = yA03Rv50 := by
  decide +kernel

private theorem yA03Rq50 : Jet.Dense.pack (neg102BA.drop 50) 6329 37 0 3 0 = yA03Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yA03Rq75 yA03Rp50

private noncomputable def yA03Rv25 : Nat := sevenBlock! neg102BA 6329 37 0 3 25 25 yA03Rv50

private theorem yA03Rp25 : Jet.Dense.pack ((neg102BA.drop 25).take 25) 6329 37 0 3 yA03Rv50 = yA03Rv25 := by
  decide +kernel

private theorem yA03Rq25 : Jet.Dense.pack (neg102BA.drop 25) 6329 37 0 3 0 = yA03Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yA03Rq50 yA03Rp25

private noncomputable def yA03Rv0 : Nat := sevenBlock! neg102BA 6329 37 0 3 0 25 yA03Rv25

private theorem yA03Rp0 : Jet.Dense.pack (neg102BA.take 25) 6329 37 0 3 yA03Rv25 = yA03Rv0 := by
  decide +kernel

private theorem yA03Rq0 : Jet.Dense.pack neg102BA 6329 37 0 3 0 = yA03Rv0 :=
  Jet.Dense.first (count := 25) yA03Rq25 yA03Rp0

theorem yA03 : Jet.Dense.pack pos102BA 6329 37 0 3 0 =
    Jet.Dense.pack neg102BA 6329 37 0 3 0 :=
  yA03Lq0.trans ((show yA03Lv0 = yA03Rv0 by decide +kernel).trans yA03Rq0.symm)

private noncomputable def yA04Lv90 : Nat := sevenBlock! pos102BA 6329 26 0 4 90 43 0

private theorem yA04Lq90 : Jet.Dense.pack (pos102BA.drop 90) 6329 26 0 4 0 = yA04Lv90 := by decide +kernel

private noncomputable def yA04Lv45 : Nat := sevenBlock! pos102BA 6329 26 0 4 45 45 yA04Lv90

private theorem yA04Lp45 : Jet.Dense.pack ((pos102BA.drop 45).take 45) 6329 26 0 4 yA04Lv90 = yA04Lv45 := by
  decide +kernel

private theorem yA04Lq45 : Jet.Dense.pack (pos102BA.drop 45) 6329 26 0 4 0 = yA04Lv45 :=
  Jet.Dense.suffix (start := 45) (count := 45) yA04Lq90 yA04Lp45

private noncomputable def yA04Lv0 : Nat := sevenBlock! pos102BA 6329 26 0 4 0 45 yA04Lv45

private theorem yA04Lp0 : Jet.Dense.pack (pos102BA.take 45) 6329 26 0 4 yA04Lv45 = yA04Lv0 := by
  decide +kernel

private theorem yA04Lq0 : Jet.Dense.pack pos102BA 6329 26 0 4 0 = yA04Lv0 :=
  Jet.Dense.first (count := 45) yA04Lq45 yA04Lp0

private noncomputable def yA04Rv98 : Nat := sevenBlock! neg102BA 6329 26 0 4 98 48 0

private theorem yA04Rq98 : Jet.Dense.pack (neg102BA.drop 98) 6329 26 0 4 0 = yA04Rv98 := by decide +kernel

private noncomputable def yA04Rv49 : Nat := sevenBlock! neg102BA 6329 26 0 4 49 49 yA04Rv98

private theorem yA04Rp49 : Jet.Dense.pack ((neg102BA.drop 49).take 49) 6329 26 0 4 yA04Rv98 = yA04Rv49 := by
  decide +kernel

private theorem yA04Rq49 : Jet.Dense.pack (neg102BA.drop 49) 6329 26 0 4 0 = yA04Rv49 :=
  Jet.Dense.suffix (start := 49) (count := 49) yA04Rq98 yA04Rp49

private noncomputable def yA04Rv0 : Nat := sevenBlock! neg102BA 6329 26 0 4 0 49 yA04Rv49

private theorem yA04Rp0 : Jet.Dense.pack (neg102BA.take 49) 6329 26 0 4 yA04Rv49 = yA04Rv0 := by
  decide +kernel

private theorem yA04Rq0 : Jet.Dense.pack neg102BA 6329 26 0 4 0 = yA04Rv0 :=
  Jet.Dense.first (count := 49) yA04Rq49 yA04Rp0

theorem yA04 : Jet.Dense.pack pos102BA 6329 26 0 4 0 =
    Jet.Dense.pack neg102BA 6329 26 0 4 0 :=
  yA04Lq0.trans ((show yA04Lv0 = yA04Rv0 by decide +kernel).trans yA04Rq0.symm)

private noncomputable def yA05Lv0 : Nat := sevenBlock! pos102BA 6329 10 0 5 0 133 0

private theorem yA05Lq0 : Jet.Dense.pack pos102BA 6329 10 0 5 0 = yA05Lv0 := by decide +kernel

private noncomputable def yA05Rv0 : Nat := sevenBlock! neg102BA 6329 10 0 5 0 146 0

private theorem yA05Rq0 : Jet.Dense.pack neg102BA 6329 10 0 5 0 = yA05Rv0 := by decide +kernel

theorem yA05 : Jet.Dense.pack pos102BA 6329 10 0 5 0 =
    Jet.Dense.pack neg102BA 6329 10 0 5 0 :=
  yA05Lq0.trans ((show yA05Lv0 = yA05Rv0 by decide +kernel).trans yA05Rq0.symm)

private noncomputable def yA10Lv0 : Nat := sevenBlock! pos102BA 6329 15 1 0 0 133 0

private theorem yA10Lq0 : Jet.Dense.pack pos102BA 6329 15 1 0 0 = yA10Lv0 := by decide +kernel

private noncomputable def yA10Rv0 : Nat := sevenBlock! neg102BA 6329 15 1 0 0 146 0

private theorem yA10Rq0 : Jet.Dense.pack neg102BA 6329 15 1 0 0 = yA10Rv0 := by decide +kernel

theorem yA10 : Jet.Dense.pack pos102BA 6329 15 1 0 0 =
    Jet.Dense.pack neg102BA 6329 15 1 0 0 :=
  yA10Lq0.trans ((show yA10Lv0 = yA10Rv0 by decide +kernel).trans yA10Rq0.symm)

private noncomputable def yA11Lv0 : Nat := sevenBlock! pos102BA 6329 16 1 1 0 133 0

private theorem yA11Lq0 : Jet.Dense.pack pos102BA 6329 16 1 1 0 = yA11Lv0 := by decide +kernel

private noncomputable def yA11Rv73 : Nat := sevenBlock! neg102BA 6329 16 1 1 73 73 0

private theorem yA11Rq73 : Jet.Dense.pack (neg102BA.drop 73) 6329 16 1 1 0 = yA11Rv73 := by decide +kernel

private noncomputable def yA11Rv0 : Nat := sevenBlock! neg102BA 6329 16 1 1 0 73 yA11Rv73

private theorem yA11Rp0 : Jet.Dense.pack (neg102BA.take 73) 6329 16 1 1 yA11Rv73 = yA11Rv0 := by
  decide +kernel

private theorem yA11Rq0 : Jet.Dense.pack neg102BA 6329 16 1 1 0 = yA11Rv0 :=
  Jet.Dense.first (count := 73) yA11Rq73 yA11Rp0

theorem yA11 : Jet.Dense.pack pos102BA 6329 16 1 1 0 =
    Jet.Dense.pack neg102BA 6329 16 1 1 0 :=
  yA11Lq0.trans ((show yA11Lv0 = yA11Rv0 by decide +kernel).trans yA11Rq0.symm)

private noncomputable def yA12Lv108 : Nat := sevenBlock! pos102BA 6329 35 1 2 108 25 0

private theorem yA12Lq108 : Jet.Dense.pack (pos102BA.drop 108) 6329 35 1 2 0 = yA12Lv108 := by decide +kernel

private noncomputable def yA12Lv81 : Nat := sevenBlock! pos102BA 6329 35 1 2 81 27 yA12Lv108

private theorem yA12Lp81 : Jet.Dense.pack ((pos102BA.drop 81).take 27) 6329 35 1 2 yA12Lv108 = yA12Lv81 := by
  decide +kernel

private theorem yA12Lq81 : Jet.Dense.pack (pos102BA.drop 81) 6329 35 1 2 0 = yA12Lv81 :=
  Jet.Dense.suffix (start := 81) (count := 27) yA12Lq108 yA12Lp81

private noncomputable def yA12Lv54 : Nat := sevenBlock! pos102BA 6329 35 1 2 54 27 yA12Lv81

private theorem yA12Lp54 : Jet.Dense.pack ((pos102BA.drop 54).take 27) 6329 35 1 2 yA12Lv81 = yA12Lv54 := by
  decide +kernel

private theorem yA12Lq54 : Jet.Dense.pack (pos102BA.drop 54) 6329 35 1 2 0 = yA12Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 27) yA12Lq81 yA12Lp54

private noncomputable def yA12Lv27 : Nat := sevenBlock! pos102BA 6329 35 1 2 27 27 yA12Lv54

private theorem yA12Lp27 : Jet.Dense.pack ((pos102BA.drop 27).take 27) 6329 35 1 2 yA12Lv54 = yA12Lv27 := by
  decide +kernel

private theorem yA12Lq27 : Jet.Dense.pack (pos102BA.drop 27) 6329 35 1 2 0 = yA12Lv27 :=
  Jet.Dense.suffix (start := 27) (count := 27) yA12Lq54 yA12Lp27

private noncomputable def yA12Lv0 : Nat := sevenBlock! pos102BA 6329 35 1 2 0 27 yA12Lv27

private theorem yA12Lp0 : Jet.Dense.pack (pos102BA.take 27) 6329 35 1 2 yA12Lv27 = yA12Lv0 := by
  decide +kernel

private theorem yA12Lq0 : Jet.Dense.pack pos102BA 6329 35 1 2 0 = yA12Lv0 :=
  Jet.Dense.first (count := 27) yA12Lq27 yA12Lp0

private noncomputable def yA12Rv125 : Nat := sevenBlock! neg102BA 6329 35 1 2 125 21 0

private theorem yA12Rq125 : Jet.Dense.pack (neg102BA.drop 125) 6329 35 1 2 0 = yA12Rv125 := by decide +kernel

private noncomputable def yA12Rv100 : Nat := sevenBlock! neg102BA 6329 35 1 2 100 25 yA12Rv125

private theorem yA12Rp100 : Jet.Dense.pack ((neg102BA.drop 100).take 25) 6329 35 1 2 yA12Rv125 = yA12Rv100 := by
  decide +kernel

private theorem yA12Rq100 : Jet.Dense.pack (neg102BA.drop 100) 6329 35 1 2 0 = yA12Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yA12Rq125 yA12Rp100

private noncomputable def yA12Rv75 : Nat := sevenBlock! neg102BA 6329 35 1 2 75 25 yA12Rv100

private theorem yA12Rp75 : Jet.Dense.pack ((neg102BA.drop 75).take 25) 6329 35 1 2 yA12Rv100 = yA12Rv75 := by
  decide +kernel

private theorem yA12Rq75 : Jet.Dense.pack (neg102BA.drop 75) 6329 35 1 2 0 = yA12Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yA12Rq100 yA12Rp75

private noncomputable def yA12Rv50 : Nat := sevenBlock! neg102BA 6329 35 1 2 50 25 yA12Rv75

private theorem yA12Rp50 : Jet.Dense.pack ((neg102BA.drop 50).take 25) 6329 35 1 2 yA12Rv75 = yA12Rv50 := by
  decide +kernel

private theorem yA12Rq50 : Jet.Dense.pack (neg102BA.drop 50) 6329 35 1 2 0 = yA12Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yA12Rq75 yA12Rp50

private noncomputable def yA12Rv25 : Nat := sevenBlock! neg102BA 6329 35 1 2 25 25 yA12Rv50

private theorem yA12Rp25 : Jet.Dense.pack ((neg102BA.drop 25).take 25) 6329 35 1 2 yA12Rv50 = yA12Rv25 := by
  decide +kernel

private theorem yA12Rq25 : Jet.Dense.pack (neg102BA.drop 25) 6329 35 1 2 0 = yA12Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yA12Rq50 yA12Rp25

private noncomputable def yA12Rv0 : Nat := sevenBlock! neg102BA 6329 35 1 2 0 25 yA12Rv25

private theorem yA12Rp0 : Jet.Dense.pack (neg102BA.take 25) 6329 35 1 2 yA12Rv25 = yA12Rv0 := by
  decide +kernel

private theorem yA12Rq0 : Jet.Dense.pack neg102BA 6329 35 1 2 0 = yA12Rv0 :=
  Jet.Dense.first (count := 25) yA12Rq25 yA12Rp0

theorem yA12 : Jet.Dense.pack pos102BA 6329 35 1 2 0 =
    Jet.Dense.pack neg102BA 6329 35 1 2 0 :=
  yA12Lq0.trans ((show yA12Lv0 = yA12Rv0 by decide +kernel).trans yA12Rq0.symm)

private noncomputable def yA13Lv108 : Nat := sevenBlock! pos102BA 6329 32 1 3 108 25 0

private theorem yA13Lq108 : Jet.Dense.pack (pos102BA.drop 108) 6329 32 1 3 0 = yA13Lv108 := by decide +kernel

private noncomputable def yA13Lv81 : Nat := sevenBlock! pos102BA 6329 32 1 3 81 27 yA13Lv108

private theorem yA13Lp81 : Jet.Dense.pack ((pos102BA.drop 81).take 27) 6329 32 1 3 yA13Lv108 = yA13Lv81 := by
  decide +kernel

private theorem yA13Lq81 : Jet.Dense.pack (pos102BA.drop 81) 6329 32 1 3 0 = yA13Lv81 :=
  Jet.Dense.suffix (start := 81) (count := 27) yA13Lq108 yA13Lp81

private noncomputable def yA13Lv54 : Nat := sevenBlock! pos102BA 6329 32 1 3 54 27 yA13Lv81

private theorem yA13Lp54 : Jet.Dense.pack ((pos102BA.drop 54).take 27) 6329 32 1 3 yA13Lv81 = yA13Lv54 := by
  decide +kernel

private theorem yA13Lq54 : Jet.Dense.pack (pos102BA.drop 54) 6329 32 1 3 0 = yA13Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 27) yA13Lq81 yA13Lp54

private noncomputable def yA13Lv27 : Nat := sevenBlock! pos102BA 6329 32 1 3 27 27 yA13Lv54

private theorem yA13Lp27 : Jet.Dense.pack ((pos102BA.drop 27).take 27) 6329 32 1 3 yA13Lv54 = yA13Lv27 := by
  decide +kernel

private theorem yA13Lq27 : Jet.Dense.pack (pos102BA.drop 27) 6329 32 1 3 0 = yA13Lv27 :=
  Jet.Dense.suffix (start := 27) (count := 27) yA13Lq54 yA13Lp27

private noncomputable def yA13Lv0 : Nat := sevenBlock! pos102BA 6329 32 1 3 0 27 yA13Lv27

private theorem yA13Lp0 : Jet.Dense.pack (pos102BA.take 27) 6329 32 1 3 yA13Lv27 = yA13Lv0 := by
  decide +kernel

private theorem yA13Lq0 : Jet.Dense.pack pos102BA 6329 32 1 3 0 = yA13Lv0 :=
  Jet.Dense.first (count := 27) yA13Lq27 yA13Lp0

private noncomputable def yA13Rv120 : Nat := sevenBlock! neg102BA 6329 32 1 3 120 26 0

private theorem yA13Rq120 : Jet.Dense.pack (neg102BA.drop 120) 6329 32 1 3 0 = yA13Rv120 := by decide +kernel

private noncomputable def yA13Rv90 : Nat := sevenBlock! neg102BA 6329 32 1 3 90 30 yA13Rv120

private theorem yA13Rp90 : Jet.Dense.pack ((neg102BA.drop 90).take 30) 6329 32 1 3 yA13Rv120 = yA13Rv90 := by
  decide +kernel

private theorem yA13Rq90 : Jet.Dense.pack (neg102BA.drop 90) 6329 32 1 3 0 = yA13Rv90 :=
  Jet.Dense.suffix (start := 90) (count := 30) yA13Rq120 yA13Rp90

private noncomputable def yA13Rv60 : Nat := sevenBlock! neg102BA 6329 32 1 3 60 30 yA13Rv90

private theorem yA13Rp60 : Jet.Dense.pack ((neg102BA.drop 60).take 30) 6329 32 1 3 yA13Rv90 = yA13Rv60 := by
  decide +kernel

private theorem yA13Rq60 : Jet.Dense.pack (neg102BA.drop 60) 6329 32 1 3 0 = yA13Rv60 :=
  Jet.Dense.suffix (start := 60) (count := 30) yA13Rq90 yA13Rp60

private noncomputable def yA13Rv30 : Nat := sevenBlock! neg102BA 6329 32 1 3 30 30 yA13Rv60

private theorem yA13Rp30 : Jet.Dense.pack ((neg102BA.drop 30).take 30) 6329 32 1 3 yA13Rv60 = yA13Rv30 := by
  decide +kernel

private theorem yA13Rq30 : Jet.Dense.pack (neg102BA.drop 30) 6329 32 1 3 0 = yA13Rv30 :=
  Jet.Dense.suffix (start := 30) (count := 30) yA13Rq60 yA13Rp30

private noncomputable def yA13Rv0 : Nat := sevenBlock! neg102BA 6329 32 1 3 0 30 yA13Rv30

private theorem yA13Rp0 : Jet.Dense.pack (neg102BA.take 30) 6329 32 1 3 yA13Rv30 = yA13Rv0 := by
  decide +kernel

private theorem yA13Rq0 : Jet.Dense.pack neg102BA 6329 32 1 3 0 = yA13Rv0 :=
  Jet.Dense.first (count := 30) yA13Rq30 yA13Rp0

theorem yA13 : Jet.Dense.pack pos102BA 6329 32 1 3 0 =
    Jet.Dense.pack neg102BA 6329 32 1 3 0 :=
  yA13Lq0.trans ((show yA13Lv0 = yA13Rv0 by decide +kernel).trans yA13Rq0.symm)

private noncomputable def yA14Lv102 : Nat := sevenBlock! pos102BA 6329 29 1 4 102 31 0

private theorem yA14Lq102 : Jet.Dense.pack (pos102BA.drop 102) 6329 29 1 4 0 = yA14Lv102 := by decide +kernel

private noncomputable def yA14Lv68 : Nat := sevenBlock! pos102BA 6329 29 1 4 68 34 yA14Lv102

private theorem yA14Lp68 : Jet.Dense.pack ((pos102BA.drop 68).take 34) 6329 29 1 4 yA14Lv102 = yA14Lv68 := by
  decide +kernel

private theorem yA14Lq68 : Jet.Dense.pack (pos102BA.drop 68) 6329 29 1 4 0 = yA14Lv68 :=
  Jet.Dense.suffix (start := 68) (count := 34) yA14Lq102 yA14Lp68

private noncomputable def yA14Lv34 : Nat := sevenBlock! pos102BA 6329 29 1 4 34 34 yA14Lv68

private theorem yA14Lp34 : Jet.Dense.pack ((pos102BA.drop 34).take 34) 6329 29 1 4 yA14Lv68 = yA14Lv34 := by
  decide +kernel

private theorem yA14Lq34 : Jet.Dense.pack (pos102BA.drop 34) 6329 29 1 4 0 = yA14Lv34 :=
  Jet.Dense.suffix (start := 34) (count := 34) yA14Lq68 yA14Lp34

private noncomputable def yA14Lv0 : Nat := sevenBlock! pos102BA 6329 29 1 4 0 34 yA14Lv34

private theorem yA14Lp0 : Jet.Dense.pack (pos102BA.take 34) 6329 29 1 4 yA14Lv34 = yA14Lv0 := by
  decide +kernel

private theorem yA14Lq0 : Jet.Dense.pack pos102BA 6329 29 1 4 0 = yA14Lv0 :=
  Jet.Dense.first (count := 34) yA14Lq34 yA14Lp0

private noncomputable def yA14Rv111 : Nat := sevenBlock! neg102BA 6329 29 1 4 111 35 0

private theorem yA14Rq111 : Jet.Dense.pack (neg102BA.drop 111) 6329 29 1 4 0 = yA14Rv111 := by decide +kernel

private noncomputable def yA14Rv74 : Nat := sevenBlock! neg102BA 6329 29 1 4 74 37 yA14Rv111

private theorem yA14Rp74 : Jet.Dense.pack ((neg102BA.drop 74).take 37) 6329 29 1 4 yA14Rv111 = yA14Rv74 := by
  decide +kernel

private theorem yA14Rq74 : Jet.Dense.pack (neg102BA.drop 74) 6329 29 1 4 0 = yA14Rv74 :=
  Jet.Dense.suffix (start := 74) (count := 37) yA14Rq111 yA14Rp74

private noncomputable def yA14Rv37 : Nat := sevenBlock! neg102BA 6329 29 1 4 37 37 yA14Rv74

private theorem yA14Rp37 : Jet.Dense.pack ((neg102BA.drop 37).take 37) 6329 29 1 4 yA14Rv74 = yA14Rv37 := by
  decide +kernel

private theorem yA14Rq37 : Jet.Dense.pack (neg102BA.drop 37) 6329 29 1 4 0 = yA14Rv37 :=
  Jet.Dense.suffix (start := 37) (count := 37) yA14Rq74 yA14Rp37

private noncomputable def yA14Rv0 : Nat := sevenBlock! neg102BA 6329 29 1 4 0 37 yA14Rv37

private theorem yA14Rp0 : Jet.Dense.pack (neg102BA.take 37) 6329 29 1 4 yA14Rv37 = yA14Rv0 := by
  decide +kernel

private theorem yA14Rq0 : Jet.Dense.pack neg102BA 6329 29 1 4 0 = yA14Rv0 :=
  Jet.Dense.first (count := 37) yA14Rq37 yA14Rp0

theorem yA14 : Jet.Dense.pack pos102BA 6329 29 1 4 0 =
    Jet.Dense.pack neg102BA 6329 29 1 4 0 :=
  yA14Lq0.trans ((show yA14Lv0 = yA14Rv0 by decide +kernel).trans yA14Rq0.symm)

private noncomputable def yA15Lv67 : Nat := sevenBlock! pos102BA 6329 17 1 5 67 66 0

private theorem yA15Lq67 : Jet.Dense.pack (pos102BA.drop 67) 6329 17 1 5 0 = yA15Lv67 := by decide +kernel

private noncomputable def yA15Lv0 : Nat := sevenBlock! pos102BA 6329 17 1 5 0 67 yA15Lv67

private theorem yA15Lp0 : Jet.Dense.pack (pos102BA.take 67) 6329 17 1 5 yA15Lv67 = yA15Lv0 := by
  decide +kernel

private theorem yA15Lq0 : Jet.Dense.pack pos102BA 6329 17 1 5 0 = yA15Lv0 :=
  Jet.Dense.first (count := 67) yA15Lq67 yA15Lp0

private noncomputable def yA15Rv73 : Nat := sevenBlock! neg102BA 6329 17 1 5 73 73 0

private theorem yA15Rq73 : Jet.Dense.pack (neg102BA.drop 73) 6329 17 1 5 0 = yA15Rv73 := by decide +kernel

private noncomputable def yA15Rv0 : Nat := sevenBlock! neg102BA 6329 17 1 5 0 73 yA15Rv73

private theorem yA15Rp0 : Jet.Dense.pack (neg102BA.take 73) 6329 17 1 5 yA15Rv73 = yA15Rv0 := by
  decide +kernel

private theorem yA15Rq0 : Jet.Dense.pack neg102BA 6329 17 1 5 0 = yA15Rv0 :=
  Jet.Dense.first (count := 73) yA15Rq73 yA15Rp0

theorem yA15 : Jet.Dense.pack pos102BA 6329 17 1 5 0 =
    Jet.Dense.pack neg102BA 6329 17 1 5 0 :=
  yA15Lq0.trans ((show yA15Lv0 = yA15Rv0 by decide +kernel).trans yA15Rq0.symm)

end Erdos699.Seven
