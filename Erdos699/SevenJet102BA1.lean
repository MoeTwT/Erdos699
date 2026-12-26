module

public import Erdos699.SevenJet102BA0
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

private noncomputable def yA20Lv0 : Nat := sevenBlock! pos102BA 6329 14 2 0 0 133 0

private theorem yA20Lq0 : Jet.Dense.pack pos102BA 6329 14 2 0 0 = yA20Lv0 := by decide +kernel

private noncomputable def yA20Rv0 : Nat := sevenBlock! neg102BA 6329 14 2 0 0 146 0

private theorem yA20Rq0 : Jet.Dense.pack neg102BA 6329 14 2 0 0 = yA20Rv0 := by decide +kernel

theorem yA20 : Jet.Dense.pack pos102BA 6329 14 2 0 0 =
    Jet.Dense.pack neg102BA 6329 14 2 0 0 :=
  yA20Lq0.trans ((show yA20Lv0 = yA20Rv0 by decide +kernel).trans yA20Rq0.symm)

private noncomputable def yA21Lv108 : Nat := sevenBlock! pos102BA 6329 35 2 1 108 25 0

private theorem yA21Lq108 : Jet.Dense.pack (pos102BA.drop 108) 6329 35 2 1 0 = yA21Lv108 := by decide +kernel

private noncomputable def yA21Lv81 : Nat := sevenBlock! pos102BA 6329 35 2 1 81 27 yA21Lv108

private theorem yA21Lp81 : Jet.Dense.pack ((pos102BA.drop 81).take 27) 6329 35 2 1 yA21Lv108 = yA21Lv81 := by
  decide +kernel

private theorem yA21Lq81 : Jet.Dense.pack (pos102BA.drop 81) 6329 35 2 1 0 = yA21Lv81 :=
  Jet.Dense.suffix (start := 81) (count := 27) yA21Lq108 yA21Lp81

private noncomputable def yA21Lv54 : Nat := sevenBlock! pos102BA 6329 35 2 1 54 27 yA21Lv81

private theorem yA21Lp54 : Jet.Dense.pack ((pos102BA.drop 54).take 27) 6329 35 2 1 yA21Lv81 = yA21Lv54 := by
  decide +kernel

private theorem yA21Lq54 : Jet.Dense.pack (pos102BA.drop 54) 6329 35 2 1 0 = yA21Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 27) yA21Lq81 yA21Lp54

private noncomputable def yA21Lv27 : Nat := sevenBlock! pos102BA 6329 35 2 1 27 27 yA21Lv54

private theorem yA21Lp27 : Jet.Dense.pack ((pos102BA.drop 27).take 27) 6329 35 2 1 yA21Lv54 = yA21Lv27 := by
  decide +kernel

private theorem yA21Lq27 : Jet.Dense.pack (pos102BA.drop 27) 6329 35 2 1 0 = yA21Lv27 :=
  Jet.Dense.suffix (start := 27) (count := 27) yA21Lq54 yA21Lp27

private noncomputable def yA21Lv0 : Nat := sevenBlock! pos102BA 6329 35 2 1 0 27 yA21Lv27

private theorem yA21Lp0 : Jet.Dense.pack (pos102BA.take 27) 6329 35 2 1 yA21Lv27 = yA21Lv0 := by
  decide +kernel

private theorem yA21Lq0 : Jet.Dense.pack pos102BA 6329 35 2 1 0 = yA21Lv0 :=
  Jet.Dense.first (count := 27) yA21Lq27 yA21Lp0

private noncomputable def yA21Rv125 : Nat := sevenBlock! neg102BA 6329 35 2 1 125 21 0

private theorem yA21Rq125 : Jet.Dense.pack (neg102BA.drop 125) 6329 35 2 1 0 = yA21Rv125 := by decide +kernel

private noncomputable def yA21Rv100 : Nat := sevenBlock! neg102BA 6329 35 2 1 100 25 yA21Rv125

private theorem yA21Rp100 : Jet.Dense.pack ((neg102BA.drop 100).take 25) 6329 35 2 1 yA21Rv125 = yA21Rv100 := by
  decide +kernel

private theorem yA21Rq100 : Jet.Dense.pack (neg102BA.drop 100) 6329 35 2 1 0 = yA21Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yA21Rq125 yA21Rp100

private noncomputable def yA21Rv75 : Nat := sevenBlock! neg102BA 6329 35 2 1 75 25 yA21Rv100

private theorem yA21Rp75 : Jet.Dense.pack ((neg102BA.drop 75).take 25) 6329 35 2 1 yA21Rv100 = yA21Rv75 := by
  decide +kernel

private theorem yA21Rq75 : Jet.Dense.pack (neg102BA.drop 75) 6329 35 2 1 0 = yA21Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yA21Rq100 yA21Rp75

private noncomputable def yA21Rv50 : Nat := sevenBlock! neg102BA 6329 35 2 1 50 25 yA21Rv75

private theorem yA21Rp50 : Jet.Dense.pack ((neg102BA.drop 50).take 25) 6329 35 2 1 yA21Rv75 = yA21Rv50 := by
  decide +kernel

private theorem yA21Rq50 : Jet.Dense.pack (neg102BA.drop 50) 6329 35 2 1 0 = yA21Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yA21Rq75 yA21Rp50

private noncomputable def yA21Rv25 : Nat := sevenBlock! neg102BA 6329 35 2 1 25 25 yA21Rv50

private theorem yA21Rp25 : Jet.Dense.pack ((neg102BA.drop 25).take 25) 6329 35 2 1 yA21Rv50 = yA21Rv25 := by
  decide +kernel

private theorem yA21Rq25 : Jet.Dense.pack (neg102BA.drop 25) 6329 35 2 1 0 = yA21Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yA21Rq50 yA21Rp25

private noncomputable def yA21Rv0 : Nat := sevenBlock! neg102BA 6329 35 2 1 0 25 yA21Rv25

private theorem yA21Rp0 : Jet.Dense.pack (neg102BA.take 25) 6329 35 2 1 yA21Rv25 = yA21Rv0 := by
  decide +kernel

private theorem yA21Rq0 : Jet.Dense.pack neg102BA 6329 35 2 1 0 = yA21Rv0 :=
  Jet.Dense.first (count := 25) yA21Rq25 yA21Rp0

theorem yA21 : Jet.Dense.pack pos102BA 6329 35 2 1 0 =
    Jet.Dense.pack neg102BA 6329 35 2 1 0 :=
  yA21Lq0.trans ((show yA21Lv0 = yA21Rv0 by decide +kernel).trans yA21Rq0.symm)

private noncomputable def yA22Lv102 : Nat := sevenBlock! pos102BA 6329 28 2 2 102 31 0

private theorem yA22Lq102 : Jet.Dense.pack (pos102BA.drop 102) 6329 28 2 2 0 = yA22Lv102 := by decide +kernel

private noncomputable def yA22Lv68 : Nat := sevenBlock! pos102BA 6329 28 2 2 68 34 yA22Lv102

private theorem yA22Lp68 : Jet.Dense.pack ((pos102BA.drop 68).take 34) 6329 28 2 2 yA22Lv102 = yA22Lv68 := by
  decide +kernel

private theorem yA22Lq68 : Jet.Dense.pack (pos102BA.drop 68) 6329 28 2 2 0 = yA22Lv68 :=
  Jet.Dense.suffix (start := 68) (count := 34) yA22Lq102 yA22Lp68

private noncomputable def yA22Lv34 : Nat := sevenBlock! pos102BA 6329 28 2 2 34 34 yA22Lv68

private theorem yA22Lp34 : Jet.Dense.pack ((pos102BA.drop 34).take 34) 6329 28 2 2 yA22Lv68 = yA22Lv34 := by
  decide +kernel

private theorem yA22Lq34 : Jet.Dense.pack (pos102BA.drop 34) 6329 28 2 2 0 = yA22Lv34 :=
  Jet.Dense.suffix (start := 34) (count := 34) yA22Lq68 yA22Lp34

private noncomputable def yA22Lv0 : Nat := sevenBlock! pos102BA 6329 28 2 2 0 34 yA22Lv34

private theorem yA22Lp0 : Jet.Dense.pack (pos102BA.take 34) 6329 28 2 2 yA22Lv34 = yA22Lv0 := by
  decide +kernel

private theorem yA22Lq0 : Jet.Dense.pack pos102BA 6329 28 2 2 0 = yA22Lv0 :=
  Jet.Dense.first (count := 34) yA22Lq34 yA22Lp0

private noncomputable def yA22Rv111 : Nat := sevenBlock! neg102BA 6329 28 2 2 111 35 0

private theorem yA22Rq111 : Jet.Dense.pack (neg102BA.drop 111) 6329 28 2 2 0 = yA22Rv111 := by decide +kernel

private noncomputable def yA22Rv74 : Nat := sevenBlock! neg102BA 6329 28 2 2 74 37 yA22Rv111

private theorem yA22Rp74 : Jet.Dense.pack ((neg102BA.drop 74).take 37) 6329 28 2 2 yA22Rv111 = yA22Rv74 := by
  decide +kernel

private theorem yA22Rq74 : Jet.Dense.pack (neg102BA.drop 74) 6329 28 2 2 0 = yA22Rv74 :=
  Jet.Dense.suffix (start := 74) (count := 37) yA22Rq111 yA22Rp74

private noncomputable def yA22Rv37 : Nat := sevenBlock! neg102BA 6329 28 2 2 37 37 yA22Rv74

private theorem yA22Rp37 : Jet.Dense.pack ((neg102BA.drop 37).take 37) 6329 28 2 2 yA22Rv74 = yA22Rv37 := by
  decide +kernel

private theorem yA22Rq37 : Jet.Dense.pack (neg102BA.drop 37) 6329 28 2 2 0 = yA22Rv37 :=
  Jet.Dense.suffix (start := 37) (count := 37) yA22Rq74 yA22Rp37

private noncomputable def yA22Rv0 : Nat := sevenBlock! neg102BA 6329 28 2 2 0 37 yA22Rv37

private theorem yA22Rp0 : Jet.Dense.pack (neg102BA.take 37) 6329 28 2 2 yA22Rv37 = yA22Rv0 := by
  decide +kernel

private theorem yA22Rq0 : Jet.Dense.pack neg102BA 6329 28 2 2 0 = yA22Rv0 :=
  Jet.Dense.first (count := 37) yA22Rq37 yA22Rp0

theorem yA22 : Jet.Dense.pack pos102BA 6329 28 2 2 0 =
    Jet.Dense.pack neg102BA 6329 28 2 2 0 :=
  yA22Lq0.trans ((show yA22Lv0 = yA22Rv0 by decide +kernel).trans yA22Rq0.symm)

private noncomputable def yA23Lv108 : Nat := sevenBlock! pos102BA 6329 33 2 3 108 25 0

private theorem yA23Lq108 : Jet.Dense.pack (pos102BA.drop 108) 6329 33 2 3 0 = yA23Lv108 := by decide +kernel

private noncomputable def yA23Lv81 : Nat := sevenBlock! pos102BA 6329 33 2 3 81 27 yA23Lv108

private theorem yA23Lp81 : Jet.Dense.pack ((pos102BA.drop 81).take 27) 6329 33 2 3 yA23Lv108 = yA23Lv81 := by
  decide +kernel

private theorem yA23Lq81 : Jet.Dense.pack (pos102BA.drop 81) 6329 33 2 3 0 = yA23Lv81 :=
  Jet.Dense.suffix (start := 81) (count := 27) yA23Lq108 yA23Lp81

private noncomputable def yA23Lv54 : Nat := sevenBlock! pos102BA 6329 33 2 3 54 27 yA23Lv81

private theorem yA23Lp54 : Jet.Dense.pack ((pos102BA.drop 54).take 27) 6329 33 2 3 yA23Lv81 = yA23Lv54 := by
  decide +kernel

private theorem yA23Lq54 : Jet.Dense.pack (pos102BA.drop 54) 6329 33 2 3 0 = yA23Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 27) yA23Lq81 yA23Lp54

private noncomputable def yA23Lv27 : Nat := sevenBlock! pos102BA 6329 33 2 3 27 27 yA23Lv54

private theorem yA23Lp27 : Jet.Dense.pack ((pos102BA.drop 27).take 27) 6329 33 2 3 yA23Lv54 = yA23Lv27 := by
  decide +kernel

private theorem yA23Lq27 : Jet.Dense.pack (pos102BA.drop 27) 6329 33 2 3 0 = yA23Lv27 :=
  Jet.Dense.suffix (start := 27) (count := 27) yA23Lq54 yA23Lp27

private noncomputable def yA23Lv0 : Nat := sevenBlock! pos102BA 6329 33 2 3 0 27 yA23Lv27

private theorem yA23Lp0 : Jet.Dense.pack (pos102BA.take 27) 6329 33 2 3 yA23Lv27 = yA23Lv0 := by
  decide +kernel

private theorem yA23Lq0 : Jet.Dense.pack pos102BA 6329 33 2 3 0 = yA23Lv0 :=
  Jet.Dense.first (count := 27) yA23Lq27 yA23Lp0

private noncomputable def yA23Rv120 : Nat := sevenBlock! neg102BA 6329 33 2 3 120 26 0

private theorem yA23Rq120 : Jet.Dense.pack (neg102BA.drop 120) 6329 33 2 3 0 = yA23Rv120 := by decide +kernel

private noncomputable def yA23Rv90 : Nat := sevenBlock! neg102BA 6329 33 2 3 90 30 yA23Rv120

private theorem yA23Rp90 : Jet.Dense.pack ((neg102BA.drop 90).take 30) 6329 33 2 3 yA23Rv120 = yA23Rv90 := by
  decide +kernel

private theorem yA23Rq90 : Jet.Dense.pack (neg102BA.drop 90) 6329 33 2 3 0 = yA23Rv90 :=
  Jet.Dense.suffix (start := 90) (count := 30) yA23Rq120 yA23Rp90

private noncomputable def yA23Rv60 : Nat := sevenBlock! neg102BA 6329 33 2 3 60 30 yA23Rv90

private theorem yA23Rp60 : Jet.Dense.pack ((neg102BA.drop 60).take 30) 6329 33 2 3 yA23Rv90 = yA23Rv60 := by
  decide +kernel

private theorem yA23Rq60 : Jet.Dense.pack (neg102BA.drop 60) 6329 33 2 3 0 = yA23Rv60 :=
  Jet.Dense.suffix (start := 60) (count := 30) yA23Rq90 yA23Rp60

private noncomputable def yA23Rv30 : Nat := sevenBlock! neg102BA 6329 33 2 3 30 30 yA23Rv60

private theorem yA23Rp30 : Jet.Dense.pack ((neg102BA.drop 30).take 30) 6329 33 2 3 yA23Rv60 = yA23Rv30 := by
  decide +kernel

private theorem yA23Rq30 : Jet.Dense.pack (neg102BA.drop 30) 6329 33 2 3 0 = yA23Rv30 :=
  Jet.Dense.suffix (start := 30) (count := 30) yA23Rq60 yA23Rp30

private noncomputable def yA23Rv0 : Nat := sevenBlock! neg102BA 6329 33 2 3 0 30 yA23Rv30

private theorem yA23Rp0 : Jet.Dense.pack (neg102BA.take 30) 6329 33 2 3 yA23Rv30 = yA23Rv0 := by
  decide +kernel

private theorem yA23Rq0 : Jet.Dense.pack neg102BA 6329 33 2 3 0 = yA23Rv0 :=
  Jet.Dense.first (count := 30) yA23Rq30 yA23Rp0

theorem yA23 : Jet.Dense.pack pos102BA 6329 33 2 3 0 =
    Jet.Dense.pack neg102BA 6329 33 2 3 0 :=
  yA23Lq0.trans ((show yA23Lv0 = yA23Rv0 by decide +kernel).trans yA23Rq0.symm)

private noncomputable def yA24Lv108 : Nat := sevenBlock! pos102BA 6329 34 2 4 108 25 0

private theorem yA24Lq108 : Jet.Dense.pack (pos102BA.drop 108) 6329 34 2 4 0 = yA24Lv108 := by decide +kernel

private noncomputable def yA24Lv81 : Nat := sevenBlock! pos102BA 6329 34 2 4 81 27 yA24Lv108

private theorem yA24Lp81 : Jet.Dense.pack ((pos102BA.drop 81).take 27) 6329 34 2 4 yA24Lv108 = yA24Lv81 := by
  decide +kernel

private theorem yA24Lq81 : Jet.Dense.pack (pos102BA.drop 81) 6329 34 2 4 0 = yA24Lv81 :=
  Jet.Dense.suffix (start := 81) (count := 27) yA24Lq108 yA24Lp81

private noncomputable def yA24Lv54 : Nat := sevenBlock! pos102BA 6329 34 2 4 54 27 yA24Lv81

private theorem yA24Lp54 : Jet.Dense.pack ((pos102BA.drop 54).take 27) 6329 34 2 4 yA24Lv81 = yA24Lv54 := by
  decide +kernel

private theorem yA24Lq54 : Jet.Dense.pack (pos102BA.drop 54) 6329 34 2 4 0 = yA24Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 27) yA24Lq81 yA24Lp54

private noncomputable def yA24Lv27 : Nat := sevenBlock! pos102BA 6329 34 2 4 27 27 yA24Lv54

private theorem yA24Lp27 : Jet.Dense.pack ((pos102BA.drop 27).take 27) 6329 34 2 4 yA24Lv54 = yA24Lv27 := by
  decide +kernel

private theorem yA24Lq27 : Jet.Dense.pack (pos102BA.drop 27) 6329 34 2 4 0 = yA24Lv27 :=
  Jet.Dense.suffix (start := 27) (count := 27) yA24Lq54 yA24Lp27

private noncomputable def yA24Lv0 : Nat := sevenBlock! pos102BA 6329 34 2 4 0 27 yA24Lv27

private theorem yA24Lp0 : Jet.Dense.pack (pos102BA.take 27) 6329 34 2 4 yA24Lv27 = yA24Lv0 := by
  decide +kernel

private theorem yA24Lq0 : Jet.Dense.pack pos102BA 6329 34 2 4 0 = yA24Lv0 :=
  Jet.Dense.first (count := 27) yA24Lq27 yA24Lp0

private noncomputable def yA24Rv125 : Nat := sevenBlock! neg102BA 6329 34 2 4 125 21 0

private theorem yA24Rq125 : Jet.Dense.pack (neg102BA.drop 125) 6329 34 2 4 0 = yA24Rv125 := by decide +kernel

private noncomputable def yA24Rv100 : Nat := sevenBlock! neg102BA 6329 34 2 4 100 25 yA24Rv125

private theorem yA24Rp100 : Jet.Dense.pack ((neg102BA.drop 100).take 25) 6329 34 2 4 yA24Rv125 = yA24Rv100 := by
  decide +kernel

private theorem yA24Rq100 : Jet.Dense.pack (neg102BA.drop 100) 6329 34 2 4 0 = yA24Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yA24Rq125 yA24Rp100

private noncomputable def yA24Rv75 : Nat := sevenBlock! neg102BA 6329 34 2 4 75 25 yA24Rv100

private theorem yA24Rp75 : Jet.Dense.pack ((neg102BA.drop 75).take 25) 6329 34 2 4 yA24Rv100 = yA24Rv75 := by
  decide +kernel

private theorem yA24Rq75 : Jet.Dense.pack (neg102BA.drop 75) 6329 34 2 4 0 = yA24Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yA24Rq100 yA24Rp75

private noncomputable def yA24Rv50 : Nat := sevenBlock! neg102BA 6329 34 2 4 50 25 yA24Rv75

private theorem yA24Rp50 : Jet.Dense.pack ((neg102BA.drop 50).take 25) 6329 34 2 4 yA24Rv75 = yA24Rv50 := by
  decide +kernel

private theorem yA24Rq50 : Jet.Dense.pack (neg102BA.drop 50) 6329 34 2 4 0 = yA24Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yA24Rq75 yA24Rp50

private noncomputable def yA24Rv25 : Nat := sevenBlock! neg102BA 6329 34 2 4 25 25 yA24Rv50

private theorem yA24Rp25 : Jet.Dense.pack ((neg102BA.drop 25).take 25) 6329 34 2 4 yA24Rv50 = yA24Rv25 := by
  decide +kernel

private theorem yA24Rq25 : Jet.Dense.pack (neg102BA.drop 25) 6329 34 2 4 0 = yA24Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yA24Rq50 yA24Rp25

private noncomputable def yA24Rv0 : Nat := sevenBlock! neg102BA 6329 34 2 4 0 25 yA24Rv25

private theorem yA24Rp0 : Jet.Dense.pack (neg102BA.take 25) 6329 34 2 4 yA24Rv25 = yA24Rv0 := by
  decide +kernel

private theorem yA24Rq0 : Jet.Dense.pack neg102BA 6329 34 2 4 0 = yA24Rv0 :=
  Jet.Dense.first (count := 25) yA24Rq25 yA24Rp0

theorem yA24 : Jet.Dense.pack pos102BA 6329 34 2 4 0 =
    Jet.Dense.pack neg102BA 6329 34 2 4 0 :=
  yA24Lq0.trans ((show yA24Lv0 = yA24Rv0 by decide +kernel).trans yA24Rq0.symm)

private noncomputable def yA30Lv115 : Nat := sevenBlock! pos102BA 6329 37 3 0 115 18 0

private theorem yA30Lq115 : Jet.Dense.pack (pos102BA.drop 115) 6329 37 3 0 0 = yA30Lv115 := by decide +kernel

private noncomputable def yA30Lv92 : Nat := sevenBlock! pos102BA 6329 37 3 0 92 23 yA30Lv115

private theorem yA30Lp92 : Jet.Dense.pack ((pos102BA.drop 92).take 23) 6329 37 3 0 yA30Lv115 = yA30Lv92 := by
  decide +kernel

private theorem yA30Lq92 : Jet.Dense.pack (pos102BA.drop 92) 6329 37 3 0 0 = yA30Lv92 :=
  Jet.Dense.suffix (start := 92) (count := 23) yA30Lq115 yA30Lp92

private noncomputable def yA30Lv69 : Nat := sevenBlock! pos102BA 6329 37 3 0 69 23 yA30Lv92

private theorem yA30Lp69 : Jet.Dense.pack ((pos102BA.drop 69).take 23) 6329 37 3 0 yA30Lv92 = yA30Lv69 := by
  decide +kernel

private theorem yA30Lq69 : Jet.Dense.pack (pos102BA.drop 69) 6329 37 3 0 0 = yA30Lv69 :=
  Jet.Dense.suffix (start := 69) (count := 23) yA30Lq92 yA30Lp69

private noncomputable def yA30Lv46 : Nat := sevenBlock! pos102BA 6329 37 3 0 46 23 yA30Lv69

private theorem yA30Lp46 : Jet.Dense.pack ((pos102BA.drop 46).take 23) 6329 37 3 0 yA30Lv69 = yA30Lv46 := by
  decide +kernel

private theorem yA30Lq46 : Jet.Dense.pack (pos102BA.drop 46) 6329 37 3 0 0 = yA30Lv46 :=
  Jet.Dense.suffix (start := 46) (count := 23) yA30Lq69 yA30Lp46

private noncomputable def yA30Lv23 : Nat := sevenBlock! pos102BA 6329 37 3 0 23 23 yA30Lv46

private theorem yA30Lp23 : Jet.Dense.pack ((pos102BA.drop 23).take 23) 6329 37 3 0 yA30Lv46 = yA30Lv23 := by
  decide +kernel

private theorem yA30Lq23 : Jet.Dense.pack (pos102BA.drop 23) 6329 37 3 0 0 = yA30Lv23 :=
  Jet.Dense.suffix (start := 23) (count := 23) yA30Lq46 yA30Lp23

private noncomputable def yA30Lv0 : Nat := sevenBlock! pos102BA 6329 37 3 0 0 23 yA30Lv23

private theorem yA30Lp0 : Jet.Dense.pack (pos102BA.take 23) 6329 37 3 0 yA30Lv23 = yA30Lv0 := by
  decide +kernel

private theorem yA30Lq0 : Jet.Dense.pack pos102BA 6329 37 3 0 0 = yA30Lv0 :=
  Jet.Dense.first (count := 23) yA30Lq23 yA30Lp0

private noncomputable def yA30Rv125 : Nat := sevenBlock! neg102BA 6329 37 3 0 125 21 0

private theorem yA30Rq125 : Jet.Dense.pack (neg102BA.drop 125) 6329 37 3 0 0 = yA30Rv125 := by decide +kernel

private noncomputable def yA30Rv100 : Nat := sevenBlock! neg102BA 6329 37 3 0 100 25 yA30Rv125

private theorem yA30Rp100 : Jet.Dense.pack ((neg102BA.drop 100).take 25) 6329 37 3 0 yA30Rv125 = yA30Rv100 := by
  decide +kernel

private theorem yA30Rq100 : Jet.Dense.pack (neg102BA.drop 100) 6329 37 3 0 0 = yA30Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yA30Rq125 yA30Rp100

private noncomputable def yA30Rv75 : Nat := sevenBlock! neg102BA 6329 37 3 0 75 25 yA30Rv100

private theorem yA30Rp75 : Jet.Dense.pack ((neg102BA.drop 75).take 25) 6329 37 3 0 yA30Rv100 = yA30Rv75 := by
  decide +kernel

private theorem yA30Rq75 : Jet.Dense.pack (neg102BA.drop 75) 6329 37 3 0 0 = yA30Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yA30Rq100 yA30Rp75

private noncomputable def yA30Rv50 : Nat := sevenBlock! neg102BA 6329 37 3 0 50 25 yA30Rv75

private theorem yA30Rp50 : Jet.Dense.pack ((neg102BA.drop 50).take 25) 6329 37 3 0 yA30Rv75 = yA30Rv50 := by
  decide +kernel

private theorem yA30Rq50 : Jet.Dense.pack (neg102BA.drop 50) 6329 37 3 0 0 = yA30Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yA30Rq75 yA30Rp50

private noncomputable def yA30Rv25 : Nat := sevenBlock! neg102BA 6329 37 3 0 25 25 yA30Rv50

private theorem yA30Rp25 : Jet.Dense.pack ((neg102BA.drop 25).take 25) 6329 37 3 0 yA30Rv50 = yA30Rv25 := by
  decide +kernel

private theorem yA30Rq25 : Jet.Dense.pack (neg102BA.drop 25) 6329 37 3 0 0 = yA30Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yA30Rq50 yA30Rp25

private noncomputable def yA30Rv0 : Nat := sevenBlock! neg102BA 6329 37 3 0 0 25 yA30Rv25

private theorem yA30Rp0 : Jet.Dense.pack (neg102BA.take 25) 6329 37 3 0 yA30Rv25 = yA30Rv0 := by
  decide +kernel

private theorem yA30Rq0 : Jet.Dense.pack neg102BA 6329 37 3 0 0 = yA30Rv0 :=
  Jet.Dense.first (count := 25) yA30Rq25 yA30Rp0

theorem yA30 : Jet.Dense.pack pos102BA 6329 37 3 0 0 =
    Jet.Dense.pack neg102BA 6329 37 3 0 0 :=
  yA30Lq0.trans ((show yA30Lv0 = yA30Rv0 by decide +kernel).trans yA30Rq0.symm)

private noncomputable def yA31Lv108 : Nat := sevenBlock! pos102BA 6329 32 3 1 108 25 0

private theorem yA31Lq108 : Jet.Dense.pack (pos102BA.drop 108) 6329 32 3 1 0 = yA31Lv108 := by decide +kernel

private noncomputable def yA31Lv81 : Nat := sevenBlock! pos102BA 6329 32 3 1 81 27 yA31Lv108

private theorem yA31Lp81 : Jet.Dense.pack ((pos102BA.drop 81).take 27) 6329 32 3 1 yA31Lv108 = yA31Lv81 := by
  decide +kernel

private theorem yA31Lq81 : Jet.Dense.pack (pos102BA.drop 81) 6329 32 3 1 0 = yA31Lv81 :=
  Jet.Dense.suffix (start := 81) (count := 27) yA31Lq108 yA31Lp81

private noncomputable def yA31Lv54 : Nat := sevenBlock! pos102BA 6329 32 3 1 54 27 yA31Lv81

private theorem yA31Lp54 : Jet.Dense.pack ((pos102BA.drop 54).take 27) 6329 32 3 1 yA31Lv81 = yA31Lv54 := by
  decide +kernel

private theorem yA31Lq54 : Jet.Dense.pack (pos102BA.drop 54) 6329 32 3 1 0 = yA31Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 27) yA31Lq81 yA31Lp54

private noncomputable def yA31Lv27 : Nat := sevenBlock! pos102BA 6329 32 3 1 27 27 yA31Lv54

private theorem yA31Lp27 : Jet.Dense.pack ((pos102BA.drop 27).take 27) 6329 32 3 1 yA31Lv54 = yA31Lv27 := by
  decide +kernel

private theorem yA31Lq27 : Jet.Dense.pack (pos102BA.drop 27) 6329 32 3 1 0 = yA31Lv27 :=
  Jet.Dense.suffix (start := 27) (count := 27) yA31Lq54 yA31Lp27

private noncomputable def yA31Lv0 : Nat := sevenBlock! pos102BA 6329 32 3 1 0 27 yA31Lv27

private theorem yA31Lp0 : Jet.Dense.pack (pos102BA.take 27) 6329 32 3 1 yA31Lv27 = yA31Lv0 := by
  decide +kernel

private theorem yA31Lq0 : Jet.Dense.pack pos102BA 6329 32 3 1 0 = yA31Lv0 :=
  Jet.Dense.first (count := 27) yA31Lq27 yA31Lp0

private noncomputable def yA31Rv120 : Nat := sevenBlock! neg102BA 6329 32 3 1 120 26 0

private theorem yA31Rq120 : Jet.Dense.pack (neg102BA.drop 120) 6329 32 3 1 0 = yA31Rv120 := by decide +kernel

private noncomputable def yA31Rv90 : Nat := sevenBlock! neg102BA 6329 32 3 1 90 30 yA31Rv120

private theorem yA31Rp90 : Jet.Dense.pack ((neg102BA.drop 90).take 30) 6329 32 3 1 yA31Rv120 = yA31Rv90 := by
  decide +kernel

private theorem yA31Rq90 : Jet.Dense.pack (neg102BA.drop 90) 6329 32 3 1 0 = yA31Rv90 :=
  Jet.Dense.suffix (start := 90) (count := 30) yA31Rq120 yA31Rp90

private noncomputable def yA31Rv60 : Nat := sevenBlock! neg102BA 6329 32 3 1 60 30 yA31Rv90

private theorem yA31Rp60 : Jet.Dense.pack ((neg102BA.drop 60).take 30) 6329 32 3 1 yA31Rv90 = yA31Rv60 := by
  decide +kernel

private theorem yA31Rq60 : Jet.Dense.pack (neg102BA.drop 60) 6329 32 3 1 0 = yA31Rv60 :=
  Jet.Dense.suffix (start := 60) (count := 30) yA31Rq90 yA31Rp60

private noncomputable def yA31Rv30 : Nat := sevenBlock! neg102BA 6329 32 3 1 30 30 yA31Rv60

private theorem yA31Rp30 : Jet.Dense.pack ((neg102BA.drop 30).take 30) 6329 32 3 1 yA31Rv60 = yA31Rv30 := by
  decide +kernel

private theorem yA31Rq30 : Jet.Dense.pack (neg102BA.drop 30) 6329 32 3 1 0 = yA31Rv30 :=
  Jet.Dense.suffix (start := 30) (count := 30) yA31Rq60 yA31Rp30

private noncomputable def yA31Rv0 : Nat := sevenBlock! neg102BA 6329 32 3 1 0 30 yA31Rv30

private theorem yA31Rp0 : Jet.Dense.pack (neg102BA.take 30) 6329 32 3 1 yA31Rv30 = yA31Rv0 := by
  decide +kernel

private theorem yA31Rq0 : Jet.Dense.pack neg102BA 6329 32 3 1 0 = yA31Rv0 :=
  Jet.Dense.first (count := 30) yA31Rq30 yA31Rp0

theorem yA31 : Jet.Dense.pack pos102BA 6329 32 3 1 0 =
    Jet.Dense.pack neg102BA 6329 32 3 1 0 :=
  yA31Lq0.trans ((show yA31Lv0 = yA31Rv0 by decide +kernel).trans yA31Rq0.symm)

private noncomputable def yA32Lv108 : Nat := sevenBlock! pos102BA 6329 33 3 2 108 25 0

private theorem yA32Lq108 : Jet.Dense.pack (pos102BA.drop 108) 6329 33 3 2 0 = yA32Lv108 := by decide +kernel

private noncomputable def yA32Lv81 : Nat := sevenBlock! pos102BA 6329 33 3 2 81 27 yA32Lv108

private theorem yA32Lp81 : Jet.Dense.pack ((pos102BA.drop 81).take 27) 6329 33 3 2 yA32Lv108 = yA32Lv81 := by
  decide +kernel

private theorem yA32Lq81 : Jet.Dense.pack (pos102BA.drop 81) 6329 33 3 2 0 = yA32Lv81 :=
  Jet.Dense.suffix (start := 81) (count := 27) yA32Lq108 yA32Lp81

private noncomputable def yA32Lv54 : Nat := sevenBlock! pos102BA 6329 33 3 2 54 27 yA32Lv81

private theorem yA32Lp54 : Jet.Dense.pack ((pos102BA.drop 54).take 27) 6329 33 3 2 yA32Lv81 = yA32Lv54 := by
  decide +kernel

private theorem yA32Lq54 : Jet.Dense.pack (pos102BA.drop 54) 6329 33 3 2 0 = yA32Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 27) yA32Lq81 yA32Lp54

private noncomputable def yA32Lv27 : Nat := sevenBlock! pos102BA 6329 33 3 2 27 27 yA32Lv54

private theorem yA32Lp27 : Jet.Dense.pack ((pos102BA.drop 27).take 27) 6329 33 3 2 yA32Lv54 = yA32Lv27 := by
  decide +kernel

private theorem yA32Lq27 : Jet.Dense.pack (pos102BA.drop 27) 6329 33 3 2 0 = yA32Lv27 :=
  Jet.Dense.suffix (start := 27) (count := 27) yA32Lq54 yA32Lp27

private noncomputable def yA32Lv0 : Nat := sevenBlock! pos102BA 6329 33 3 2 0 27 yA32Lv27

private theorem yA32Lp0 : Jet.Dense.pack (pos102BA.take 27) 6329 33 3 2 yA32Lv27 = yA32Lv0 := by
  decide +kernel

private theorem yA32Lq0 : Jet.Dense.pack pos102BA 6329 33 3 2 0 = yA32Lv0 :=
  Jet.Dense.first (count := 27) yA32Lq27 yA32Lp0

private noncomputable def yA32Rv120 : Nat := sevenBlock! neg102BA 6329 33 3 2 120 26 0

private theorem yA32Rq120 : Jet.Dense.pack (neg102BA.drop 120) 6329 33 3 2 0 = yA32Rv120 := by decide +kernel

private noncomputable def yA32Rv90 : Nat := sevenBlock! neg102BA 6329 33 3 2 90 30 yA32Rv120

private theorem yA32Rp90 : Jet.Dense.pack ((neg102BA.drop 90).take 30) 6329 33 3 2 yA32Rv120 = yA32Rv90 := by
  decide +kernel

private theorem yA32Rq90 : Jet.Dense.pack (neg102BA.drop 90) 6329 33 3 2 0 = yA32Rv90 :=
  Jet.Dense.suffix (start := 90) (count := 30) yA32Rq120 yA32Rp90

private noncomputable def yA32Rv60 : Nat := sevenBlock! neg102BA 6329 33 3 2 60 30 yA32Rv90

private theorem yA32Rp60 : Jet.Dense.pack ((neg102BA.drop 60).take 30) 6329 33 3 2 yA32Rv90 = yA32Rv60 := by
  decide +kernel

private theorem yA32Rq60 : Jet.Dense.pack (neg102BA.drop 60) 6329 33 3 2 0 = yA32Rv60 :=
  Jet.Dense.suffix (start := 60) (count := 30) yA32Rq90 yA32Rp60

private noncomputable def yA32Rv30 : Nat := sevenBlock! neg102BA 6329 33 3 2 30 30 yA32Rv60

private theorem yA32Rp30 : Jet.Dense.pack ((neg102BA.drop 30).take 30) 6329 33 3 2 yA32Rv60 = yA32Rv30 := by
  decide +kernel

private theorem yA32Rq30 : Jet.Dense.pack (neg102BA.drop 30) 6329 33 3 2 0 = yA32Rv30 :=
  Jet.Dense.suffix (start := 30) (count := 30) yA32Rq60 yA32Rp30

private noncomputable def yA32Rv0 : Nat := sevenBlock! neg102BA 6329 33 3 2 0 30 yA32Rv30

private theorem yA32Rp0 : Jet.Dense.pack (neg102BA.take 30) 6329 33 3 2 yA32Rv30 = yA32Rv0 := by
  decide +kernel

private theorem yA32Rq0 : Jet.Dense.pack neg102BA 6329 33 3 2 0 = yA32Rv0 :=
  Jet.Dense.first (count := 30) yA32Rq30 yA32Rp0

theorem yA32 : Jet.Dense.pack pos102BA 6329 33 3 2 0 =
    Jet.Dense.pack neg102BA 6329 33 3 2 0 :=
  yA32Lq0.trans ((show yA32Lv0 = yA32Rv0 by decide +kernel).trans yA32Rq0.symm)

private noncomputable def yA33Lv114 : Nat := sevenBlock! pos102BA 6329 42 3 3 114 19 0

private theorem yA33Lq114 : Jet.Dense.pack (pos102BA.drop 114) 6329 42 3 3 0 = yA33Lv114 := by decide +kernel

private noncomputable def yA33Lv95 : Nat := sevenBlock! pos102BA 6329 42 3 3 95 19 yA33Lv114

private theorem yA33Lp95 : Jet.Dense.pack ((pos102BA.drop 95).take 19) 6329 42 3 3 yA33Lv114 = yA33Lv95 := by
  decide +kernel

private theorem yA33Lq95 : Jet.Dense.pack (pos102BA.drop 95) 6329 42 3 3 0 = yA33Lv95 :=
  Jet.Dense.suffix (start := 95) (count := 19) yA33Lq114 yA33Lp95

private noncomputable def yA33Lv76 : Nat := sevenBlock! pos102BA 6329 42 3 3 76 19 yA33Lv95

private theorem yA33Lp76 : Jet.Dense.pack ((pos102BA.drop 76).take 19) 6329 42 3 3 yA33Lv95 = yA33Lv76 := by
  decide +kernel

private theorem yA33Lq76 : Jet.Dense.pack (pos102BA.drop 76) 6329 42 3 3 0 = yA33Lv76 :=
  Jet.Dense.suffix (start := 76) (count := 19) yA33Lq95 yA33Lp76

private noncomputable def yA33Lv57 : Nat := sevenBlock! pos102BA 6329 42 3 3 57 19 yA33Lv76

private theorem yA33Lp57 : Jet.Dense.pack ((pos102BA.drop 57).take 19) 6329 42 3 3 yA33Lv76 = yA33Lv57 := by
  decide +kernel

private theorem yA33Lq57 : Jet.Dense.pack (pos102BA.drop 57) 6329 42 3 3 0 = yA33Lv57 :=
  Jet.Dense.suffix (start := 57) (count := 19) yA33Lq76 yA33Lp57

private noncomputable def yA33Lv38 : Nat := sevenBlock! pos102BA 6329 42 3 3 38 19 yA33Lv57

private theorem yA33Lp38 : Jet.Dense.pack ((pos102BA.drop 38).take 19) 6329 42 3 3 yA33Lv57 = yA33Lv38 := by
  decide +kernel

private theorem yA33Lq38 : Jet.Dense.pack (pos102BA.drop 38) 6329 42 3 3 0 = yA33Lv38 :=
  Jet.Dense.suffix (start := 38) (count := 19) yA33Lq57 yA33Lp38

private noncomputable def yA33Lv19 : Nat := sevenBlock! pos102BA 6329 42 3 3 19 19 yA33Lv38

private theorem yA33Lp19 : Jet.Dense.pack ((pos102BA.drop 19).take 19) 6329 42 3 3 yA33Lv38 = yA33Lv19 := by
  decide +kernel

private theorem yA33Lq19 : Jet.Dense.pack (pos102BA.drop 19) 6329 42 3 3 0 = yA33Lv19 :=
  Jet.Dense.suffix (start := 19) (count := 19) yA33Lq38 yA33Lp19

private noncomputable def yA33Lv0 : Nat := sevenBlock! pos102BA 6329 42 3 3 0 19 yA33Lv19

private theorem yA33Lp0 : Jet.Dense.pack (pos102BA.take 19) 6329 42 3 3 yA33Lv19 = yA33Lv0 := by
  decide +kernel

private theorem yA33Lq0 : Jet.Dense.pack pos102BA 6329 42 3 3 0 = yA33Lv0 :=
  Jet.Dense.first (count := 19) yA33Lq19 yA33Lp0

private noncomputable def yA33Rv133 : Nat := sevenBlock! neg102BA 6329 42 3 3 133 13 0

private theorem yA33Rq133 : Jet.Dense.pack (neg102BA.drop 133) 6329 42 3 3 0 = yA33Rv133 := by decide +kernel

private noncomputable def yA33Rv114 : Nat := sevenBlock! neg102BA 6329 42 3 3 114 19 yA33Rv133

private theorem yA33Rp114 : Jet.Dense.pack ((neg102BA.drop 114).take 19) 6329 42 3 3 yA33Rv133 = yA33Rv114 := by
  decide +kernel

private theorem yA33Rq114 : Jet.Dense.pack (neg102BA.drop 114) 6329 42 3 3 0 = yA33Rv114 :=
  Jet.Dense.suffix (start := 114) (count := 19) yA33Rq133 yA33Rp114

private noncomputable def yA33Rv95 : Nat := sevenBlock! neg102BA 6329 42 3 3 95 19 yA33Rv114

private theorem yA33Rp95 : Jet.Dense.pack ((neg102BA.drop 95).take 19) 6329 42 3 3 yA33Rv114 = yA33Rv95 := by
  decide +kernel

private theorem yA33Rq95 : Jet.Dense.pack (neg102BA.drop 95) 6329 42 3 3 0 = yA33Rv95 :=
  Jet.Dense.suffix (start := 95) (count := 19) yA33Rq114 yA33Rp95

private noncomputable def yA33Rv76 : Nat := sevenBlock! neg102BA 6329 42 3 3 76 19 yA33Rv95

private theorem yA33Rp76 : Jet.Dense.pack ((neg102BA.drop 76).take 19) 6329 42 3 3 yA33Rv95 = yA33Rv76 := by
  decide +kernel

private theorem yA33Rq76 : Jet.Dense.pack (neg102BA.drop 76) 6329 42 3 3 0 = yA33Rv76 :=
  Jet.Dense.suffix (start := 76) (count := 19) yA33Rq95 yA33Rp76

private noncomputable def yA33Rv57 : Nat := sevenBlock! neg102BA 6329 42 3 3 57 19 yA33Rv76

private theorem yA33Rp57 : Jet.Dense.pack ((neg102BA.drop 57).take 19) 6329 42 3 3 yA33Rv76 = yA33Rv57 := by
  decide +kernel

private theorem yA33Rq57 : Jet.Dense.pack (neg102BA.drop 57) 6329 42 3 3 0 = yA33Rv57 :=
  Jet.Dense.suffix (start := 57) (count := 19) yA33Rq76 yA33Rp57

private noncomputable def yA33Rv38 : Nat := sevenBlock! neg102BA 6329 42 3 3 38 19 yA33Rv57

private theorem yA33Rp38 : Jet.Dense.pack ((neg102BA.drop 38).take 19) 6329 42 3 3 yA33Rv57 = yA33Rv38 := by
  decide +kernel

private theorem yA33Rq38 : Jet.Dense.pack (neg102BA.drop 38) 6329 42 3 3 0 = yA33Rv38 :=
  Jet.Dense.suffix (start := 38) (count := 19) yA33Rq57 yA33Rp38

private noncomputable def yA33Rv19 : Nat := sevenBlock! neg102BA 6329 42 3 3 19 19 yA33Rv38

private theorem yA33Rp19 : Jet.Dense.pack ((neg102BA.drop 19).take 19) 6329 42 3 3 yA33Rv38 = yA33Rv19 := by
  decide +kernel

private theorem yA33Rq19 : Jet.Dense.pack (neg102BA.drop 19) 6329 42 3 3 0 = yA33Rv19 :=
  Jet.Dense.suffix (start := 19) (count := 19) yA33Rq38 yA33Rp19

private noncomputable def yA33Rv0 : Nat := sevenBlock! neg102BA 6329 42 3 3 0 19 yA33Rv19

private theorem yA33Rp0 : Jet.Dense.pack (neg102BA.take 19) 6329 42 3 3 yA33Rv19 = yA33Rv0 := by
  decide +kernel

private theorem yA33Rq0 : Jet.Dense.pack neg102BA 6329 42 3 3 0 = yA33Rv0 :=
  Jet.Dense.first (count := 19) yA33Rq19 yA33Rp0

theorem yA33 : Jet.Dense.pack pos102BA 6329 42 3 3 0 =
    Jet.Dense.pack neg102BA 6329 42 3 3 0 :=
  yA33Lq0.trans ((show yA33Lv0 = yA33Rv0 by decide +kernel).trans yA33Rq0.symm)

end Erdos699.Seven
