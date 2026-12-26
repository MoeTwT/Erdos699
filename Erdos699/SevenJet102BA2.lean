module

public import Erdos699.SevenJet102BA1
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

private noncomputable def yA40Lv90 : Nat := sevenBlock! pos102BA 6329 26 4 0 90 43 0

private theorem yA40Lq90 : Jet.Dense.pack (pos102BA.drop 90) 6329 26 4 0 0 = yA40Lv90 := by decide +kernel

private noncomputable def yA40Lv45 : Nat := sevenBlock! pos102BA 6329 26 4 0 45 45 yA40Lv90

private theorem yA40Lp45 : Jet.Dense.pack ((pos102BA.drop 45).take 45) 6329 26 4 0 yA40Lv90 = yA40Lv45 := by
  decide +kernel

private theorem yA40Lq45 : Jet.Dense.pack (pos102BA.drop 45) 6329 26 4 0 0 = yA40Lv45 :=
  Jet.Dense.suffix (start := 45) (count := 45) yA40Lq90 yA40Lp45

private noncomputable def yA40Lv0 : Nat := sevenBlock! pos102BA 6329 26 4 0 0 45 yA40Lv45

private theorem yA40Lp0 : Jet.Dense.pack (pos102BA.take 45) 6329 26 4 0 yA40Lv45 = yA40Lv0 := by
  decide +kernel

private theorem yA40Lq0 : Jet.Dense.pack pos102BA 6329 26 4 0 0 = yA40Lv0 :=
  Jet.Dense.first (count := 45) yA40Lq45 yA40Lp0

private noncomputable def yA40Rv98 : Nat := sevenBlock! neg102BA 6329 26 4 0 98 48 0

private theorem yA40Rq98 : Jet.Dense.pack (neg102BA.drop 98) 6329 26 4 0 0 = yA40Rv98 := by decide +kernel

private noncomputable def yA40Rv49 : Nat := sevenBlock! neg102BA 6329 26 4 0 49 49 yA40Rv98

private theorem yA40Rp49 : Jet.Dense.pack ((neg102BA.drop 49).take 49) 6329 26 4 0 yA40Rv98 = yA40Rv49 := by
  decide +kernel

private theorem yA40Rq49 : Jet.Dense.pack (neg102BA.drop 49) 6329 26 4 0 0 = yA40Rv49 :=
  Jet.Dense.suffix (start := 49) (count := 49) yA40Rq98 yA40Rp49

private noncomputable def yA40Rv0 : Nat := sevenBlock! neg102BA 6329 26 4 0 0 49 yA40Rv49

private theorem yA40Rp0 : Jet.Dense.pack (neg102BA.take 49) 6329 26 4 0 yA40Rv49 = yA40Rv0 := by
  decide +kernel

private theorem yA40Rq0 : Jet.Dense.pack neg102BA 6329 26 4 0 0 = yA40Rv0 :=
  Jet.Dense.first (count := 49) yA40Rq49 yA40Rp0

theorem yA40 : Jet.Dense.pack pos102BA 6329 26 4 0 0 =
    Jet.Dense.pack neg102BA 6329 26 4 0 0 :=
  yA40Lq0.trans ((show yA40Lv0 = yA40Rv0 by decide +kernel).trans yA40Rq0.symm)

private noncomputable def yA41Lv102 : Nat := sevenBlock! pos102BA 6329 29 4 1 102 31 0

private theorem yA41Lq102 : Jet.Dense.pack (pos102BA.drop 102) 6329 29 4 1 0 = yA41Lv102 := by decide +kernel

private noncomputable def yA41Lv68 : Nat := sevenBlock! pos102BA 6329 29 4 1 68 34 yA41Lv102

private theorem yA41Lp68 : Jet.Dense.pack ((pos102BA.drop 68).take 34) 6329 29 4 1 yA41Lv102 = yA41Lv68 := by
  decide +kernel

private theorem yA41Lq68 : Jet.Dense.pack (pos102BA.drop 68) 6329 29 4 1 0 = yA41Lv68 :=
  Jet.Dense.suffix (start := 68) (count := 34) yA41Lq102 yA41Lp68

private noncomputable def yA41Lv34 : Nat := sevenBlock! pos102BA 6329 29 4 1 34 34 yA41Lv68

private theorem yA41Lp34 : Jet.Dense.pack ((pos102BA.drop 34).take 34) 6329 29 4 1 yA41Lv68 = yA41Lv34 := by
  decide +kernel

private theorem yA41Lq34 : Jet.Dense.pack (pos102BA.drop 34) 6329 29 4 1 0 = yA41Lv34 :=
  Jet.Dense.suffix (start := 34) (count := 34) yA41Lq68 yA41Lp34

private noncomputable def yA41Lv0 : Nat := sevenBlock! pos102BA 6329 29 4 1 0 34 yA41Lv34

private theorem yA41Lp0 : Jet.Dense.pack (pos102BA.take 34) 6329 29 4 1 yA41Lv34 = yA41Lv0 := by
  decide +kernel

private theorem yA41Lq0 : Jet.Dense.pack pos102BA 6329 29 4 1 0 = yA41Lv0 :=
  Jet.Dense.first (count := 34) yA41Lq34 yA41Lp0

private noncomputable def yA41Rv111 : Nat := sevenBlock! neg102BA 6329 29 4 1 111 35 0

private theorem yA41Rq111 : Jet.Dense.pack (neg102BA.drop 111) 6329 29 4 1 0 = yA41Rv111 := by decide +kernel

private noncomputable def yA41Rv74 : Nat := sevenBlock! neg102BA 6329 29 4 1 74 37 yA41Rv111

private theorem yA41Rp74 : Jet.Dense.pack ((neg102BA.drop 74).take 37) 6329 29 4 1 yA41Rv111 = yA41Rv74 := by
  decide +kernel

private theorem yA41Rq74 : Jet.Dense.pack (neg102BA.drop 74) 6329 29 4 1 0 = yA41Rv74 :=
  Jet.Dense.suffix (start := 74) (count := 37) yA41Rq111 yA41Rp74

private noncomputable def yA41Rv37 : Nat := sevenBlock! neg102BA 6329 29 4 1 37 37 yA41Rv74

private theorem yA41Rp37 : Jet.Dense.pack ((neg102BA.drop 37).take 37) 6329 29 4 1 yA41Rv74 = yA41Rv37 := by
  decide +kernel

private theorem yA41Rq37 : Jet.Dense.pack (neg102BA.drop 37) 6329 29 4 1 0 = yA41Rv37 :=
  Jet.Dense.suffix (start := 37) (count := 37) yA41Rq74 yA41Rp37

private noncomputable def yA41Rv0 : Nat := sevenBlock! neg102BA 6329 29 4 1 0 37 yA41Rv37

private theorem yA41Rp0 : Jet.Dense.pack (neg102BA.take 37) 6329 29 4 1 yA41Rv37 = yA41Rv0 := by
  decide +kernel

private theorem yA41Rq0 : Jet.Dense.pack neg102BA 6329 29 4 1 0 = yA41Rv0 :=
  Jet.Dense.first (count := 37) yA41Rq37 yA41Rp0

theorem yA41 : Jet.Dense.pack pos102BA 6329 29 4 1 0 =
    Jet.Dense.pack neg102BA 6329 29 4 1 0 :=
  yA41Lq0.trans ((show yA41Lv0 = yA41Rv0 by decide +kernel).trans yA41Rq0.symm)

private noncomputable def yA42Lv108 : Nat := sevenBlock! pos102BA 6329 34 4 2 108 25 0

private theorem yA42Lq108 : Jet.Dense.pack (pos102BA.drop 108) 6329 34 4 2 0 = yA42Lv108 := by decide +kernel

private noncomputable def yA42Lv81 : Nat := sevenBlock! pos102BA 6329 34 4 2 81 27 yA42Lv108

private theorem yA42Lp81 : Jet.Dense.pack ((pos102BA.drop 81).take 27) 6329 34 4 2 yA42Lv108 = yA42Lv81 := by
  decide +kernel

private theorem yA42Lq81 : Jet.Dense.pack (pos102BA.drop 81) 6329 34 4 2 0 = yA42Lv81 :=
  Jet.Dense.suffix (start := 81) (count := 27) yA42Lq108 yA42Lp81

private noncomputable def yA42Lv54 : Nat := sevenBlock! pos102BA 6329 34 4 2 54 27 yA42Lv81

private theorem yA42Lp54 : Jet.Dense.pack ((pos102BA.drop 54).take 27) 6329 34 4 2 yA42Lv81 = yA42Lv54 := by
  decide +kernel

private theorem yA42Lq54 : Jet.Dense.pack (pos102BA.drop 54) 6329 34 4 2 0 = yA42Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 27) yA42Lq81 yA42Lp54

private noncomputable def yA42Lv27 : Nat := sevenBlock! pos102BA 6329 34 4 2 27 27 yA42Lv54

private theorem yA42Lp27 : Jet.Dense.pack ((pos102BA.drop 27).take 27) 6329 34 4 2 yA42Lv54 = yA42Lv27 := by
  decide +kernel

private theorem yA42Lq27 : Jet.Dense.pack (pos102BA.drop 27) 6329 34 4 2 0 = yA42Lv27 :=
  Jet.Dense.suffix (start := 27) (count := 27) yA42Lq54 yA42Lp27

private noncomputable def yA42Lv0 : Nat := sevenBlock! pos102BA 6329 34 4 2 0 27 yA42Lv27

private theorem yA42Lp0 : Jet.Dense.pack (pos102BA.take 27) 6329 34 4 2 yA42Lv27 = yA42Lv0 := by
  decide +kernel

private theorem yA42Lq0 : Jet.Dense.pack pos102BA 6329 34 4 2 0 = yA42Lv0 :=
  Jet.Dense.first (count := 27) yA42Lq27 yA42Lp0

private noncomputable def yA42Rv125 : Nat := sevenBlock! neg102BA 6329 34 4 2 125 21 0

private theorem yA42Rq125 : Jet.Dense.pack (neg102BA.drop 125) 6329 34 4 2 0 = yA42Rv125 := by decide +kernel

private noncomputable def yA42Rv100 : Nat := sevenBlock! neg102BA 6329 34 4 2 100 25 yA42Rv125

private theorem yA42Rp100 : Jet.Dense.pack ((neg102BA.drop 100).take 25) 6329 34 4 2 yA42Rv125 = yA42Rv100 := by
  decide +kernel

private theorem yA42Rq100 : Jet.Dense.pack (neg102BA.drop 100) 6329 34 4 2 0 = yA42Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yA42Rq125 yA42Rp100

private noncomputable def yA42Rv75 : Nat := sevenBlock! neg102BA 6329 34 4 2 75 25 yA42Rv100

private theorem yA42Rp75 : Jet.Dense.pack ((neg102BA.drop 75).take 25) 6329 34 4 2 yA42Rv100 = yA42Rv75 := by
  decide +kernel

private theorem yA42Rq75 : Jet.Dense.pack (neg102BA.drop 75) 6329 34 4 2 0 = yA42Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yA42Rq100 yA42Rp75

private noncomputable def yA42Rv50 : Nat := sevenBlock! neg102BA 6329 34 4 2 50 25 yA42Rv75

private theorem yA42Rp50 : Jet.Dense.pack ((neg102BA.drop 50).take 25) 6329 34 4 2 yA42Rv75 = yA42Rv50 := by
  decide +kernel

private theorem yA42Rq50 : Jet.Dense.pack (neg102BA.drop 50) 6329 34 4 2 0 = yA42Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yA42Rq75 yA42Rp50

private noncomputable def yA42Rv25 : Nat := sevenBlock! neg102BA 6329 34 4 2 25 25 yA42Rv50

private theorem yA42Rp25 : Jet.Dense.pack ((neg102BA.drop 25).take 25) 6329 34 4 2 yA42Rv50 = yA42Rv25 := by
  decide +kernel

private theorem yA42Rq25 : Jet.Dense.pack (neg102BA.drop 25) 6329 34 4 2 0 = yA42Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yA42Rq50 yA42Rp25

private noncomputable def yA42Rv0 : Nat := sevenBlock! neg102BA 6329 34 4 2 0 25 yA42Rv25

private theorem yA42Rp0 : Jet.Dense.pack (neg102BA.take 25) 6329 34 4 2 yA42Rv25 = yA42Rv0 := by
  decide +kernel

private theorem yA42Rq0 : Jet.Dense.pack neg102BA 6329 34 4 2 0 = yA42Rv0 :=
  Jet.Dense.first (count := 25) yA42Rq25 yA42Rp0

theorem yA42 : Jet.Dense.pack pos102BA 6329 34 4 2 0 =
    Jet.Dense.pack neg102BA 6329 34 4 2 0 :=
  yA42Lq0.trans ((show yA42Lv0 = yA42Rv0 by decide +kernel).trans yA42Rq0.symm)

private noncomputable def yA50Lv0 : Nat := sevenBlock! pos102BA 6329 10 5 0 0 133 0

private theorem yA50Lq0 : Jet.Dense.pack pos102BA 6329 10 5 0 0 = yA50Lv0 := by decide +kernel

private noncomputable def yA50Rv0 : Nat := sevenBlock! neg102BA 6329 10 5 0 0 146 0

private theorem yA50Rq0 : Jet.Dense.pack neg102BA 6329 10 5 0 0 = yA50Rv0 := by decide +kernel

theorem yA50 : Jet.Dense.pack pos102BA 6329 10 5 0 0 =
    Jet.Dense.pack neg102BA 6329 10 5 0 0 :=
  yA50Lq0.trans ((show yA50Lv0 = yA50Rv0 by decide +kernel).trans yA50Rq0.symm)

private noncomputable def yA51Lv67 : Nat := sevenBlock! pos102BA 6329 17 5 1 67 66 0

private theorem yA51Lq67 : Jet.Dense.pack (pos102BA.drop 67) 6329 17 5 1 0 = yA51Lv67 := by decide +kernel

private noncomputable def yA51Lv0 : Nat := sevenBlock! pos102BA 6329 17 5 1 0 67 yA51Lv67

private theorem yA51Lp0 : Jet.Dense.pack (pos102BA.take 67) 6329 17 5 1 yA51Lv67 = yA51Lv0 := by
  decide +kernel

private theorem yA51Lq0 : Jet.Dense.pack pos102BA 6329 17 5 1 0 = yA51Lv0 :=
  Jet.Dense.first (count := 67) yA51Lq67 yA51Lp0

private noncomputable def yA51Rv73 : Nat := sevenBlock! neg102BA 6329 17 5 1 73 73 0

private theorem yA51Rq73 : Jet.Dense.pack (neg102BA.drop 73) 6329 17 5 1 0 = yA51Rv73 := by decide +kernel

private noncomputable def yA51Rv0 : Nat := sevenBlock! neg102BA 6329 17 5 1 0 73 yA51Rv73

private theorem yA51Rp0 : Jet.Dense.pack (neg102BA.take 73) 6329 17 5 1 yA51Rv73 = yA51Rv0 := by
  decide +kernel

private theorem yA51Rq0 : Jet.Dense.pack neg102BA 6329 17 5 1 0 = yA51Rv0 :=
  Jet.Dense.first (count := 73) yA51Rq73 yA51Rp0

theorem yA51 : Jet.Dense.pack pos102BA 6329 17 5 1 0 =
    Jet.Dense.pack neg102BA 6329 17 5 1 0 :=
  yA51Lq0.trans ((show yA51Lv0 = yA51Rv0 by decide +kernel).trans yA51Rq0.symm)

end Erdos699.Seven
