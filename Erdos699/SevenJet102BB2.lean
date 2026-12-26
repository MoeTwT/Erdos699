module

public import Erdos699.SevenJet102BB1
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

private noncomputable def yB40Lv94 : Nat := sevenBlock! pos102BB 6329 26 4 0 94 45 0

private theorem yB40Lq94 : Jet.Dense.pack (pos102BB.drop 94) 6329 26 4 0 0 = yB40Lv94 := by decide +kernel

private noncomputable def yB40Lv47 : Nat := sevenBlock! pos102BB 6329 26 4 0 47 47 yB40Lv94

private theorem yB40Lp47 : Jet.Dense.pack ((pos102BB.drop 47).take 47) 6329 26 4 0 yB40Lv94 = yB40Lv47 := by
  decide +kernel

private theorem yB40Lq47 : Jet.Dense.pack (pos102BB.drop 47) 6329 26 4 0 0 = yB40Lv47 :=
  Jet.Dense.suffix (start := 47) (count := 47) yB40Lq94 yB40Lp47

private noncomputable def yB40Lv0 : Nat := sevenBlock! pos102BB 6329 26 4 0 0 47 yB40Lv47

private theorem yB40Lp0 : Jet.Dense.pack (pos102BB.take 47) 6329 26 4 0 yB40Lv47 = yB40Lv0 := by
  decide +kernel

private theorem yB40Lq0 : Jet.Dense.pack pos102BB 6329 26 4 0 0 = yB40Lv0 :=
  Jet.Dense.first (count := 47) yB40Lq47 yB40Lp0

private noncomputable def yB40Rv98 : Nat := sevenBlock! neg102BB 6329 26 4 0 98 48 0

private theorem yB40Rq98 : Jet.Dense.pack (neg102BB.drop 98) 6329 26 4 0 0 = yB40Rv98 := by decide +kernel

private noncomputable def yB40Rv49 : Nat := sevenBlock! neg102BB 6329 26 4 0 49 49 yB40Rv98

private theorem yB40Rp49 : Jet.Dense.pack ((neg102BB.drop 49).take 49) 6329 26 4 0 yB40Rv98 = yB40Rv49 := by
  decide +kernel

private theorem yB40Rq49 : Jet.Dense.pack (neg102BB.drop 49) 6329 26 4 0 0 = yB40Rv49 :=
  Jet.Dense.suffix (start := 49) (count := 49) yB40Rq98 yB40Rp49

private noncomputable def yB40Rv0 : Nat := sevenBlock! neg102BB 6329 26 4 0 0 49 yB40Rv49

private theorem yB40Rp0 : Jet.Dense.pack (neg102BB.take 49) 6329 26 4 0 yB40Rv49 = yB40Rv0 := by
  decide +kernel

private theorem yB40Rq0 : Jet.Dense.pack neg102BB 6329 26 4 0 0 = yB40Rv0 :=
  Jet.Dense.first (count := 49) yB40Rq49 yB40Rp0

theorem yB40 : Jet.Dense.pack pos102BB 6329 26 4 0 0 =
    Jet.Dense.pack neg102BB 6329 26 4 0 0 :=
  yB40Lq0.trans ((show yB40Lv0 = yB40Rv0 by decide +kernel).trans yB40Rq0.symm)

private noncomputable def yB41Lv105 : Nat := sevenBlock! pos102BB 6329 29 4 1 105 34 0

private theorem yB41Lq105 : Jet.Dense.pack (pos102BB.drop 105) 6329 29 4 1 0 = yB41Lv105 := by decide +kernel

private noncomputable def yB41Lv70 : Nat := sevenBlock! pos102BB 6329 29 4 1 70 35 yB41Lv105

private theorem yB41Lp70 : Jet.Dense.pack ((pos102BB.drop 70).take 35) 6329 29 4 1 yB41Lv105 = yB41Lv70 := by
  decide +kernel

private theorem yB41Lq70 : Jet.Dense.pack (pos102BB.drop 70) 6329 29 4 1 0 = yB41Lv70 :=
  Jet.Dense.suffix (start := 70) (count := 35) yB41Lq105 yB41Lp70

private noncomputable def yB41Lv35 : Nat := sevenBlock! pos102BB 6329 29 4 1 35 35 yB41Lv70

private theorem yB41Lp35 : Jet.Dense.pack ((pos102BB.drop 35).take 35) 6329 29 4 1 yB41Lv70 = yB41Lv35 := by
  decide +kernel

private theorem yB41Lq35 : Jet.Dense.pack (pos102BB.drop 35) 6329 29 4 1 0 = yB41Lv35 :=
  Jet.Dense.suffix (start := 35) (count := 35) yB41Lq70 yB41Lp35

private noncomputable def yB41Lv0 : Nat := sevenBlock! pos102BB 6329 29 4 1 0 35 yB41Lv35

private theorem yB41Lp0 : Jet.Dense.pack (pos102BB.take 35) 6329 29 4 1 yB41Lv35 = yB41Lv0 := by
  decide +kernel

private theorem yB41Lq0 : Jet.Dense.pack pos102BB 6329 29 4 1 0 = yB41Lv0 :=
  Jet.Dense.first (count := 35) yB41Lq35 yB41Lp0

private noncomputable def yB41Rv111 : Nat := sevenBlock! neg102BB 6329 29 4 1 111 35 0

private theorem yB41Rq111 : Jet.Dense.pack (neg102BB.drop 111) 6329 29 4 1 0 = yB41Rv111 := by decide +kernel

private noncomputable def yB41Rv74 : Nat := sevenBlock! neg102BB 6329 29 4 1 74 37 yB41Rv111

private theorem yB41Rp74 : Jet.Dense.pack ((neg102BB.drop 74).take 37) 6329 29 4 1 yB41Rv111 = yB41Rv74 := by
  decide +kernel

private theorem yB41Rq74 : Jet.Dense.pack (neg102BB.drop 74) 6329 29 4 1 0 = yB41Rv74 :=
  Jet.Dense.suffix (start := 74) (count := 37) yB41Rq111 yB41Rp74

private noncomputable def yB41Rv37 : Nat := sevenBlock! neg102BB 6329 29 4 1 37 37 yB41Rv74

private theorem yB41Rp37 : Jet.Dense.pack ((neg102BB.drop 37).take 37) 6329 29 4 1 yB41Rv74 = yB41Rv37 := by
  decide +kernel

private theorem yB41Rq37 : Jet.Dense.pack (neg102BB.drop 37) 6329 29 4 1 0 = yB41Rv37 :=
  Jet.Dense.suffix (start := 37) (count := 37) yB41Rq74 yB41Rp37

private noncomputable def yB41Rv0 : Nat := sevenBlock! neg102BB 6329 29 4 1 0 37 yB41Rv37

private theorem yB41Rp0 : Jet.Dense.pack (neg102BB.take 37) 6329 29 4 1 yB41Rv37 = yB41Rv0 := by
  decide +kernel

private theorem yB41Rq0 : Jet.Dense.pack neg102BB 6329 29 4 1 0 = yB41Rv0 :=
  Jet.Dense.first (count := 37) yB41Rq37 yB41Rp0

theorem yB41 : Jet.Dense.pack pos102BB 6329 29 4 1 0 =
    Jet.Dense.pack neg102BB 6329 29 4 1 0 :=
  yB41Lq0.trans ((show yB41Lv0 = yB41Rv0 by decide +kernel).trans yB41Rq0.symm)

private noncomputable def yB42Lv112 : Nat := sevenBlock! pos102BB 6329 34 4 2 112 27 0

private theorem yB42Lq112 : Jet.Dense.pack (pos102BB.drop 112) 6329 34 4 2 0 = yB42Lv112 := by decide +kernel

private noncomputable def yB42Lv84 : Nat := sevenBlock! pos102BB 6329 34 4 2 84 28 yB42Lv112

private theorem yB42Lp84 : Jet.Dense.pack ((pos102BB.drop 84).take 28) 6329 34 4 2 yB42Lv112 = yB42Lv84 := by
  decide +kernel

private theorem yB42Lq84 : Jet.Dense.pack (pos102BB.drop 84) 6329 34 4 2 0 = yB42Lv84 :=
  Jet.Dense.suffix (start := 84) (count := 28) yB42Lq112 yB42Lp84

private noncomputable def yB42Lv56 : Nat := sevenBlock! pos102BB 6329 34 4 2 56 28 yB42Lv84

private theorem yB42Lp56 : Jet.Dense.pack ((pos102BB.drop 56).take 28) 6329 34 4 2 yB42Lv84 = yB42Lv56 := by
  decide +kernel

private theorem yB42Lq56 : Jet.Dense.pack (pos102BB.drop 56) 6329 34 4 2 0 = yB42Lv56 :=
  Jet.Dense.suffix (start := 56) (count := 28) yB42Lq84 yB42Lp56

private noncomputable def yB42Lv28 : Nat := sevenBlock! pos102BB 6329 34 4 2 28 28 yB42Lv56

private theorem yB42Lp28 : Jet.Dense.pack ((pos102BB.drop 28).take 28) 6329 34 4 2 yB42Lv56 = yB42Lv28 := by
  decide +kernel

private theorem yB42Lq28 : Jet.Dense.pack (pos102BB.drop 28) 6329 34 4 2 0 = yB42Lv28 :=
  Jet.Dense.suffix (start := 28) (count := 28) yB42Lq56 yB42Lp28

private noncomputable def yB42Lv0 : Nat := sevenBlock! pos102BB 6329 34 4 2 0 28 yB42Lv28

private theorem yB42Lp0 : Jet.Dense.pack (pos102BB.take 28) 6329 34 4 2 yB42Lv28 = yB42Lv0 := by
  decide +kernel

private theorem yB42Lq0 : Jet.Dense.pack pos102BB 6329 34 4 2 0 = yB42Lv0 :=
  Jet.Dense.first (count := 28) yB42Lq28 yB42Lp0

private noncomputable def yB42Rv125 : Nat := sevenBlock! neg102BB 6329 34 4 2 125 21 0

private theorem yB42Rq125 : Jet.Dense.pack (neg102BB.drop 125) 6329 34 4 2 0 = yB42Rv125 := by decide +kernel

private noncomputable def yB42Rv100 : Nat := sevenBlock! neg102BB 6329 34 4 2 100 25 yB42Rv125

private theorem yB42Rp100 : Jet.Dense.pack ((neg102BB.drop 100).take 25) 6329 34 4 2 yB42Rv125 = yB42Rv100 := by
  decide +kernel

private theorem yB42Rq100 : Jet.Dense.pack (neg102BB.drop 100) 6329 34 4 2 0 = yB42Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yB42Rq125 yB42Rp100

private noncomputable def yB42Rv75 : Nat := sevenBlock! neg102BB 6329 34 4 2 75 25 yB42Rv100

private theorem yB42Rp75 : Jet.Dense.pack ((neg102BB.drop 75).take 25) 6329 34 4 2 yB42Rv100 = yB42Rv75 := by
  decide +kernel

private theorem yB42Rq75 : Jet.Dense.pack (neg102BB.drop 75) 6329 34 4 2 0 = yB42Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yB42Rq100 yB42Rp75

private noncomputable def yB42Rv50 : Nat := sevenBlock! neg102BB 6329 34 4 2 50 25 yB42Rv75

private theorem yB42Rp50 : Jet.Dense.pack ((neg102BB.drop 50).take 25) 6329 34 4 2 yB42Rv75 = yB42Rv50 := by
  decide +kernel

private theorem yB42Rq50 : Jet.Dense.pack (neg102BB.drop 50) 6329 34 4 2 0 = yB42Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yB42Rq75 yB42Rp50

private noncomputable def yB42Rv25 : Nat := sevenBlock! neg102BB 6329 34 4 2 25 25 yB42Rv50

private theorem yB42Rp25 : Jet.Dense.pack ((neg102BB.drop 25).take 25) 6329 34 4 2 yB42Rv50 = yB42Rv25 := by
  decide +kernel

private theorem yB42Rq25 : Jet.Dense.pack (neg102BB.drop 25) 6329 34 4 2 0 = yB42Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yB42Rq50 yB42Rp25

private noncomputable def yB42Rv0 : Nat := sevenBlock! neg102BB 6329 34 4 2 0 25 yB42Rv25

private theorem yB42Rp0 : Jet.Dense.pack (neg102BB.take 25) 6329 34 4 2 yB42Rv25 = yB42Rv0 := by
  decide +kernel

private theorem yB42Rq0 : Jet.Dense.pack neg102BB 6329 34 4 2 0 = yB42Rv0 :=
  Jet.Dense.first (count := 25) yB42Rq25 yB42Rp0

theorem yB42 : Jet.Dense.pack pos102BB 6329 34 4 2 0 =
    Jet.Dense.pack neg102BB 6329 34 4 2 0 :=
  yB42Lq0.trans ((show yB42Lv0 = yB42Rv0 by decide +kernel).trans yB42Rq0.symm)

private noncomputable def yB50Lv0 : Nat := sevenBlock! pos102BB 6329 10 5 0 0 139 0

private theorem yB50Lq0 : Jet.Dense.pack pos102BB 6329 10 5 0 0 = yB50Lv0 := by decide +kernel

private noncomputable def yB50Rv0 : Nat := sevenBlock! neg102BB 6329 10 5 0 0 146 0

private theorem yB50Rq0 : Jet.Dense.pack neg102BB 6329 10 5 0 0 = yB50Rv0 := by decide +kernel

theorem yB50 : Jet.Dense.pack pos102BB 6329 10 5 0 0 =
    Jet.Dense.pack neg102BB 6329 10 5 0 0 :=
  yB50Lq0.trans ((show yB50Lv0 = yB50Rv0 by decide +kernel).trans yB50Rq0.symm)

private noncomputable def yB51Lv70 : Nat := sevenBlock! pos102BB 6329 17 5 1 70 69 0

private theorem yB51Lq70 : Jet.Dense.pack (pos102BB.drop 70) 6329 17 5 1 0 = yB51Lv70 := by decide +kernel

private noncomputable def yB51Lv0 : Nat := sevenBlock! pos102BB 6329 17 5 1 0 70 yB51Lv70

private theorem yB51Lp0 : Jet.Dense.pack (pos102BB.take 70) 6329 17 5 1 yB51Lv70 = yB51Lv0 := by
  decide +kernel

private theorem yB51Lq0 : Jet.Dense.pack pos102BB 6329 17 5 1 0 = yB51Lv0 :=
  Jet.Dense.first (count := 70) yB51Lq70 yB51Lp0

private noncomputable def yB51Rv73 : Nat := sevenBlock! neg102BB 6329 17 5 1 73 73 0

private theorem yB51Rq73 : Jet.Dense.pack (neg102BB.drop 73) 6329 17 5 1 0 = yB51Rv73 := by decide +kernel

private noncomputable def yB51Rv0 : Nat := sevenBlock! neg102BB 6329 17 5 1 0 73 yB51Rv73

private theorem yB51Rp0 : Jet.Dense.pack (neg102BB.take 73) 6329 17 5 1 yB51Rv73 = yB51Rv0 := by
  decide +kernel

private theorem yB51Rq0 : Jet.Dense.pack neg102BB 6329 17 5 1 0 = yB51Rv0 :=
  Jet.Dense.first (count := 73) yB51Rq73 yB51Rp0

theorem yB51 : Jet.Dense.pack pos102BB 6329 17 5 1 0 =
    Jet.Dense.pack neg102BB 6329 17 5 1 0 :=
  yB51Lq0.trans ((show yB51Lv0 = yB51Rv0 by decide +kernel).trans yB51Rq0.symm)

end Erdos699.Seven
