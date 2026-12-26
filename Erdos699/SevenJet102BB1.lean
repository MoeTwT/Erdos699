module

public import Erdos699.SevenJet102BB0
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

private noncomputable def yB20Lv0 : Nat := sevenBlock! pos102BB 6329 14 2 0 0 139 0

private theorem yB20Lq0 : Jet.Dense.pack pos102BB 6329 14 2 0 0 = yB20Lv0 := by decide +kernel

private noncomputable def yB20Rv0 : Nat := sevenBlock! neg102BB 6329 14 2 0 0 146 0

private theorem yB20Rq0 : Jet.Dense.pack neg102BB 6329 14 2 0 0 = yB20Rv0 := by decide +kernel

theorem yB20 : Jet.Dense.pack pos102BB 6329 14 2 0 0 =
    Jet.Dense.pack neg102BB 6329 14 2 0 0 :=
  yB20Lq0.trans ((show yB20Lv0 = yB20Rv0 by decide +kernel).trans yB20Rq0.symm)

private noncomputable def yB21Lv120 : Nat := sevenBlock! pos102BB 6329 35 2 1 120 19 0

private theorem yB21Lq120 : Jet.Dense.pack (pos102BB.drop 120) 6329 35 2 1 0 = yB21Lv120 := by decide +kernel

private noncomputable def yB21Lv96 : Nat := sevenBlock! pos102BB 6329 35 2 1 96 24 yB21Lv120

private theorem yB21Lp96 : Jet.Dense.pack ((pos102BB.drop 96).take 24) 6329 35 2 1 yB21Lv120 = yB21Lv96 := by
  decide +kernel

private theorem yB21Lq96 : Jet.Dense.pack (pos102BB.drop 96) 6329 35 2 1 0 = yB21Lv96 :=
  Jet.Dense.suffix (start := 96) (count := 24) yB21Lq120 yB21Lp96

private noncomputable def yB21Lv72 : Nat := sevenBlock! pos102BB 6329 35 2 1 72 24 yB21Lv96

private theorem yB21Lp72 : Jet.Dense.pack ((pos102BB.drop 72).take 24) 6329 35 2 1 yB21Lv96 = yB21Lv72 := by
  decide +kernel

private theorem yB21Lq72 : Jet.Dense.pack (pos102BB.drop 72) 6329 35 2 1 0 = yB21Lv72 :=
  Jet.Dense.suffix (start := 72) (count := 24) yB21Lq96 yB21Lp72

private noncomputable def yB21Lv48 : Nat := sevenBlock! pos102BB 6329 35 2 1 48 24 yB21Lv72

private theorem yB21Lp48 : Jet.Dense.pack ((pos102BB.drop 48).take 24) 6329 35 2 1 yB21Lv72 = yB21Lv48 := by
  decide +kernel

private theorem yB21Lq48 : Jet.Dense.pack (pos102BB.drop 48) 6329 35 2 1 0 = yB21Lv48 :=
  Jet.Dense.suffix (start := 48) (count := 24) yB21Lq72 yB21Lp48

private noncomputable def yB21Lv24 : Nat := sevenBlock! pos102BB 6329 35 2 1 24 24 yB21Lv48

private theorem yB21Lp24 : Jet.Dense.pack ((pos102BB.drop 24).take 24) 6329 35 2 1 yB21Lv48 = yB21Lv24 := by
  decide +kernel

private theorem yB21Lq24 : Jet.Dense.pack (pos102BB.drop 24) 6329 35 2 1 0 = yB21Lv24 :=
  Jet.Dense.suffix (start := 24) (count := 24) yB21Lq48 yB21Lp24

private noncomputable def yB21Lv0 : Nat := sevenBlock! pos102BB 6329 35 2 1 0 24 yB21Lv24

private theorem yB21Lp0 : Jet.Dense.pack (pos102BB.take 24) 6329 35 2 1 yB21Lv24 = yB21Lv0 := by
  decide +kernel

private theorem yB21Lq0 : Jet.Dense.pack pos102BB 6329 35 2 1 0 = yB21Lv0 :=
  Jet.Dense.first (count := 24) yB21Lq24 yB21Lp0

private noncomputable def yB21Rv125 : Nat := sevenBlock! neg102BB 6329 35 2 1 125 21 0

private theorem yB21Rq125 : Jet.Dense.pack (neg102BB.drop 125) 6329 35 2 1 0 = yB21Rv125 := by decide +kernel

private noncomputable def yB21Rv100 : Nat := sevenBlock! neg102BB 6329 35 2 1 100 25 yB21Rv125

private theorem yB21Rp100 : Jet.Dense.pack ((neg102BB.drop 100).take 25) 6329 35 2 1 yB21Rv125 = yB21Rv100 := by
  decide +kernel

private theorem yB21Rq100 : Jet.Dense.pack (neg102BB.drop 100) 6329 35 2 1 0 = yB21Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yB21Rq125 yB21Rp100

private noncomputable def yB21Rv75 : Nat := sevenBlock! neg102BB 6329 35 2 1 75 25 yB21Rv100

private theorem yB21Rp75 : Jet.Dense.pack ((neg102BB.drop 75).take 25) 6329 35 2 1 yB21Rv100 = yB21Rv75 := by
  decide +kernel

private theorem yB21Rq75 : Jet.Dense.pack (neg102BB.drop 75) 6329 35 2 1 0 = yB21Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yB21Rq100 yB21Rp75

private noncomputable def yB21Rv50 : Nat := sevenBlock! neg102BB 6329 35 2 1 50 25 yB21Rv75

private theorem yB21Rp50 : Jet.Dense.pack ((neg102BB.drop 50).take 25) 6329 35 2 1 yB21Rv75 = yB21Rv50 := by
  decide +kernel

private theorem yB21Rq50 : Jet.Dense.pack (neg102BB.drop 50) 6329 35 2 1 0 = yB21Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yB21Rq75 yB21Rp50

private noncomputable def yB21Rv25 : Nat := sevenBlock! neg102BB 6329 35 2 1 25 25 yB21Rv50

private theorem yB21Rp25 : Jet.Dense.pack ((neg102BB.drop 25).take 25) 6329 35 2 1 yB21Rv50 = yB21Rv25 := by
  decide +kernel

private theorem yB21Rq25 : Jet.Dense.pack (neg102BB.drop 25) 6329 35 2 1 0 = yB21Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yB21Rq50 yB21Rp25

private noncomputable def yB21Rv0 : Nat := sevenBlock! neg102BB 6329 35 2 1 0 25 yB21Rv25

private theorem yB21Rp0 : Jet.Dense.pack (neg102BB.take 25) 6329 35 2 1 yB21Rv25 = yB21Rv0 := by
  decide +kernel

private theorem yB21Rq0 : Jet.Dense.pack neg102BB 6329 35 2 1 0 = yB21Rv0 :=
  Jet.Dense.first (count := 25) yB21Rq25 yB21Rp0

theorem yB21 : Jet.Dense.pack pos102BB 6329 35 2 1 0 =
    Jet.Dense.pack neg102BB 6329 35 2 1 0 :=
  yB21Lq0.trans ((show yB21Lv0 = yB21Rv0 by decide +kernel).trans yB21Rq0.symm)

private noncomputable def yB22Lv105 : Nat := sevenBlock! pos102BB 6329 28 2 2 105 34 0

private theorem yB22Lq105 : Jet.Dense.pack (pos102BB.drop 105) 6329 28 2 2 0 = yB22Lv105 := by decide +kernel

private noncomputable def yB22Lv70 : Nat := sevenBlock! pos102BB 6329 28 2 2 70 35 yB22Lv105

private theorem yB22Lp70 : Jet.Dense.pack ((pos102BB.drop 70).take 35) 6329 28 2 2 yB22Lv105 = yB22Lv70 := by
  decide +kernel

private theorem yB22Lq70 : Jet.Dense.pack (pos102BB.drop 70) 6329 28 2 2 0 = yB22Lv70 :=
  Jet.Dense.suffix (start := 70) (count := 35) yB22Lq105 yB22Lp70

private noncomputable def yB22Lv35 : Nat := sevenBlock! pos102BB 6329 28 2 2 35 35 yB22Lv70

private theorem yB22Lp35 : Jet.Dense.pack ((pos102BB.drop 35).take 35) 6329 28 2 2 yB22Lv70 = yB22Lv35 := by
  decide +kernel

private theorem yB22Lq35 : Jet.Dense.pack (pos102BB.drop 35) 6329 28 2 2 0 = yB22Lv35 :=
  Jet.Dense.suffix (start := 35) (count := 35) yB22Lq70 yB22Lp35

private noncomputable def yB22Lv0 : Nat := sevenBlock! pos102BB 6329 28 2 2 0 35 yB22Lv35

private theorem yB22Lp0 : Jet.Dense.pack (pos102BB.take 35) 6329 28 2 2 yB22Lv35 = yB22Lv0 := by
  decide +kernel

private theorem yB22Lq0 : Jet.Dense.pack pos102BB 6329 28 2 2 0 = yB22Lv0 :=
  Jet.Dense.first (count := 35) yB22Lq35 yB22Lp0

private noncomputable def yB22Rv111 : Nat := sevenBlock! neg102BB 6329 28 2 2 111 35 0

private theorem yB22Rq111 : Jet.Dense.pack (neg102BB.drop 111) 6329 28 2 2 0 = yB22Rv111 := by decide +kernel

private noncomputable def yB22Rv74 : Nat := sevenBlock! neg102BB 6329 28 2 2 74 37 yB22Rv111

private theorem yB22Rp74 : Jet.Dense.pack ((neg102BB.drop 74).take 37) 6329 28 2 2 yB22Rv111 = yB22Rv74 := by
  decide +kernel

private theorem yB22Rq74 : Jet.Dense.pack (neg102BB.drop 74) 6329 28 2 2 0 = yB22Rv74 :=
  Jet.Dense.suffix (start := 74) (count := 37) yB22Rq111 yB22Rp74

private noncomputable def yB22Rv37 : Nat := sevenBlock! neg102BB 6329 28 2 2 37 37 yB22Rv74

private theorem yB22Rp37 : Jet.Dense.pack ((neg102BB.drop 37).take 37) 6329 28 2 2 yB22Rv74 = yB22Rv37 := by
  decide +kernel

private theorem yB22Rq37 : Jet.Dense.pack (neg102BB.drop 37) 6329 28 2 2 0 = yB22Rv37 :=
  Jet.Dense.suffix (start := 37) (count := 37) yB22Rq74 yB22Rp37

private noncomputable def yB22Rv0 : Nat := sevenBlock! neg102BB 6329 28 2 2 0 37 yB22Rv37

private theorem yB22Rp0 : Jet.Dense.pack (neg102BB.take 37) 6329 28 2 2 yB22Rv37 = yB22Rv0 := by
  decide +kernel

private theorem yB22Rq0 : Jet.Dense.pack neg102BB 6329 28 2 2 0 = yB22Rv0 :=
  Jet.Dense.first (count := 37) yB22Rq37 yB22Rp0

theorem yB22 : Jet.Dense.pack pos102BB 6329 28 2 2 0 =
    Jet.Dense.pack neg102BB 6329 28 2 2 0 :=
  yB22Lq0.trans ((show yB22Lv0 = yB22Rv0 by decide +kernel).trans yB22Rq0.symm)

private noncomputable def yB23Lv112 : Nat := sevenBlock! pos102BB 6329 33 2 3 112 27 0

private theorem yB23Lq112 : Jet.Dense.pack (pos102BB.drop 112) 6329 33 2 3 0 = yB23Lv112 := by decide +kernel

private noncomputable def yB23Lv84 : Nat := sevenBlock! pos102BB 6329 33 2 3 84 28 yB23Lv112

private theorem yB23Lp84 : Jet.Dense.pack ((pos102BB.drop 84).take 28) 6329 33 2 3 yB23Lv112 = yB23Lv84 := by
  decide +kernel

private theorem yB23Lq84 : Jet.Dense.pack (pos102BB.drop 84) 6329 33 2 3 0 = yB23Lv84 :=
  Jet.Dense.suffix (start := 84) (count := 28) yB23Lq112 yB23Lp84

private noncomputable def yB23Lv56 : Nat := sevenBlock! pos102BB 6329 33 2 3 56 28 yB23Lv84

private theorem yB23Lp56 : Jet.Dense.pack ((pos102BB.drop 56).take 28) 6329 33 2 3 yB23Lv84 = yB23Lv56 := by
  decide +kernel

private theorem yB23Lq56 : Jet.Dense.pack (pos102BB.drop 56) 6329 33 2 3 0 = yB23Lv56 :=
  Jet.Dense.suffix (start := 56) (count := 28) yB23Lq84 yB23Lp56

private noncomputable def yB23Lv28 : Nat := sevenBlock! pos102BB 6329 33 2 3 28 28 yB23Lv56

private theorem yB23Lp28 : Jet.Dense.pack ((pos102BB.drop 28).take 28) 6329 33 2 3 yB23Lv56 = yB23Lv28 := by
  decide +kernel

private theorem yB23Lq28 : Jet.Dense.pack (pos102BB.drop 28) 6329 33 2 3 0 = yB23Lv28 :=
  Jet.Dense.suffix (start := 28) (count := 28) yB23Lq56 yB23Lp28

private noncomputable def yB23Lv0 : Nat := sevenBlock! pos102BB 6329 33 2 3 0 28 yB23Lv28

private theorem yB23Lp0 : Jet.Dense.pack (pos102BB.take 28) 6329 33 2 3 yB23Lv28 = yB23Lv0 := by
  decide +kernel

private theorem yB23Lq0 : Jet.Dense.pack pos102BB 6329 33 2 3 0 = yB23Lv0 :=
  Jet.Dense.first (count := 28) yB23Lq28 yB23Lp0

private noncomputable def yB23Rv120 : Nat := sevenBlock! neg102BB 6329 33 2 3 120 26 0

private theorem yB23Rq120 : Jet.Dense.pack (neg102BB.drop 120) 6329 33 2 3 0 = yB23Rv120 := by decide +kernel

private noncomputable def yB23Rv90 : Nat := sevenBlock! neg102BB 6329 33 2 3 90 30 yB23Rv120

private theorem yB23Rp90 : Jet.Dense.pack ((neg102BB.drop 90).take 30) 6329 33 2 3 yB23Rv120 = yB23Rv90 := by
  decide +kernel

private theorem yB23Rq90 : Jet.Dense.pack (neg102BB.drop 90) 6329 33 2 3 0 = yB23Rv90 :=
  Jet.Dense.suffix (start := 90) (count := 30) yB23Rq120 yB23Rp90

private noncomputable def yB23Rv60 : Nat := sevenBlock! neg102BB 6329 33 2 3 60 30 yB23Rv90

private theorem yB23Rp60 : Jet.Dense.pack ((neg102BB.drop 60).take 30) 6329 33 2 3 yB23Rv90 = yB23Rv60 := by
  decide +kernel

private theorem yB23Rq60 : Jet.Dense.pack (neg102BB.drop 60) 6329 33 2 3 0 = yB23Rv60 :=
  Jet.Dense.suffix (start := 60) (count := 30) yB23Rq90 yB23Rp60

private noncomputable def yB23Rv30 : Nat := sevenBlock! neg102BB 6329 33 2 3 30 30 yB23Rv60

private theorem yB23Rp30 : Jet.Dense.pack ((neg102BB.drop 30).take 30) 6329 33 2 3 yB23Rv60 = yB23Rv30 := by
  decide +kernel

private theorem yB23Rq30 : Jet.Dense.pack (neg102BB.drop 30) 6329 33 2 3 0 = yB23Rv30 :=
  Jet.Dense.suffix (start := 30) (count := 30) yB23Rq60 yB23Rp30

private noncomputable def yB23Rv0 : Nat := sevenBlock! neg102BB 6329 33 2 3 0 30 yB23Rv30

private theorem yB23Rp0 : Jet.Dense.pack (neg102BB.take 30) 6329 33 2 3 yB23Rv30 = yB23Rv0 := by
  decide +kernel

private theorem yB23Rq0 : Jet.Dense.pack neg102BB 6329 33 2 3 0 = yB23Rv0 :=
  Jet.Dense.first (count := 30) yB23Rq30 yB23Rp0

theorem yB23 : Jet.Dense.pack pos102BB 6329 33 2 3 0 =
    Jet.Dense.pack neg102BB 6329 33 2 3 0 :=
  yB23Lq0.trans ((show yB23Lv0 = yB23Rv0 by decide +kernel).trans yB23Rq0.symm)

private noncomputable def yB24Lv112 : Nat := sevenBlock! pos102BB 6329 34 2 4 112 27 0

private theorem yB24Lq112 : Jet.Dense.pack (pos102BB.drop 112) 6329 34 2 4 0 = yB24Lv112 := by decide +kernel

private noncomputable def yB24Lv84 : Nat := sevenBlock! pos102BB 6329 34 2 4 84 28 yB24Lv112

private theorem yB24Lp84 : Jet.Dense.pack ((pos102BB.drop 84).take 28) 6329 34 2 4 yB24Lv112 = yB24Lv84 := by
  decide +kernel

private theorem yB24Lq84 : Jet.Dense.pack (pos102BB.drop 84) 6329 34 2 4 0 = yB24Lv84 :=
  Jet.Dense.suffix (start := 84) (count := 28) yB24Lq112 yB24Lp84

private noncomputable def yB24Lv56 : Nat := sevenBlock! pos102BB 6329 34 2 4 56 28 yB24Lv84

private theorem yB24Lp56 : Jet.Dense.pack ((pos102BB.drop 56).take 28) 6329 34 2 4 yB24Lv84 = yB24Lv56 := by
  decide +kernel

private theorem yB24Lq56 : Jet.Dense.pack (pos102BB.drop 56) 6329 34 2 4 0 = yB24Lv56 :=
  Jet.Dense.suffix (start := 56) (count := 28) yB24Lq84 yB24Lp56

private noncomputable def yB24Lv28 : Nat := sevenBlock! pos102BB 6329 34 2 4 28 28 yB24Lv56

private theorem yB24Lp28 : Jet.Dense.pack ((pos102BB.drop 28).take 28) 6329 34 2 4 yB24Lv56 = yB24Lv28 := by
  decide +kernel

private theorem yB24Lq28 : Jet.Dense.pack (pos102BB.drop 28) 6329 34 2 4 0 = yB24Lv28 :=
  Jet.Dense.suffix (start := 28) (count := 28) yB24Lq56 yB24Lp28

private noncomputable def yB24Lv0 : Nat := sevenBlock! pos102BB 6329 34 2 4 0 28 yB24Lv28

private theorem yB24Lp0 : Jet.Dense.pack (pos102BB.take 28) 6329 34 2 4 yB24Lv28 = yB24Lv0 := by
  decide +kernel

private theorem yB24Lq0 : Jet.Dense.pack pos102BB 6329 34 2 4 0 = yB24Lv0 :=
  Jet.Dense.first (count := 28) yB24Lq28 yB24Lp0

private noncomputable def yB24Rv125 : Nat := sevenBlock! neg102BB 6329 34 2 4 125 21 0

private theorem yB24Rq125 : Jet.Dense.pack (neg102BB.drop 125) 6329 34 2 4 0 = yB24Rv125 := by decide +kernel

private noncomputable def yB24Rv100 : Nat := sevenBlock! neg102BB 6329 34 2 4 100 25 yB24Rv125

private theorem yB24Rp100 : Jet.Dense.pack ((neg102BB.drop 100).take 25) 6329 34 2 4 yB24Rv125 = yB24Rv100 := by
  decide +kernel

private theorem yB24Rq100 : Jet.Dense.pack (neg102BB.drop 100) 6329 34 2 4 0 = yB24Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yB24Rq125 yB24Rp100

private noncomputable def yB24Rv75 : Nat := sevenBlock! neg102BB 6329 34 2 4 75 25 yB24Rv100

private theorem yB24Rp75 : Jet.Dense.pack ((neg102BB.drop 75).take 25) 6329 34 2 4 yB24Rv100 = yB24Rv75 := by
  decide +kernel

private theorem yB24Rq75 : Jet.Dense.pack (neg102BB.drop 75) 6329 34 2 4 0 = yB24Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yB24Rq100 yB24Rp75

private noncomputable def yB24Rv50 : Nat := sevenBlock! neg102BB 6329 34 2 4 50 25 yB24Rv75

private theorem yB24Rp50 : Jet.Dense.pack ((neg102BB.drop 50).take 25) 6329 34 2 4 yB24Rv75 = yB24Rv50 := by
  decide +kernel

private theorem yB24Rq50 : Jet.Dense.pack (neg102BB.drop 50) 6329 34 2 4 0 = yB24Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yB24Rq75 yB24Rp50

private noncomputable def yB24Rv25 : Nat := sevenBlock! neg102BB 6329 34 2 4 25 25 yB24Rv50

private theorem yB24Rp25 : Jet.Dense.pack ((neg102BB.drop 25).take 25) 6329 34 2 4 yB24Rv50 = yB24Rv25 := by
  decide +kernel

private theorem yB24Rq25 : Jet.Dense.pack (neg102BB.drop 25) 6329 34 2 4 0 = yB24Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yB24Rq50 yB24Rp25

private noncomputable def yB24Rv0 : Nat := sevenBlock! neg102BB 6329 34 2 4 0 25 yB24Rv25

private theorem yB24Rp0 : Jet.Dense.pack (neg102BB.take 25) 6329 34 2 4 yB24Rv25 = yB24Rv0 := by
  decide +kernel

private theorem yB24Rq0 : Jet.Dense.pack neg102BB 6329 34 2 4 0 = yB24Rv0 :=
  Jet.Dense.first (count := 25) yB24Rq25 yB24Rp0

theorem yB24 : Jet.Dense.pack pos102BB 6329 34 2 4 0 =
    Jet.Dense.pack neg102BB 6329 34 2 4 0 :=
  yB24Lq0.trans ((show yB24Lv0 = yB24Rv0 by decide +kernel).trans yB24Rq0.symm)

private noncomputable def yB30Lv120 : Nat := sevenBlock! pos102BB 6329 37 3 0 120 19 0

private theorem yB30Lq120 : Jet.Dense.pack (pos102BB.drop 120) 6329 37 3 0 0 = yB30Lv120 := by decide +kernel

private noncomputable def yB30Lv96 : Nat := sevenBlock! pos102BB 6329 37 3 0 96 24 yB30Lv120

private theorem yB30Lp96 : Jet.Dense.pack ((pos102BB.drop 96).take 24) 6329 37 3 0 yB30Lv120 = yB30Lv96 := by
  decide +kernel

private theorem yB30Lq96 : Jet.Dense.pack (pos102BB.drop 96) 6329 37 3 0 0 = yB30Lv96 :=
  Jet.Dense.suffix (start := 96) (count := 24) yB30Lq120 yB30Lp96

private noncomputable def yB30Lv72 : Nat := sevenBlock! pos102BB 6329 37 3 0 72 24 yB30Lv96

private theorem yB30Lp72 : Jet.Dense.pack ((pos102BB.drop 72).take 24) 6329 37 3 0 yB30Lv96 = yB30Lv72 := by
  decide +kernel

private theorem yB30Lq72 : Jet.Dense.pack (pos102BB.drop 72) 6329 37 3 0 0 = yB30Lv72 :=
  Jet.Dense.suffix (start := 72) (count := 24) yB30Lq96 yB30Lp72

private noncomputable def yB30Lv48 : Nat := sevenBlock! pos102BB 6329 37 3 0 48 24 yB30Lv72

private theorem yB30Lp48 : Jet.Dense.pack ((pos102BB.drop 48).take 24) 6329 37 3 0 yB30Lv72 = yB30Lv48 := by
  decide +kernel

private theorem yB30Lq48 : Jet.Dense.pack (pos102BB.drop 48) 6329 37 3 0 0 = yB30Lv48 :=
  Jet.Dense.suffix (start := 48) (count := 24) yB30Lq72 yB30Lp48

private noncomputable def yB30Lv24 : Nat := sevenBlock! pos102BB 6329 37 3 0 24 24 yB30Lv48

private theorem yB30Lp24 : Jet.Dense.pack ((pos102BB.drop 24).take 24) 6329 37 3 0 yB30Lv48 = yB30Lv24 := by
  decide +kernel

private theorem yB30Lq24 : Jet.Dense.pack (pos102BB.drop 24) 6329 37 3 0 0 = yB30Lv24 :=
  Jet.Dense.suffix (start := 24) (count := 24) yB30Lq48 yB30Lp24

private noncomputable def yB30Lv0 : Nat := sevenBlock! pos102BB 6329 37 3 0 0 24 yB30Lv24

private theorem yB30Lp0 : Jet.Dense.pack (pos102BB.take 24) 6329 37 3 0 yB30Lv24 = yB30Lv0 := by
  decide +kernel

private theorem yB30Lq0 : Jet.Dense.pack pos102BB 6329 37 3 0 0 = yB30Lv0 :=
  Jet.Dense.first (count := 24) yB30Lq24 yB30Lp0

private noncomputable def yB30Rv125 : Nat := sevenBlock! neg102BB 6329 37 3 0 125 21 0

private theorem yB30Rq125 : Jet.Dense.pack (neg102BB.drop 125) 6329 37 3 0 0 = yB30Rv125 := by decide +kernel

private noncomputable def yB30Rv100 : Nat := sevenBlock! neg102BB 6329 37 3 0 100 25 yB30Rv125

private theorem yB30Rp100 : Jet.Dense.pack ((neg102BB.drop 100).take 25) 6329 37 3 0 yB30Rv125 = yB30Rv100 := by
  decide +kernel

private theorem yB30Rq100 : Jet.Dense.pack (neg102BB.drop 100) 6329 37 3 0 0 = yB30Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yB30Rq125 yB30Rp100

private noncomputable def yB30Rv75 : Nat := sevenBlock! neg102BB 6329 37 3 0 75 25 yB30Rv100

private theorem yB30Rp75 : Jet.Dense.pack ((neg102BB.drop 75).take 25) 6329 37 3 0 yB30Rv100 = yB30Rv75 := by
  decide +kernel

private theorem yB30Rq75 : Jet.Dense.pack (neg102BB.drop 75) 6329 37 3 0 0 = yB30Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yB30Rq100 yB30Rp75

private noncomputable def yB30Rv50 : Nat := sevenBlock! neg102BB 6329 37 3 0 50 25 yB30Rv75

private theorem yB30Rp50 : Jet.Dense.pack ((neg102BB.drop 50).take 25) 6329 37 3 0 yB30Rv75 = yB30Rv50 := by
  decide +kernel

private theorem yB30Rq50 : Jet.Dense.pack (neg102BB.drop 50) 6329 37 3 0 0 = yB30Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yB30Rq75 yB30Rp50

private noncomputable def yB30Rv25 : Nat := sevenBlock! neg102BB 6329 37 3 0 25 25 yB30Rv50

private theorem yB30Rp25 : Jet.Dense.pack ((neg102BB.drop 25).take 25) 6329 37 3 0 yB30Rv50 = yB30Rv25 := by
  decide +kernel

private theorem yB30Rq25 : Jet.Dense.pack (neg102BB.drop 25) 6329 37 3 0 0 = yB30Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yB30Rq50 yB30Rp25

private noncomputable def yB30Rv0 : Nat := sevenBlock! neg102BB 6329 37 3 0 0 25 yB30Rv25

private theorem yB30Rp0 : Jet.Dense.pack (neg102BB.take 25) 6329 37 3 0 yB30Rv25 = yB30Rv0 := by
  decide +kernel

private theorem yB30Rq0 : Jet.Dense.pack neg102BB 6329 37 3 0 0 = yB30Rv0 :=
  Jet.Dense.first (count := 25) yB30Rq25 yB30Rp0

theorem yB30 : Jet.Dense.pack pos102BB 6329 37 3 0 0 =
    Jet.Dense.pack neg102BB 6329 37 3 0 0 :=
  yB30Lq0.trans ((show yB30Lv0 = yB30Rv0 by decide +kernel).trans yB30Rq0.symm)

private noncomputable def yB31Lv112 : Nat := sevenBlock! pos102BB 6329 32 3 1 112 27 0

private theorem yB31Lq112 : Jet.Dense.pack (pos102BB.drop 112) 6329 32 3 1 0 = yB31Lv112 := by decide +kernel

private noncomputable def yB31Lv84 : Nat := sevenBlock! pos102BB 6329 32 3 1 84 28 yB31Lv112

private theorem yB31Lp84 : Jet.Dense.pack ((pos102BB.drop 84).take 28) 6329 32 3 1 yB31Lv112 = yB31Lv84 := by
  decide +kernel

private theorem yB31Lq84 : Jet.Dense.pack (pos102BB.drop 84) 6329 32 3 1 0 = yB31Lv84 :=
  Jet.Dense.suffix (start := 84) (count := 28) yB31Lq112 yB31Lp84

private noncomputable def yB31Lv56 : Nat := sevenBlock! pos102BB 6329 32 3 1 56 28 yB31Lv84

private theorem yB31Lp56 : Jet.Dense.pack ((pos102BB.drop 56).take 28) 6329 32 3 1 yB31Lv84 = yB31Lv56 := by
  decide +kernel

private theorem yB31Lq56 : Jet.Dense.pack (pos102BB.drop 56) 6329 32 3 1 0 = yB31Lv56 :=
  Jet.Dense.suffix (start := 56) (count := 28) yB31Lq84 yB31Lp56

private noncomputable def yB31Lv28 : Nat := sevenBlock! pos102BB 6329 32 3 1 28 28 yB31Lv56

private theorem yB31Lp28 : Jet.Dense.pack ((pos102BB.drop 28).take 28) 6329 32 3 1 yB31Lv56 = yB31Lv28 := by
  decide +kernel

private theorem yB31Lq28 : Jet.Dense.pack (pos102BB.drop 28) 6329 32 3 1 0 = yB31Lv28 :=
  Jet.Dense.suffix (start := 28) (count := 28) yB31Lq56 yB31Lp28

private noncomputable def yB31Lv0 : Nat := sevenBlock! pos102BB 6329 32 3 1 0 28 yB31Lv28

private theorem yB31Lp0 : Jet.Dense.pack (pos102BB.take 28) 6329 32 3 1 yB31Lv28 = yB31Lv0 := by
  decide +kernel

private theorem yB31Lq0 : Jet.Dense.pack pos102BB 6329 32 3 1 0 = yB31Lv0 :=
  Jet.Dense.first (count := 28) yB31Lq28 yB31Lp0

private noncomputable def yB31Rv120 : Nat := sevenBlock! neg102BB 6329 32 3 1 120 26 0

private theorem yB31Rq120 : Jet.Dense.pack (neg102BB.drop 120) 6329 32 3 1 0 = yB31Rv120 := by decide +kernel

private noncomputable def yB31Rv90 : Nat := sevenBlock! neg102BB 6329 32 3 1 90 30 yB31Rv120

private theorem yB31Rp90 : Jet.Dense.pack ((neg102BB.drop 90).take 30) 6329 32 3 1 yB31Rv120 = yB31Rv90 := by
  decide +kernel

private theorem yB31Rq90 : Jet.Dense.pack (neg102BB.drop 90) 6329 32 3 1 0 = yB31Rv90 :=
  Jet.Dense.suffix (start := 90) (count := 30) yB31Rq120 yB31Rp90

private noncomputable def yB31Rv60 : Nat := sevenBlock! neg102BB 6329 32 3 1 60 30 yB31Rv90

private theorem yB31Rp60 : Jet.Dense.pack ((neg102BB.drop 60).take 30) 6329 32 3 1 yB31Rv90 = yB31Rv60 := by
  decide +kernel

private theorem yB31Rq60 : Jet.Dense.pack (neg102BB.drop 60) 6329 32 3 1 0 = yB31Rv60 :=
  Jet.Dense.suffix (start := 60) (count := 30) yB31Rq90 yB31Rp60

private noncomputable def yB31Rv30 : Nat := sevenBlock! neg102BB 6329 32 3 1 30 30 yB31Rv60

private theorem yB31Rp30 : Jet.Dense.pack ((neg102BB.drop 30).take 30) 6329 32 3 1 yB31Rv60 = yB31Rv30 := by
  decide +kernel

private theorem yB31Rq30 : Jet.Dense.pack (neg102BB.drop 30) 6329 32 3 1 0 = yB31Rv30 :=
  Jet.Dense.suffix (start := 30) (count := 30) yB31Rq60 yB31Rp30

private noncomputable def yB31Rv0 : Nat := sevenBlock! neg102BB 6329 32 3 1 0 30 yB31Rv30

private theorem yB31Rp0 : Jet.Dense.pack (neg102BB.take 30) 6329 32 3 1 yB31Rv30 = yB31Rv0 := by
  decide +kernel

private theorem yB31Rq0 : Jet.Dense.pack neg102BB 6329 32 3 1 0 = yB31Rv0 :=
  Jet.Dense.first (count := 30) yB31Rq30 yB31Rp0

theorem yB31 : Jet.Dense.pack pos102BB 6329 32 3 1 0 =
    Jet.Dense.pack neg102BB 6329 32 3 1 0 :=
  yB31Lq0.trans ((show yB31Lv0 = yB31Rv0 by decide +kernel).trans yB31Rq0.symm)

private noncomputable def yB32Lv112 : Nat := sevenBlock! pos102BB 6329 33 3 2 112 27 0

private theorem yB32Lq112 : Jet.Dense.pack (pos102BB.drop 112) 6329 33 3 2 0 = yB32Lv112 := by decide +kernel

private noncomputable def yB32Lv84 : Nat := sevenBlock! pos102BB 6329 33 3 2 84 28 yB32Lv112

private theorem yB32Lp84 : Jet.Dense.pack ((pos102BB.drop 84).take 28) 6329 33 3 2 yB32Lv112 = yB32Lv84 := by
  decide +kernel

private theorem yB32Lq84 : Jet.Dense.pack (pos102BB.drop 84) 6329 33 3 2 0 = yB32Lv84 :=
  Jet.Dense.suffix (start := 84) (count := 28) yB32Lq112 yB32Lp84

private noncomputable def yB32Lv56 : Nat := sevenBlock! pos102BB 6329 33 3 2 56 28 yB32Lv84

private theorem yB32Lp56 : Jet.Dense.pack ((pos102BB.drop 56).take 28) 6329 33 3 2 yB32Lv84 = yB32Lv56 := by
  decide +kernel

private theorem yB32Lq56 : Jet.Dense.pack (pos102BB.drop 56) 6329 33 3 2 0 = yB32Lv56 :=
  Jet.Dense.suffix (start := 56) (count := 28) yB32Lq84 yB32Lp56

private noncomputable def yB32Lv28 : Nat := sevenBlock! pos102BB 6329 33 3 2 28 28 yB32Lv56

private theorem yB32Lp28 : Jet.Dense.pack ((pos102BB.drop 28).take 28) 6329 33 3 2 yB32Lv56 = yB32Lv28 := by
  decide +kernel

private theorem yB32Lq28 : Jet.Dense.pack (pos102BB.drop 28) 6329 33 3 2 0 = yB32Lv28 :=
  Jet.Dense.suffix (start := 28) (count := 28) yB32Lq56 yB32Lp28

private noncomputable def yB32Lv0 : Nat := sevenBlock! pos102BB 6329 33 3 2 0 28 yB32Lv28

private theorem yB32Lp0 : Jet.Dense.pack (pos102BB.take 28) 6329 33 3 2 yB32Lv28 = yB32Lv0 := by
  decide +kernel

private theorem yB32Lq0 : Jet.Dense.pack pos102BB 6329 33 3 2 0 = yB32Lv0 :=
  Jet.Dense.first (count := 28) yB32Lq28 yB32Lp0

private noncomputable def yB32Rv120 : Nat := sevenBlock! neg102BB 6329 33 3 2 120 26 0

private theorem yB32Rq120 : Jet.Dense.pack (neg102BB.drop 120) 6329 33 3 2 0 = yB32Rv120 := by decide +kernel

private noncomputable def yB32Rv90 : Nat := sevenBlock! neg102BB 6329 33 3 2 90 30 yB32Rv120

private theorem yB32Rp90 : Jet.Dense.pack ((neg102BB.drop 90).take 30) 6329 33 3 2 yB32Rv120 = yB32Rv90 := by
  decide +kernel

private theorem yB32Rq90 : Jet.Dense.pack (neg102BB.drop 90) 6329 33 3 2 0 = yB32Rv90 :=
  Jet.Dense.suffix (start := 90) (count := 30) yB32Rq120 yB32Rp90

private noncomputable def yB32Rv60 : Nat := sevenBlock! neg102BB 6329 33 3 2 60 30 yB32Rv90

private theorem yB32Rp60 : Jet.Dense.pack ((neg102BB.drop 60).take 30) 6329 33 3 2 yB32Rv90 = yB32Rv60 := by
  decide +kernel

private theorem yB32Rq60 : Jet.Dense.pack (neg102BB.drop 60) 6329 33 3 2 0 = yB32Rv60 :=
  Jet.Dense.suffix (start := 60) (count := 30) yB32Rq90 yB32Rp60

private noncomputable def yB32Rv30 : Nat := sevenBlock! neg102BB 6329 33 3 2 30 30 yB32Rv60

private theorem yB32Rp30 : Jet.Dense.pack ((neg102BB.drop 30).take 30) 6329 33 3 2 yB32Rv60 = yB32Rv30 := by
  decide +kernel

private theorem yB32Rq30 : Jet.Dense.pack (neg102BB.drop 30) 6329 33 3 2 0 = yB32Rv30 :=
  Jet.Dense.suffix (start := 30) (count := 30) yB32Rq60 yB32Rp30

private noncomputable def yB32Rv0 : Nat := sevenBlock! neg102BB 6329 33 3 2 0 30 yB32Rv30

private theorem yB32Rp0 : Jet.Dense.pack (neg102BB.take 30) 6329 33 3 2 yB32Rv30 = yB32Rv0 := by
  decide +kernel

private theorem yB32Rq0 : Jet.Dense.pack neg102BB 6329 33 3 2 0 = yB32Rv0 :=
  Jet.Dense.first (count := 30) yB32Rq30 yB32Rp0

theorem yB32 : Jet.Dense.pack pos102BB 6329 33 3 2 0 =
    Jet.Dense.pack neg102BB 6329 33 3 2 0 :=
  yB32Lq0.trans ((show yB32Lv0 = yB32Rv0 by decide +kernel).trans yB32Rq0.symm)

private noncomputable def yB33Lv126 : Nat := sevenBlock! pos102BB 6329 42 3 3 126 13 0

private theorem yB33Lq126 : Jet.Dense.pack (pos102BB.drop 126) 6329 42 3 3 0 = yB33Lv126 := by decide +kernel

private noncomputable def yB33Lv108 : Nat := sevenBlock! pos102BB 6329 42 3 3 108 18 yB33Lv126

private theorem yB33Lp108 : Jet.Dense.pack ((pos102BB.drop 108).take 18) 6329 42 3 3 yB33Lv126 = yB33Lv108 := by
  decide +kernel

private theorem yB33Lq108 : Jet.Dense.pack (pos102BB.drop 108) 6329 42 3 3 0 = yB33Lv108 :=
  Jet.Dense.suffix (start := 108) (count := 18) yB33Lq126 yB33Lp108

private noncomputable def yB33Lv90 : Nat := sevenBlock! pos102BB 6329 42 3 3 90 18 yB33Lv108

private theorem yB33Lp90 : Jet.Dense.pack ((pos102BB.drop 90).take 18) 6329 42 3 3 yB33Lv108 = yB33Lv90 := by
  decide +kernel

private theorem yB33Lq90 : Jet.Dense.pack (pos102BB.drop 90) 6329 42 3 3 0 = yB33Lv90 :=
  Jet.Dense.suffix (start := 90) (count := 18) yB33Lq108 yB33Lp90

private noncomputable def yB33Lv72 : Nat := sevenBlock! pos102BB 6329 42 3 3 72 18 yB33Lv90

private theorem yB33Lp72 : Jet.Dense.pack ((pos102BB.drop 72).take 18) 6329 42 3 3 yB33Lv90 = yB33Lv72 := by
  decide +kernel

private theorem yB33Lq72 : Jet.Dense.pack (pos102BB.drop 72) 6329 42 3 3 0 = yB33Lv72 :=
  Jet.Dense.suffix (start := 72) (count := 18) yB33Lq90 yB33Lp72

private noncomputable def yB33Lv54 : Nat := sevenBlock! pos102BB 6329 42 3 3 54 18 yB33Lv72

private theorem yB33Lp54 : Jet.Dense.pack ((pos102BB.drop 54).take 18) 6329 42 3 3 yB33Lv72 = yB33Lv54 := by
  decide +kernel

private theorem yB33Lq54 : Jet.Dense.pack (pos102BB.drop 54) 6329 42 3 3 0 = yB33Lv54 :=
  Jet.Dense.suffix (start := 54) (count := 18) yB33Lq72 yB33Lp54

private noncomputable def yB33Lv36 : Nat := sevenBlock! pos102BB 6329 42 3 3 36 18 yB33Lv54

private theorem yB33Lp36 : Jet.Dense.pack ((pos102BB.drop 36).take 18) 6329 42 3 3 yB33Lv54 = yB33Lv36 := by
  decide +kernel

private theorem yB33Lq36 : Jet.Dense.pack (pos102BB.drop 36) 6329 42 3 3 0 = yB33Lv36 :=
  Jet.Dense.suffix (start := 36) (count := 18) yB33Lq54 yB33Lp36

private noncomputable def yB33Lv18 : Nat := sevenBlock! pos102BB 6329 42 3 3 18 18 yB33Lv36

private theorem yB33Lp18 : Jet.Dense.pack ((pos102BB.drop 18).take 18) 6329 42 3 3 yB33Lv36 = yB33Lv18 := by
  decide +kernel

private theorem yB33Lq18 : Jet.Dense.pack (pos102BB.drop 18) 6329 42 3 3 0 = yB33Lv18 :=
  Jet.Dense.suffix (start := 18) (count := 18) yB33Lq36 yB33Lp18

private noncomputable def yB33Lv0 : Nat := sevenBlock! pos102BB 6329 42 3 3 0 18 yB33Lv18

private theorem yB33Lp0 : Jet.Dense.pack (pos102BB.take 18) 6329 42 3 3 yB33Lv18 = yB33Lv0 := by
  decide +kernel

private theorem yB33Lq0 : Jet.Dense.pack pos102BB 6329 42 3 3 0 = yB33Lv0 :=
  Jet.Dense.first (count := 18) yB33Lq18 yB33Lp0

private noncomputable def yB33Rv133 : Nat := sevenBlock! neg102BB 6329 42 3 3 133 13 0

private theorem yB33Rq133 : Jet.Dense.pack (neg102BB.drop 133) 6329 42 3 3 0 = yB33Rv133 := by decide +kernel

private noncomputable def yB33Rv114 : Nat := sevenBlock! neg102BB 6329 42 3 3 114 19 yB33Rv133

private theorem yB33Rp114 : Jet.Dense.pack ((neg102BB.drop 114).take 19) 6329 42 3 3 yB33Rv133 = yB33Rv114 := by
  decide +kernel

private theorem yB33Rq114 : Jet.Dense.pack (neg102BB.drop 114) 6329 42 3 3 0 = yB33Rv114 :=
  Jet.Dense.suffix (start := 114) (count := 19) yB33Rq133 yB33Rp114

private noncomputable def yB33Rv95 : Nat := sevenBlock! neg102BB 6329 42 3 3 95 19 yB33Rv114

private theorem yB33Rp95 : Jet.Dense.pack ((neg102BB.drop 95).take 19) 6329 42 3 3 yB33Rv114 = yB33Rv95 := by
  decide +kernel

private theorem yB33Rq95 : Jet.Dense.pack (neg102BB.drop 95) 6329 42 3 3 0 = yB33Rv95 :=
  Jet.Dense.suffix (start := 95) (count := 19) yB33Rq114 yB33Rp95

private noncomputable def yB33Rv76 : Nat := sevenBlock! neg102BB 6329 42 3 3 76 19 yB33Rv95

private theorem yB33Rp76 : Jet.Dense.pack ((neg102BB.drop 76).take 19) 6329 42 3 3 yB33Rv95 = yB33Rv76 := by
  decide +kernel

private theorem yB33Rq76 : Jet.Dense.pack (neg102BB.drop 76) 6329 42 3 3 0 = yB33Rv76 :=
  Jet.Dense.suffix (start := 76) (count := 19) yB33Rq95 yB33Rp76

private noncomputable def yB33Rv57 : Nat := sevenBlock! neg102BB 6329 42 3 3 57 19 yB33Rv76

private theorem yB33Rp57 : Jet.Dense.pack ((neg102BB.drop 57).take 19) 6329 42 3 3 yB33Rv76 = yB33Rv57 := by
  decide +kernel

private theorem yB33Rq57 : Jet.Dense.pack (neg102BB.drop 57) 6329 42 3 3 0 = yB33Rv57 :=
  Jet.Dense.suffix (start := 57) (count := 19) yB33Rq76 yB33Rp57

private noncomputable def yB33Rv38 : Nat := sevenBlock! neg102BB 6329 42 3 3 38 19 yB33Rv57

private theorem yB33Rp38 : Jet.Dense.pack ((neg102BB.drop 38).take 19) 6329 42 3 3 yB33Rv57 = yB33Rv38 := by
  decide +kernel

private theorem yB33Rq38 : Jet.Dense.pack (neg102BB.drop 38) 6329 42 3 3 0 = yB33Rv38 :=
  Jet.Dense.suffix (start := 38) (count := 19) yB33Rq57 yB33Rp38

private noncomputable def yB33Rv19 : Nat := sevenBlock! neg102BB 6329 42 3 3 19 19 yB33Rv38

private theorem yB33Rp19 : Jet.Dense.pack ((neg102BB.drop 19).take 19) 6329 42 3 3 yB33Rv38 = yB33Rv19 := by
  decide +kernel

private theorem yB33Rq19 : Jet.Dense.pack (neg102BB.drop 19) 6329 42 3 3 0 = yB33Rv19 :=
  Jet.Dense.suffix (start := 19) (count := 19) yB33Rq38 yB33Rp19

private noncomputable def yB33Rv0 : Nat := sevenBlock! neg102BB 6329 42 3 3 0 19 yB33Rv19

private theorem yB33Rp0 : Jet.Dense.pack (neg102BB.take 19) 6329 42 3 3 yB33Rv19 = yB33Rv0 := by
  decide +kernel

private theorem yB33Rq0 : Jet.Dense.pack neg102BB 6329 42 3 3 0 = yB33Rv0 :=
  Jet.Dense.first (count := 19) yB33Rq19 yB33Rp0

theorem yB33 : Jet.Dense.pack pos102BB 6329 42 3 3 0 =
    Jet.Dense.pack neg102BB 6329 42 3 3 0 :=
  yB33Lq0.trans ((show yB33Lv0 = yB33Rv0 by decide +kernel).trans yB33Rq0.symm)

end Erdos699.Seven
