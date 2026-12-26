module

public import Erdos699.SevenJet102BA2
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

private noncomputable def yB00Lv120 : Nat := sevenBlock! pos102BB 6329 40 0 0 120 19 0

private theorem yB00Lq120 : Jet.Dense.pack (pos102BB.drop 120) 6329 40 0 0 0 = yB00Lv120 := by decide +kernel

private noncomputable def yB00Lv100 : Nat := sevenBlock! pos102BB 6329 40 0 0 100 20 yB00Lv120

private theorem yB00Lp100 : Jet.Dense.pack ((pos102BB.drop 100).take 20) 6329 40 0 0 yB00Lv120 = yB00Lv100 := by
  decide +kernel

private theorem yB00Lq100 : Jet.Dense.pack (pos102BB.drop 100) 6329 40 0 0 0 = yB00Lv100 :=
  Jet.Dense.suffix (start := 100) (count := 20) yB00Lq120 yB00Lp100

private noncomputable def yB00Lv80 : Nat := sevenBlock! pos102BB 6329 40 0 0 80 20 yB00Lv100

private theorem yB00Lp80 : Jet.Dense.pack ((pos102BB.drop 80).take 20) 6329 40 0 0 yB00Lv100 = yB00Lv80 := by
  decide +kernel

private theorem yB00Lq80 : Jet.Dense.pack (pos102BB.drop 80) 6329 40 0 0 0 = yB00Lv80 :=
  Jet.Dense.suffix (start := 80) (count := 20) yB00Lq100 yB00Lp80

private noncomputable def yB00Lv60 : Nat := sevenBlock! pos102BB 6329 40 0 0 60 20 yB00Lv80

private theorem yB00Lp60 : Jet.Dense.pack ((pos102BB.drop 60).take 20) 6329 40 0 0 yB00Lv80 = yB00Lv60 := by
  decide +kernel

private theorem yB00Lq60 : Jet.Dense.pack (pos102BB.drop 60) 6329 40 0 0 0 = yB00Lv60 :=
  Jet.Dense.suffix (start := 60) (count := 20) yB00Lq80 yB00Lp60

private noncomputable def yB00Lv40 : Nat := sevenBlock! pos102BB 6329 40 0 0 40 20 yB00Lv60

private theorem yB00Lp40 : Jet.Dense.pack ((pos102BB.drop 40).take 20) 6329 40 0 0 yB00Lv60 = yB00Lv40 := by
  decide +kernel

private theorem yB00Lq40 : Jet.Dense.pack (pos102BB.drop 40) 6329 40 0 0 0 = yB00Lv40 :=
  Jet.Dense.suffix (start := 40) (count := 20) yB00Lq60 yB00Lp40

private noncomputable def yB00Lv20 : Nat := sevenBlock! pos102BB 6329 40 0 0 20 20 yB00Lv40

private theorem yB00Lp20 : Jet.Dense.pack ((pos102BB.drop 20).take 20) 6329 40 0 0 yB00Lv40 = yB00Lv20 := by
  decide +kernel

private theorem yB00Lq20 : Jet.Dense.pack (pos102BB.drop 20) 6329 40 0 0 0 = yB00Lv20 :=
  Jet.Dense.suffix (start := 20) (count := 20) yB00Lq40 yB00Lp20

private noncomputable def yB00Lv0 : Nat := sevenBlock! pos102BB 6329 40 0 0 0 20 yB00Lv20

private theorem yB00Lp0 : Jet.Dense.pack (pos102BB.take 20) 6329 40 0 0 yB00Lv20 = yB00Lv0 := by
  decide +kernel

private theorem yB00Lq0 : Jet.Dense.pack pos102BB 6329 40 0 0 0 = yB00Lv0 :=
  Jet.Dense.first (count := 20) yB00Lq20 yB00Lp0

private noncomputable def yB00Rv126 : Nat := sevenBlock! neg102BB 6329 40 0 0 126 20 0

private theorem yB00Rq126 : Jet.Dense.pack (neg102BB.drop 126) 6329 40 0 0 0 = yB00Rv126 := by decide +kernel

private noncomputable def yB00Rv105 : Nat := sevenBlock! neg102BB 6329 40 0 0 105 21 yB00Rv126

private theorem yB00Rp105 : Jet.Dense.pack ((neg102BB.drop 105).take 21) 6329 40 0 0 yB00Rv126 = yB00Rv105 := by
  decide +kernel

private theorem yB00Rq105 : Jet.Dense.pack (neg102BB.drop 105) 6329 40 0 0 0 = yB00Rv105 :=
  Jet.Dense.suffix (start := 105) (count := 21) yB00Rq126 yB00Rp105

private noncomputable def yB00Rv84 : Nat := sevenBlock! neg102BB 6329 40 0 0 84 21 yB00Rv105

private theorem yB00Rp84 : Jet.Dense.pack ((neg102BB.drop 84).take 21) 6329 40 0 0 yB00Rv105 = yB00Rv84 := by
  decide +kernel

private theorem yB00Rq84 : Jet.Dense.pack (neg102BB.drop 84) 6329 40 0 0 0 = yB00Rv84 :=
  Jet.Dense.suffix (start := 84) (count := 21) yB00Rq105 yB00Rp84

private noncomputable def yB00Rv63 : Nat := sevenBlock! neg102BB 6329 40 0 0 63 21 yB00Rv84

private theorem yB00Rp63 : Jet.Dense.pack ((neg102BB.drop 63).take 21) 6329 40 0 0 yB00Rv84 = yB00Rv63 := by
  decide +kernel

private theorem yB00Rq63 : Jet.Dense.pack (neg102BB.drop 63) 6329 40 0 0 0 = yB00Rv63 :=
  Jet.Dense.suffix (start := 63) (count := 21) yB00Rq84 yB00Rp63

private noncomputable def yB00Rv42 : Nat := sevenBlock! neg102BB 6329 40 0 0 42 21 yB00Rv63

private theorem yB00Rp42 : Jet.Dense.pack ((neg102BB.drop 42).take 21) 6329 40 0 0 yB00Rv63 = yB00Rv42 := by
  decide +kernel

private theorem yB00Rq42 : Jet.Dense.pack (neg102BB.drop 42) 6329 40 0 0 0 = yB00Rv42 :=
  Jet.Dense.suffix (start := 42) (count := 21) yB00Rq63 yB00Rp42

private noncomputable def yB00Rv21 : Nat := sevenBlock! neg102BB 6329 40 0 0 21 21 yB00Rv42

private theorem yB00Rp21 : Jet.Dense.pack ((neg102BB.drop 21).take 21) 6329 40 0 0 yB00Rv42 = yB00Rv21 := by
  decide +kernel

private theorem yB00Rq21 : Jet.Dense.pack (neg102BB.drop 21) 6329 40 0 0 0 = yB00Rv21 :=
  Jet.Dense.suffix (start := 21) (count := 21) yB00Rq42 yB00Rp21

private noncomputable def yB00Rv0 : Nat := sevenBlock! neg102BB 6329 40 0 0 0 21 yB00Rv21

private theorem yB00Rp0 : Jet.Dense.pack (neg102BB.take 21) 6329 40 0 0 yB00Rv21 = yB00Rv0 := by
  decide +kernel

private theorem yB00Rq0 : Jet.Dense.pack neg102BB 6329 40 0 0 0 = yB00Rv0 :=
  Jet.Dense.first (count := 21) yB00Rq21 yB00Rp0

theorem yB00 : Jet.Dense.pack pos102BB 6329 40 0 0 0 =
    Jet.Dense.pack neg102BB 6329 40 0 0 0 :=
  yB00Lq0.trans ((show yB00Lv0 = yB00Rv0 by decide +kernel).trans yB00Rq0.symm)

private noncomputable def yB01Lv0 : Nat := sevenBlock! pos102BB 6329 15 0 1 0 139 0

private theorem yB01Lq0 : Jet.Dense.pack pos102BB 6329 15 0 1 0 = yB01Lv0 := by decide +kernel

private noncomputable def yB01Rv0 : Nat := sevenBlock! neg102BB 6329 15 0 1 0 146 0

private theorem yB01Rq0 : Jet.Dense.pack neg102BB 6329 15 0 1 0 = yB01Rv0 := by decide +kernel

theorem yB01 : Jet.Dense.pack pos102BB 6329 15 0 1 0 =
    Jet.Dense.pack neg102BB 6329 15 0 1 0 :=
  yB01Lq0.trans ((show yB01Lv0 = yB01Rv0 by decide +kernel).trans yB01Rq0.symm)

private noncomputable def yB02Lv0 : Nat := sevenBlock! pos102BB 6329 14 0 2 0 139 0

private theorem yB02Lq0 : Jet.Dense.pack pos102BB 6329 14 0 2 0 = yB02Lv0 := by decide +kernel

private noncomputable def yB02Rv0 : Nat := sevenBlock! neg102BB 6329 14 0 2 0 146 0

private theorem yB02Rq0 : Jet.Dense.pack neg102BB 6329 14 0 2 0 = yB02Rv0 := by decide +kernel

theorem yB02 : Jet.Dense.pack pos102BB 6329 14 0 2 0 =
    Jet.Dense.pack neg102BB 6329 14 0 2 0 :=
  yB02Lq0.trans ((show yB02Lv0 = yB02Rv0 by decide +kernel).trans yB02Rq0.symm)

private noncomputable def yB03Lv120 : Nat := sevenBlock! pos102BB 6329 37 0 3 120 19 0

private theorem yB03Lq120 : Jet.Dense.pack (pos102BB.drop 120) 6329 37 0 3 0 = yB03Lv120 := by decide +kernel

private noncomputable def yB03Lv96 : Nat := sevenBlock! pos102BB 6329 37 0 3 96 24 yB03Lv120

private theorem yB03Lp96 : Jet.Dense.pack ((pos102BB.drop 96).take 24) 6329 37 0 3 yB03Lv120 = yB03Lv96 := by
  decide +kernel

private theorem yB03Lq96 : Jet.Dense.pack (pos102BB.drop 96) 6329 37 0 3 0 = yB03Lv96 :=
  Jet.Dense.suffix (start := 96) (count := 24) yB03Lq120 yB03Lp96

private noncomputable def yB03Lv72 : Nat := sevenBlock! pos102BB 6329 37 0 3 72 24 yB03Lv96

private theorem yB03Lp72 : Jet.Dense.pack ((pos102BB.drop 72).take 24) 6329 37 0 3 yB03Lv96 = yB03Lv72 := by
  decide +kernel

private theorem yB03Lq72 : Jet.Dense.pack (pos102BB.drop 72) 6329 37 0 3 0 = yB03Lv72 :=
  Jet.Dense.suffix (start := 72) (count := 24) yB03Lq96 yB03Lp72

private noncomputable def yB03Lv48 : Nat := sevenBlock! pos102BB 6329 37 0 3 48 24 yB03Lv72

private theorem yB03Lp48 : Jet.Dense.pack ((pos102BB.drop 48).take 24) 6329 37 0 3 yB03Lv72 = yB03Lv48 := by
  decide +kernel

private theorem yB03Lq48 : Jet.Dense.pack (pos102BB.drop 48) 6329 37 0 3 0 = yB03Lv48 :=
  Jet.Dense.suffix (start := 48) (count := 24) yB03Lq72 yB03Lp48

private noncomputable def yB03Lv24 : Nat := sevenBlock! pos102BB 6329 37 0 3 24 24 yB03Lv48

private theorem yB03Lp24 : Jet.Dense.pack ((pos102BB.drop 24).take 24) 6329 37 0 3 yB03Lv48 = yB03Lv24 := by
  decide +kernel

private theorem yB03Lq24 : Jet.Dense.pack (pos102BB.drop 24) 6329 37 0 3 0 = yB03Lv24 :=
  Jet.Dense.suffix (start := 24) (count := 24) yB03Lq48 yB03Lp24

private noncomputable def yB03Lv0 : Nat := sevenBlock! pos102BB 6329 37 0 3 0 24 yB03Lv24

private theorem yB03Lp0 : Jet.Dense.pack (pos102BB.take 24) 6329 37 0 3 yB03Lv24 = yB03Lv0 := by
  decide +kernel

private theorem yB03Lq0 : Jet.Dense.pack pos102BB 6329 37 0 3 0 = yB03Lv0 :=
  Jet.Dense.first (count := 24) yB03Lq24 yB03Lp0

private noncomputable def yB03Rv125 : Nat := sevenBlock! neg102BB 6329 37 0 3 125 21 0

private theorem yB03Rq125 : Jet.Dense.pack (neg102BB.drop 125) 6329 37 0 3 0 = yB03Rv125 := by decide +kernel

private noncomputable def yB03Rv100 : Nat := sevenBlock! neg102BB 6329 37 0 3 100 25 yB03Rv125

private theorem yB03Rp100 : Jet.Dense.pack ((neg102BB.drop 100).take 25) 6329 37 0 3 yB03Rv125 = yB03Rv100 := by
  decide +kernel

private theorem yB03Rq100 : Jet.Dense.pack (neg102BB.drop 100) 6329 37 0 3 0 = yB03Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yB03Rq125 yB03Rp100

private noncomputable def yB03Rv75 : Nat := sevenBlock! neg102BB 6329 37 0 3 75 25 yB03Rv100

private theorem yB03Rp75 : Jet.Dense.pack ((neg102BB.drop 75).take 25) 6329 37 0 3 yB03Rv100 = yB03Rv75 := by
  decide +kernel

private theorem yB03Rq75 : Jet.Dense.pack (neg102BB.drop 75) 6329 37 0 3 0 = yB03Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yB03Rq100 yB03Rp75

private noncomputable def yB03Rv50 : Nat := sevenBlock! neg102BB 6329 37 0 3 50 25 yB03Rv75

private theorem yB03Rp50 : Jet.Dense.pack ((neg102BB.drop 50).take 25) 6329 37 0 3 yB03Rv75 = yB03Rv50 := by
  decide +kernel

private theorem yB03Rq50 : Jet.Dense.pack (neg102BB.drop 50) 6329 37 0 3 0 = yB03Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yB03Rq75 yB03Rp50

private noncomputable def yB03Rv25 : Nat := sevenBlock! neg102BB 6329 37 0 3 25 25 yB03Rv50

private theorem yB03Rp25 : Jet.Dense.pack ((neg102BB.drop 25).take 25) 6329 37 0 3 yB03Rv50 = yB03Rv25 := by
  decide +kernel

private theorem yB03Rq25 : Jet.Dense.pack (neg102BB.drop 25) 6329 37 0 3 0 = yB03Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yB03Rq50 yB03Rp25

private noncomputable def yB03Rv0 : Nat := sevenBlock! neg102BB 6329 37 0 3 0 25 yB03Rv25

private theorem yB03Rp0 : Jet.Dense.pack (neg102BB.take 25) 6329 37 0 3 yB03Rv25 = yB03Rv0 := by
  decide +kernel

private theorem yB03Rq0 : Jet.Dense.pack neg102BB 6329 37 0 3 0 = yB03Rv0 :=
  Jet.Dense.first (count := 25) yB03Rq25 yB03Rp0

theorem yB03 : Jet.Dense.pack pos102BB 6329 37 0 3 0 =
    Jet.Dense.pack neg102BB 6329 37 0 3 0 :=
  yB03Lq0.trans ((show yB03Lv0 = yB03Rv0 by decide +kernel).trans yB03Rq0.symm)

private noncomputable def yB04Lv94 : Nat := sevenBlock! pos102BB 6329 26 0 4 94 45 0

private theorem yB04Lq94 : Jet.Dense.pack (pos102BB.drop 94) 6329 26 0 4 0 = yB04Lv94 := by decide +kernel

private noncomputable def yB04Lv47 : Nat := sevenBlock! pos102BB 6329 26 0 4 47 47 yB04Lv94

private theorem yB04Lp47 : Jet.Dense.pack ((pos102BB.drop 47).take 47) 6329 26 0 4 yB04Lv94 = yB04Lv47 := by
  decide +kernel

private theorem yB04Lq47 : Jet.Dense.pack (pos102BB.drop 47) 6329 26 0 4 0 = yB04Lv47 :=
  Jet.Dense.suffix (start := 47) (count := 47) yB04Lq94 yB04Lp47

private noncomputable def yB04Lv0 : Nat := sevenBlock! pos102BB 6329 26 0 4 0 47 yB04Lv47

private theorem yB04Lp0 : Jet.Dense.pack (pos102BB.take 47) 6329 26 0 4 yB04Lv47 = yB04Lv0 := by
  decide +kernel

private theorem yB04Lq0 : Jet.Dense.pack pos102BB 6329 26 0 4 0 = yB04Lv0 :=
  Jet.Dense.first (count := 47) yB04Lq47 yB04Lp0

private noncomputable def yB04Rv98 : Nat := sevenBlock! neg102BB 6329 26 0 4 98 48 0

private theorem yB04Rq98 : Jet.Dense.pack (neg102BB.drop 98) 6329 26 0 4 0 = yB04Rv98 := by decide +kernel

private noncomputable def yB04Rv49 : Nat := sevenBlock! neg102BB 6329 26 0 4 49 49 yB04Rv98

private theorem yB04Rp49 : Jet.Dense.pack ((neg102BB.drop 49).take 49) 6329 26 0 4 yB04Rv98 = yB04Rv49 := by
  decide +kernel

private theorem yB04Rq49 : Jet.Dense.pack (neg102BB.drop 49) 6329 26 0 4 0 = yB04Rv49 :=
  Jet.Dense.suffix (start := 49) (count := 49) yB04Rq98 yB04Rp49

private noncomputable def yB04Rv0 : Nat := sevenBlock! neg102BB 6329 26 0 4 0 49 yB04Rv49

private theorem yB04Rp0 : Jet.Dense.pack (neg102BB.take 49) 6329 26 0 4 yB04Rv49 = yB04Rv0 := by
  decide +kernel

private theorem yB04Rq0 : Jet.Dense.pack neg102BB 6329 26 0 4 0 = yB04Rv0 :=
  Jet.Dense.first (count := 49) yB04Rq49 yB04Rp0

theorem yB04 : Jet.Dense.pack pos102BB 6329 26 0 4 0 =
    Jet.Dense.pack neg102BB 6329 26 0 4 0 :=
  yB04Lq0.trans ((show yB04Lv0 = yB04Rv0 by decide +kernel).trans yB04Rq0.symm)

private noncomputable def yB05Lv0 : Nat := sevenBlock! pos102BB 6329 10 0 5 0 139 0

private theorem yB05Lq0 : Jet.Dense.pack pos102BB 6329 10 0 5 0 = yB05Lv0 := by decide +kernel

private noncomputable def yB05Rv0 : Nat := sevenBlock! neg102BB 6329 10 0 5 0 146 0

private theorem yB05Rq0 : Jet.Dense.pack neg102BB 6329 10 0 5 0 = yB05Rv0 := by decide +kernel

theorem yB05 : Jet.Dense.pack pos102BB 6329 10 0 5 0 =
    Jet.Dense.pack neg102BB 6329 10 0 5 0 :=
  yB05Lq0.trans ((show yB05Lv0 = yB05Rv0 by decide +kernel).trans yB05Rq0.symm)

private noncomputable def yB10Lv0 : Nat := sevenBlock! pos102BB 6329 15 1 0 0 139 0

private theorem yB10Lq0 : Jet.Dense.pack pos102BB 6329 15 1 0 0 = yB10Lv0 := by decide +kernel

private noncomputable def yB10Rv0 : Nat := sevenBlock! neg102BB 6329 15 1 0 0 146 0

private theorem yB10Rq0 : Jet.Dense.pack neg102BB 6329 15 1 0 0 = yB10Rv0 := by decide +kernel

theorem yB10 : Jet.Dense.pack pos102BB 6329 15 1 0 0 =
    Jet.Dense.pack neg102BB 6329 15 1 0 0 :=
  yB10Lq0.trans ((show yB10Lv0 = yB10Rv0 by decide +kernel).trans yB10Rq0.symm)

private noncomputable def yB11Lv70 : Nat := sevenBlock! pos102BB 6329 16 1 1 70 69 0

private theorem yB11Lq70 : Jet.Dense.pack (pos102BB.drop 70) 6329 16 1 1 0 = yB11Lv70 := by decide +kernel

private noncomputable def yB11Lv0 : Nat := sevenBlock! pos102BB 6329 16 1 1 0 70 yB11Lv70

private theorem yB11Lp0 : Jet.Dense.pack (pos102BB.take 70) 6329 16 1 1 yB11Lv70 = yB11Lv0 := by
  decide +kernel

private theorem yB11Lq0 : Jet.Dense.pack pos102BB 6329 16 1 1 0 = yB11Lv0 :=
  Jet.Dense.first (count := 70) yB11Lq70 yB11Lp0

private noncomputable def yB11Rv73 : Nat := sevenBlock! neg102BB 6329 16 1 1 73 73 0

private theorem yB11Rq73 : Jet.Dense.pack (neg102BB.drop 73) 6329 16 1 1 0 = yB11Rv73 := by decide +kernel

private noncomputable def yB11Rv0 : Nat := sevenBlock! neg102BB 6329 16 1 1 0 73 yB11Rv73

private theorem yB11Rp0 : Jet.Dense.pack (neg102BB.take 73) 6329 16 1 1 yB11Rv73 = yB11Rv0 := by
  decide +kernel

private theorem yB11Rq0 : Jet.Dense.pack neg102BB 6329 16 1 1 0 = yB11Rv0 :=
  Jet.Dense.first (count := 73) yB11Rq73 yB11Rp0

theorem yB11 : Jet.Dense.pack pos102BB 6329 16 1 1 0 =
    Jet.Dense.pack neg102BB 6329 16 1 1 0 :=
  yB11Lq0.trans ((show yB11Lv0 = yB11Rv0 by decide +kernel).trans yB11Rq0.symm)

private noncomputable def yB12Lv120 : Nat := sevenBlock! pos102BB 6329 35 1 2 120 19 0

private theorem yB12Lq120 : Jet.Dense.pack (pos102BB.drop 120) 6329 35 1 2 0 = yB12Lv120 := by decide +kernel

private noncomputable def yB12Lv96 : Nat := sevenBlock! pos102BB 6329 35 1 2 96 24 yB12Lv120

private theorem yB12Lp96 : Jet.Dense.pack ((pos102BB.drop 96).take 24) 6329 35 1 2 yB12Lv120 = yB12Lv96 := by
  decide +kernel

private theorem yB12Lq96 : Jet.Dense.pack (pos102BB.drop 96) 6329 35 1 2 0 = yB12Lv96 :=
  Jet.Dense.suffix (start := 96) (count := 24) yB12Lq120 yB12Lp96

private noncomputable def yB12Lv72 : Nat := sevenBlock! pos102BB 6329 35 1 2 72 24 yB12Lv96

private theorem yB12Lp72 : Jet.Dense.pack ((pos102BB.drop 72).take 24) 6329 35 1 2 yB12Lv96 = yB12Lv72 := by
  decide +kernel

private theorem yB12Lq72 : Jet.Dense.pack (pos102BB.drop 72) 6329 35 1 2 0 = yB12Lv72 :=
  Jet.Dense.suffix (start := 72) (count := 24) yB12Lq96 yB12Lp72

private noncomputable def yB12Lv48 : Nat := sevenBlock! pos102BB 6329 35 1 2 48 24 yB12Lv72

private theorem yB12Lp48 : Jet.Dense.pack ((pos102BB.drop 48).take 24) 6329 35 1 2 yB12Lv72 = yB12Lv48 := by
  decide +kernel

private theorem yB12Lq48 : Jet.Dense.pack (pos102BB.drop 48) 6329 35 1 2 0 = yB12Lv48 :=
  Jet.Dense.suffix (start := 48) (count := 24) yB12Lq72 yB12Lp48

private noncomputable def yB12Lv24 : Nat := sevenBlock! pos102BB 6329 35 1 2 24 24 yB12Lv48

private theorem yB12Lp24 : Jet.Dense.pack ((pos102BB.drop 24).take 24) 6329 35 1 2 yB12Lv48 = yB12Lv24 := by
  decide +kernel

private theorem yB12Lq24 : Jet.Dense.pack (pos102BB.drop 24) 6329 35 1 2 0 = yB12Lv24 :=
  Jet.Dense.suffix (start := 24) (count := 24) yB12Lq48 yB12Lp24

private noncomputable def yB12Lv0 : Nat := sevenBlock! pos102BB 6329 35 1 2 0 24 yB12Lv24

private theorem yB12Lp0 : Jet.Dense.pack (pos102BB.take 24) 6329 35 1 2 yB12Lv24 = yB12Lv0 := by
  decide +kernel

private theorem yB12Lq0 : Jet.Dense.pack pos102BB 6329 35 1 2 0 = yB12Lv0 :=
  Jet.Dense.first (count := 24) yB12Lq24 yB12Lp0

private noncomputable def yB12Rv125 : Nat := sevenBlock! neg102BB 6329 35 1 2 125 21 0

private theorem yB12Rq125 : Jet.Dense.pack (neg102BB.drop 125) 6329 35 1 2 0 = yB12Rv125 := by decide +kernel

private noncomputable def yB12Rv100 : Nat := sevenBlock! neg102BB 6329 35 1 2 100 25 yB12Rv125

private theorem yB12Rp100 : Jet.Dense.pack ((neg102BB.drop 100).take 25) 6329 35 1 2 yB12Rv125 = yB12Rv100 := by
  decide +kernel

private theorem yB12Rq100 : Jet.Dense.pack (neg102BB.drop 100) 6329 35 1 2 0 = yB12Rv100 :=
  Jet.Dense.suffix (start := 100) (count := 25) yB12Rq125 yB12Rp100

private noncomputable def yB12Rv75 : Nat := sevenBlock! neg102BB 6329 35 1 2 75 25 yB12Rv100

private theorem yB12Rp75 : Jet.Dense.pack ((neg102BB.drop 75).take 25) 6329 35 1 2 yB12Rv100 = yB12Rv75 := by
  decide +kernel

private theorem yB12Rq75 : Jet.Dense.pack (neg102BB.drop 75) 6329 35 1 2 0 = yB12Rv75 :=
  Jet.Dense.suffix (start := 75) (count := 25) yB12Rq100 yB12Rp75

private noncomputable def yB12Rv50 : Nat := sevenBlock! neg102BB 6329 35 1 2 50 25 yB12Rv75

private theorem yB12Rp50 : Jet.Dense.pack ((neg102BB.drop 50).take 25) 6329 35 1 2 yB12Rv75 = yB12Rv50 := by
  decide +kernel

private theorem yB12Rq50 : Jet.Dense.pack (neg102BB.drop 50) 6329 35 1 2 0 = yB12Rv50 :=
  Jet.Dense.suffix (start := 50) (count := 25) yB12Rq75 yB12Rp50

private noncomputable def yB12Rv25 : Nat := sevenBlock! neg102BB 6329 35 1 2 25 25 yB12Rv50

private theorem yB12Rp25 : Jet.Dense.pack ((neg102BB.drop 25).take 25) 6329 35 1 2 yB12Rv50 = yB12Rv25 := by
  decide +kernel

private theorem yB12Rq25 : Jet.Dense.pack (neg102BB.drop 25) 6329 35 1 2 0 = yB12Rv25 :=
  Jet.Dense.suffix (start := 25) (count := 25) yB12Rq50 yB12Rp25

private noncomputable def yB12Rv0 : Nat := sevenBlock! neg102BB 6329 35 1 2 0 25 yB12Rv25

private theorem yB12Rp0 : Jet.Dense.pack (neg102BB.take 25) 6329 35 1 2 yB12Rv25 = yB12Rv0 := by
  decide +kernel

private theorem yB12Rq0 : Jet.Dense.pack neg102BB 6329 35 1 2 0 = yB12Rv0 :=
  Jet.Dense.first (count := 25) yB12Rq25 yB12Rp0

theorem yB12 : Jet.Dense.pack pos102BB 6329 35 1 2 0 =
    Jet.Dense.pack neg102BB 6329 35 1 2 0 :=
  yB12Lq0.trans ((show yB12Lv0 = yB12Rv0 by decide +kernel).trans yB12Rq0.symm)

private noncomputable def yB13Lv112 : Nat := sevenBlock! pos102BB 6329 32 1 3 112 27 0

private theorem yB13Lq112 : Jet.Dense.pack (pos102BB.drop 112) 6329 32 1 3 0 = yB13Lv112 := by decide +kernel

private noncomputable def yB13Lv84 : Nat := sevenBlock! pos102BB 6329 32 1 3 84 28 yB13Lv112

private theorem yB13Lp84 : Jet.Dense.pack ((pos102BB.drop 84).take 28) 6329 32 1 3 yB13Lv112 = yB13Lv84 := by
  decide +kernel

private theorem yB13Lq84 : Jet.Dense.pack (pos102BB.drop 84) 6329 32 1 3 0 = yB13Lv84 :=
  Jet.Dense.suffix (start := 84) (count := 28) yB13Lq112 yB13Lp84

private noncomputable def yB13Lv56 : Nat := sevenBlock! pos102BB 6329 32 1 3 56 28 yB13Lv84

private theorem yB13Lp56 : Jet.Dense.pack ((pos102BB.drop 56).take 28) 6329 32 1 3 yB13Lv84 = yB13Lv56 := by
  decide +kernel

private theorem yB13Lq56 : Jet.Dense.pack (pos102BB.drop 56) 6329 32 1 3 0 = yB13Lv56 :=
  Jet.Dense.suffix (start := 56) (count := 28) yB13Lq84 yB13Lp56

private noncomputable def yB13Lv28 : Nat := sevenBlock! pos102BB 6329 32 1 3 28 28 yB13Lv56

private theorem yB13Lp28 : Jet.Dense.pack ((pos102BB.drop 28).take 28) 6329 32 1 3 yB13Lv56 = yB13Lv28 := by
  decide +kernel

private theorem yB13Lq28 : Jet.Dense.pack (pos102BB.drop 28) 6329 32 1 3 0 = yB13Lv28 :=
  Jet.Dense.suffix (start := 28) (count := 28) yB13Lq56 yB13Lp28

private noncomputable def yB13Lv0 : Nat := sevenBlock! pos102BB 6329 32 1 3 0 28 yB13Lv28

private theorem yB13Lp0 : Jet.Dense.pack (pos102BB.take 28) 6329 32 1 3 yB13Lv28 = yB13Lv0 := by
  decide +kernel

private theorem yB13Lq0 : Jet.Dense.pack pos102BB 6329 32 1 3 0 = yB13Lv0 :=
  Jet.Dense.first (count := 28) yB13Lq28 yB13Lp0

private noncomputable def yB13Rv120 : Nat := sevenBlock! neg102BB 6329 32 1 3 120 26 0

private theorem yB13Rq120 : Jet.Dense.pack (neg102BB.drop 120) 6329 32 1 3 0 = yB13Rv120 := by decide +kernel

private noncomputable def yB13Rv90 : Nat := sevenBlock! neg102BB 6329 32 1 3 90 30 yB13Rv120

private theorem yB13Rp90 : Jet.Dense.pack ((neg102BB.drop 90).take 30) 6329 32 1 3 yB13Rv120 = yB13Rv90 := by
  decide +kernel

private theorem yB13Rq90 : Jet.Dense.pack (neg102BB.drop 90) 6329 32 1 3 0 = yB13Rv90 :=
  Jet.Dense.suffix (start := 90) (count := 30) yB13Rq120 yB13Rp90

private noncomputable def yB13Rv60 : Nat := sevenBlock! neg102BB 6329 32 1 3 60 30 yB13Rv90

private theorem yB13Rp60 : Jet.Dense.pack ((neg102BB.drop 60).take 30) 6329 32 1 3 yB13Rv90 = yB13Rv60 := by
  decide +kernel

private theorem yB13Rq60 : Jet.Dense.pack (neg102BB.drop 60) 6329 32 1 3 0 = yB13Rv60 :=
  Jet.Dense.suffix (start := 60) (count := 30) yB13Rq90 yB13Rp60

private noncomputable def yB13Rv30 : Nat := sevenBlock! neg102BB 6329 32 1 3 30 30 yB13Rv60

private theorem yB13Rp30 : Jet.Dense.pack ((neg102BB.drop 30).take 30) 6329 32 1 3 yB13Rv60 = yB13Rv30 := by
  decide +kernel

private theorem yB13Rq30 : Jet.Dense.pack (neg102BB.drop 30) 6329 32 1 3 0 = yB13Rv30 :=
  Jet.Dense.suffix (start := 30) (count := 30) yB13Rq60 yB13Rp30

private noncomputable def yB13Rv0 : Nat := sevenBlock! neg102BB 6329 32 1 3 0 30 yB13Rv30

private theorem yB13Rp0 : Jet.Dense.pack (neg102BB.take 30) 6329 32 1 3 yB13Rv30 = yB13Rv0 := by
  decide +kernel

private theorem yB13Rq0 : Jet.Dense.pack neg102BB 6329 32 1 3 0 = yB13Rv0 :=
  Jet.Dense.first (count := 30) yB13Rq30 yB13Rp0

theorem yB13 : Jet.Dense.pack pos102BB 6329 32 1 3 0 =
    Jet.Dense.pack neg102BB 6329 32 1 3 0 :=
  yB13Lq0.trans ((show yB13Lv0 = yB13Rv0 by decide +kernel).trans yB13Rq0.symm)

private noncomputable def yB14Lv105 : Nat := sevenBlock! pos102BB 6329 29 1 4 105 34 0

private theorem yB14Lq105 : Jet.Dense.pack (pos102BB.drop 105) 6329 29 1 4 0 = yB14Lv105 := by decide +kernel

private noncomputable def yB14Lv70 : Nat := sevenBlock! pos102BB 6329 29 1 4 70 35 yB14Lv105

private theorem yB14Lp70 : Jet.Dense.pack ((pos102BB.drop 70).take 35) 6329 29 1 4 yB14Lv105 = yB14Lv70 := by
  decide +kernel

private theorem yB14Lq70 : Jet.Dense.pack (pos102BB.drop 70) 6329 29 1 4 0 = yB14Lv70 :=
  Jet.Dense.suffix (start := 70) (count := 35) yB14Lq105 yB14Lp70

private noncomputable def yB14Lv35 : Nat := sevenBlock! pos102BB 6329 29 1 4 35 35 yB14Lv70

private theorem yB14Lp35 : Jet.Dense.pack ((pos102BB.drop 35).take 35) 6329 29 1 4 yB14Lv70 = yB14Lv35 := by
  decide +kernel

private theorem yB14Lq35 : Jet.Dense.pack (pos102BB.drop 35) 6329 29 1 4 0 = yB14Lv35 :=
  Jet.Dense.suffix (start := 35) (count := 35) yB14Lq70 yB14Lp35

private noncomputable def yB14Lv0 : Nat := sevenBlock! pos102BB 6329 29 1 4 0 35 yB14Lv35

private theorem yB14Lp0 : Jet.Dense.pack (pos102BB.take 35) 6329 29 1 4 yB14Lv35 = yB14Lv0 := by
  decide +kernel

private theorem yB14Lq0 : Jet.Dense.pack pos102BB 6329 29 1 4 0 = yB14Lv0 :=
  Jet.Dense.first (count := 35) yB14Lq35 yB14Lp0

private noncomputable def yB14Rv111 : Nat := sevenBlock! neg102BB 6329 29 1 4 111 35 0

private theorem yB14Rq111 : Jet.Dense.pack (neg102BB.drop 111) 6329 29 1 4 0 = yB14Rv111 := by decide +kernel

private noncomputable def yB14Rv74 : Nat := sevenBlock! neg102BB 6329 29 1 4 74 37 yB14Rv111

private theorem yB14Rp74 : Jet.Dense.pack ((neg102BB.drop 74).take 37) 6329 29 1 4 yB14Rv111 = yB14Rv74 := by
  decide +kernel

private theorem yB14Rq74 : Jet.Dense.pack (neg102BB.drop 74) 6329 29 1 4 0 = yB14Rv74 :=
  Jet.Dense.suffix (start := 74) (count := 37) yB14Rq111 yB14Rp74

private noncomputable def yB14Rv37 : Nat := sevenBlock! neg102BB 6329 29 1 4 37 37 yB14Rv74

private theorem yB14Rp37 : Jet.Dense.pack ((neg102BB.drop 37).take 37) 6329 29 1 4 yB14Rv74 = yB14Rv37 := by
  decide +kernel

private theorem yB14Rq37 : Jet.Dense.pack (neg102BB.drop 37) 6329 29 1 4 0 = yB14Rv37 :=
  Jet.Dense.suffix (start := 37) (count := 37) yB14Rq74 yB14Rp37

private noncomputable def yB14Rv0 : Nat := sevenBlock! neg102BB 6329 29 1 4 0 37 yB14Rv37

private theorem yB14Rp0 : Jet.Dense.pack (neg102BB.take 37) 6329 29 1 4 yB14Rv37 = yB14Rv0 := by
  decide +kernel

private theorem yB14Rq0 : Jet.Dense.pack neg102BB 6329 29 1 4 0 = yB14Rv0 :=
  Jet.Dense.first (count := 37) yB14Rq37 yB14Rp0

theorem yB14 : Jet.Dense.pack pos102BB 6329 29 1 4 0 =
    Jet.Dense.pack neg102BB 6329 29 1 4 0 :=
  yB14Lq0.trans ((show yB14Lv0 = yB14Rv0 by decide +kernel).trans yB14Rq0.symm)

private noncomputable def yB15Lv70 : Nat := sevenBlock! pos102BB 6329 17 1 5 70 69 0

private theorem yB15Lq70 : Jet.Dense.pack (pos102BB.drop 70) 6329 17 1 5 0 = yB15Lv70 := by decide +kernel

private noncomputable def yB15Lv0 : Nat := sevenBlock! pos102BB 6329 17 1 5 0 70 yB15Lv70

private theorem yB15Lp0 : Jet.Dense.pack (pos102BB.take 70) 6329 17 1 5 yB15Lv70 = yB15Lv0 := by
  decide +kernel

private theorem yB15Lq0 : Jet.Dense.pack pos102BB 6329 17 1 5 0 = yB15Lv0 :=
  Jet.Dense.first (count := 70) yB15Lq70 yB15Lp0

private noncomputable def yB15Rv73 : Nat := sevenBlock! neg102BB 6329 17 1 5 73 73 0

private theorem yB15Rq73 : Jet.Dense.pack (neg102BB.drop 73) 6329 17 1 5 0 = yB15Rv73 := by decide +kernel

private noncomputable def yB15Rv0 : Nat := sevenBlock! neg102BB 6329 17 1 5 0 73 yB15Rv73

private theorem yB15Rp0 : Jet.Dense.pack (neg102BB.take 73) 6329 17 1 5 yB15Rv73 = yB15Rv0 := by
  decide +kernel

private theorem yB15Rq0 : Jet.Dense.pack neg102BB 6329 17 1 5 0 = yB15Rv0 :=
  Jet.Dense.first (count := 73) yB15Rq73 yB15Rp0

theorem yB15 : Jet.Dense.pack pos102BB 6329 17 1 5 0 =
    Jet.Dense.pack neg102BB 6329 17 1 5 0 :=
  yB15Lq0.trans ((show yB15Lv0 = yB15Rv0 by decide +kernel).trans yB15Rq0.symm)

end Erdos699.Seven
