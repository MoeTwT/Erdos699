module

public import Erdos699.EightOrd0143Poly232BData

/-!
# Symmetry of table Q
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private theorem blockQ0 : Symmetric.test 8 (Symmetric.strip Q 0) = true := by
  decide +kernel

private theorem blockQ8 : Symmetric.test 8 (Symmetric.strip Q 8) = true := by
  decide +kernel

private theorem blockQ16 : Symmetric.test 8 (Symmetric.strip Q 16) = true := by
  decide +kernel

private theorem blockQ24 : Symmetric.test 8 (Symmetric.strip Q 24) = true := by
  decide +kernel

private theorem blockQ32 : Symmetric.test 8 (Symmetric.strip Q 32) = true := by
  decide +kernel

private theorem blockQ40 : Symmetric.test 8 (Symmetric.strip Q 40) = true := by
  decide +kernel

private theorem blockQ48 : Symmetric.test 8 (Symmetric.strip Q 48) = true := by
  decide +kernel

private theorem blockQ56 : Symmetric.test 8 (Symmetric.strip Q 56) = true := by
  decide +kernel

private theorem blockQ64 : Symmetric.test 8 (Symmetric.strip Q 64) = true := by
  decide +kernel

private theorem blockQ72 : Symmetric.test 8 (Symmetric.strip Q 72) = true := by
  decide +kernel

private theorem blockQ80 : Symmetric.test 8 (Symmetric.strip Q 80) = true := by
  decide +kernel

private theorem blockQ88 : Symmetric.test 8 (Symmetric.strip Q 88) = true := by
  decide +kernel

private theorem blockQ96 : Symmetric.test 8 (Symmetric.strip Q 96) = true := by
  decide +kernel

private theorem blockQ104 : Symmetric.test 8 (Symmetric.strip Q 104) = true := by
  decide +kernel

private theorem blockQ112 : Symmetric.test 8 (Symmetric.strip Q 112) = true := by
  decide +kernel

private theorem blockQ120 : Symmetric.test 8 (Symmetric.strip Q 120) = true := by
  decide +kernel

private theorem blockQ128 : Symmetric.test 8 (Symmetric.strip Q 128) = true := by
  decide +kernel

private theorem blockQ136 : Symmetric.test 8 (Symmetric.strip Q 136) = true := by
  decide +kernel

private theorem blockQ144 : Symmetric.test 8 (Symmetric.strip Q 144) = true := by
  decide +kernel

private theorem blockQ152 : Symmetric.test 8 (Symmetric.strip Q 152) = true := by
  decide +kernel

private theorem blockQ160 : Symmetric.test 8 (Symmetric.strip Q 160) = true := by
  decide +kernel

private theorem blockQ168 : Symmetric.test 8 (Symmetric.strip Q 168) = true := by
  decide +kernel

private theorem blockQ176 : Symmetric.test 8 (Symmetric.strip Q 176) = true := by
  decide +kernel

private theorem blockQ184 : Symmetric.test 8 (Symmetric.strip Q 184) = true := by
  decide +kernel

private theorem blockQ192 : Symmetric.test 8 (Symmetric.strip Q 192) = true := by
  decide +kernel

private theorem blockQ200 : Symmetric.test 8 (Symmetric.strip Q 200) = true := by
  decide +kernel

private theorem blockQ208 : Symmetric.test 8 (Symmetric.strip Q 208) = true := by
  decide +kernel

private theorem blockQ216 : Symmetric.test 8 (Symmetric.strip Q 216) = true := by
  decide +kernel

private theorem blockQ224 : Symmetric.test 8 (Symmetric.strip Q 224) = true := by
  decide +kernel

private theorem blockQ232 : Symmetric.test 1 (Symmetric.strip Q 232) = true := by
  decide +kernel

private theorem tailQ224 : Symmetric.test 9 (Symmetric.strip Q 224) = true :=
  Symmetric.join (u:=224) (k:=8) (n:=1) blockQ224 blockQ232

private theorem tailQ216 : Symmetric.test 17 (Symmetric.strip Q 216) = true :=
  Symmetric.join (u:=216) (k:=8) (n:=9) blockQ216 tailQ224

private theorem tailQ208 : Symmetric.test 25 (Symmetric.strip Q 208) = true :=
  Symmetric.join (u:=208) (k:=8) (n:=17) blockQ208 tailQ216

private theorem tailQ200 : Symmetric.test 33 (Symmetric.strip Q 200) = true :=
  Symmetric.join (u:=200) (k:=8) (n:=25) blockQ200 tailQ208

private theorem tailQ192 : Symmetric.test 41 (Symmetric.strip Q 192) = true :=
  Symmetric.join (u:=192) (k:=8) (n:=33) blockQ192 tailQ200

private theorem tailQ184 : Symmetric.test 49 (Symmetric.strip Q 184) = true :=
  Symmetric.join (u:=184) (k:=8) (n:=41) blockQ184 tailQ192

private theorem tailQ176 : Symmetric.test 57 (Symmetric.strip Q 176) = true :=
  Symmetric.join (u:=176) (k:=8) (n:=49) blockQ176 tailQ184

private theorem tailQ168 : Symmetric.test 65 (Symmetric.strip Q 168) = true :=
  Symmetric.join (u:=168) (k:=8) (n:=57) blockQ168 tailQ176

private theorem tailQ160 : Symmetric.test 73 (Symmetric.strip Q 160) = true :=
  Symmetric.join (u:=160) (k:=8) (n:=65) blockQ160 tailQ168

private theorem tailQ152 : Symmetric.test 81 (Symmetric.strip Q 152) = true :=
  Symmetric.join (u:=152) (k:=8) (n:=73) blockQ152 tailQ160

private theorem tailQ144 : Symmetric.test 89 (Symmetric.strip Q 144) = true :=
  Symmetric.join (u:=144) (k:=8) (n:=81) blockQ144 tailQ152

private theorem tailQ136 : Symmetric.test 97 (Symmetric.strip Q 136) = true :=
  Symmetric.join (u:=136) (k:=8) (n:=89) blockQ136 tailQ144

private theorem tailQ128 : Symmetric.test 105 (Symmetric.strip Q 128) = true :=
  Symmetric.join (u:=128) (k:=8) (n:=97) blockQ128 tailQ136

private theorem tailQ120 : Symmetric.test 113 (Symmetric.strip Q 120) = true :=
  Symmetric.join (u:=120) (k:=8) (n:=105) blockQ120 tailQ128

private theorem tailQ112 : Symmetric.test 121 (Symmetric.strip Q 112) = true :=
  Symmetric.join (u:=112) (k:=8) (n:=113) blockQ112 tailQ120

private theorem tailQ104 : Symmetric.test 129 (Symmetric.strip Q 104) = true :=
  Symmetric.join (u:=104) (k:=8) (n:=121) blockQ104 tailQ112

private theorem tailQ96 : Symmetric.test 137 (Symmetric.strip Q 96) = true :=
  Symmetric.join (u:=96) (k:=8) (n:=129) blockQ96 tailQ104

private theorem tailQ88 : Symmetric.test 145 (Symmetric.strip Q 88) = true :=
  Symmetric.join (u:=88) (k:=8) (n:=137) blockQ88 tailQ96

private theorem tailQ80 : Symmetric.test 153 (Symmetric.strip Q 80) = true :=
  Symmetric.join (u:=80) (k:=8) (n:=145) blockQ80 tailQ88

private theorem tailQ72 : Symmetric.test 161 (Symmetric.strip Q 72) = true :=
  Symmetric.join (u:=72) (k:=8) (n:=153) blockQ72 tailQ80

private theorem tailQ64 : Symmetric.test 169 (Symmetric.strip Q 64) = true :=
  Symmetric.join (u:=64) (k:=8) (n:=161) blockQ64 tailQ72

private theorem tailQ56 : Symmetric.test 177 (Symmetric.strip Q 56) = true :=
  Symmetric.join (u:=56) (k:=8) (n:=169) blockQ56 tailQ64

private theorem tailQ48 : Symmetric.test 185 (Symmetric.strip Q 48) = true :=
  Symmetric.join (u:=48) (k:=8) (n:=177) blockQ48 tailQ56

private theorem tailQ40 : Symmetric.test 193 (Symmetric.strip Q 40) = true :=
  Symmetric.join (u:=40) (k:=8) (n:=185) blockQ40 tailQ48

private theorem tailQ32 : Symmetric.test 201 (Symmetric.strip Q 32) = true :=
  Symmetric.join (u:=32) (k:=8) (n:=193) blockQ32 tailQ40

private theorem tailQ24 : Symmetric.test 209 (Symmetric.strip Q 24) = true :=
  Symmetric.join (u:=24) (k:=8) (n:=201) blockQ24 tailQ32

private theorem tailQ16 : Symmetric.test 217 (Symmetric.strip Q 16) = true :=
  Symmetric.join (u:=16) (k:=8) (n:=209) blockQ16 tailQ24

private theorem tailQ8 : Symmetric.test 225 (Symmetric.strip Q 8) = true :=
  Symmetric.join (u:=8) (k:=8) (n:=217) blockQ8 tailQ16

private theorem tailQ0 : Symmetric.test 233 (Symmetric.strip Q 0) = true :=
  Symmetric.join (u:=0) (k:=8) (n:=225) blockQ0 tailQ8

theorem symQ : Symmetric.test Q.length Q = true :=
  Symmetric.start (n:=233) (by decide +kernel) tailQ0

end Erdos699.Peaks.Eight.Ord0143.P232
