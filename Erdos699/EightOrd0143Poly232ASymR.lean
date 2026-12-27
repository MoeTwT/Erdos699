module

public import Erdos699.EightOrd0143Poly232AData

/-!
# Symmetry of table R
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private theorem blockR0 : Symmetric.test 8 (Symmetric.strip R 0) = true := by
  decide +kernel

private theorem blockR8 : Symmetric.test 8 (Symmetric.strip R 8) = true := by
  decide +kernel

private theorem blockR16 : Symmetric.test 8 (Symmetric.strip R 16) = true := by
  decide +kernel

private theorem blockR24 : Symmetric.test 8 (Symmetric.strip R 24) = true := by
  decide +kernel

private theorem blockR32 : Symmetric.test 8 (Symmetric.strip R 32) = true := by
  decide +kernel

private theorem blockR40 : Symmetric.test 8 (Symmetric.strip R 40) = true := by
  decide +kernel

private theorem blockR48 : Symmetric.test 8 (Symmetric.strip R 48) = true := by
  decide +kernel

private theorem blockR56 : Symmetric.test 8 (Symmetric.strip R 56) = true := by
  decide +kernel

private theorem blockR64 : Symmetric.test 8 (Symmetric.strip R 64) = true := by
  decide +kernel

private theorem blockR72 : Symmetric.test 8 (Symmetric.strip R 72) = true := by
  decide +kernel

private theorem blockR80 : Symmetric.test 8 (Symmetric.strip R 80) = true := by
  decide +kernel

private theorem blockR88 : Symmetric.test 8 (Symmetric.strip R 88) = true := by
  decide +kernel

private theorem blockR96 : Symmetric.test 8 (Symmetric.strip R 96) = true := by
  decide +kernel

private theorem blockR104 : Symmetric.test 8 (Symmetric.strip R 104) = true := by
  decide +kernel

private theorem blockR112 : Symmetric.test 8 (Symmetric.strip R 112) = true := by
  decide +kernel

private theorem blockR120 : Symmetric.test 8 (Symmetric.strip R 120) = true := by
  decide +kernel

private theorem blockR128 : Symmetric.test 8 (Symmetric.strip R 128) = true := by
  decide +kernel

private theorem blockR136 : Symmetric.test 8 (Symmetric.strip R 136) = true := by
  decide +kernel

private theorem blockR144 : Symmetric.test 8 (Symmetric.strip R 144) = true := by
  decide +kernel

private theorem blockR152 : Symmetric.test 8 (Symmetric.strip R 152) = true := by
  decide +kernel

private theorem blockR160 : Symmetric.test 8 (Symmetric.strip R 160) = true := by
  decide +kernel

private theorem blockR168 : Symmetric.test 8 (Symmetric.strip R 168) = true := by
  decide +kernel

private theorem blockR176 : Symmetric.test 8 (Symmetric.strip R 176) = true := by
  decide +kernel

private theorem blockR184 : Symmetric.test 8 (Symmetric.strip R 184) = true := by
  decide +kernel

private theorem blockR192 : Symmetric.test 8 (Symmetric.strip R 192) = true := by
  decide +kernel

private theorem blockR200 : Symmetric.test 8 (Symmetric.strip R 200) = true := by
  decide +kernel

private theorem blockR208 : Symmetric.test 8 (Symmetric.strip R 208) = true := by
  decide +kernel

private theorem blockR216 : Symmetric.test 8 (Symmetric.strip R 216) = true := by
  decide +kernel

private theorem blockR224 : Symmetric.test 8 (Symmetric.strip R 224) = true := by
  decide +kernel

private theorem blockR232 : Symmetric.test 1 (Symmetric.strip R 232) = true := by
  decide +kernel

private theorem tailR224 : Symmetric.test 9 (Symmetric.strip R 224) = true :=
  Symmetric.join (u:=224) (k:=8) (n:=1) blockR224 blockR232

private theorem tailR216 : Symmetric.test 17 (Symmetric.strip R 216) = true :=
  Symmetric.join (u:=216) (k:=8) (n:=9) blockR216 tailR224

private theorem tailR208 : Symmetric.test 25 (Symmetric.strip R 208) = true :=
  Symmetric.join (u:=208) (k:=8) (n:=17) blockR208 tailR216

private theorem tailR200 : Symmetric.test 33 (Symmetric.strip R 200) = true :=
  Symmetric.join (u:=200) (k:=8) (n:=25) blockR200 tailR208

private theorem tailR192 : Symmetric.test 41 (Symmetric.strip R 192) = true :=
  Symmetric.join (u:=192) (k:=8) (n:=33) blockR192 tailR200

private theorem tailR184 : Symmetric.test 49 (Symmetric.strip R 184) = true :=
  Symmetric.join (u:=184) (k:=8) (n:=41) blockR184 tailR192

private theorem tailR176 : Symmetric.test 57 (Symmetric.strip R 176) = true :=
  Symmetric.join (u:=176) (k:=8) (n:=49) blockR176 tailR184

private theorem tailR168 : Symmetric.test 65 (Symmetric.strip R 168) = true :=
  Symmetric.join (u:=168) (k:=8) (n:=57) blockR168 tailR176

private theorem tailR160 : Symmetric.test 73 (Symmetric.strip R 160) = true :=
  Symmetric.join (u:=160) (k:=8) (n:=65) blockR160 tailR168

private theorem tailR152 : Symmetric.test 81 (Symmetric.strip R 152) = true :=
  Symmetric.join (u:=152) (k:=8) (n:=73) blockR152 tailR160

private theorem tailR144 : Symmetric.test 89 (Symmetric.strip R 144) = true :=
  Symmetric.join (u:=144) (k:=8) (n:=81) blockR144 tailR152

private theorem tailR136 : Symmetric.test 97 (Symmetric.strip R 136) = true :=
  Symmetric.join (u:=136) (k:=8) (n:=89) blockR136 tailR144

private theorem tailR128 : Symmetric.test 105 (Symmetric.strip R 128) = true :=
  Symmetric.join (u:=128) (k:=8) (n:=97) blockR128 tailR136

private theorem tailR120 : Symmetric.test 113 (Symmetric.strip R 120) = true :=
  Symmetric.join (u:=120) (k:=8) (n:=105) blockR120 tailR128

private theorem tailR112 : Symmetric.test 121 (Symmetric.strip R 112) = true :=
  Symmetric.join (u:=112) (k:=8) (n:=113) blockR112 tailR120

private theorem tailR104 : Symmetric.test 129 (Symmetric.strip R 104) = true :=
  Symmetric.join (u:=104) (k:=8) (n:=121) blockR104 tailR112

private theorem tailR96 : Symmetric.test 137 (Symmetric.strip R 96) = true :=
  Symmetric.join (u:=96) (k:=8) (n:=129) blockR96 tailR104

private theorem tailR88 : Symmetric.test 145 (Symmetric.strip R 88) = true :=
  Symmetric.join (u:=88) (k:=8) (n:=137) blockR88 tailR96

private theorem tailR80 : Symmetric.test 153 (Symmetric.strip R 80) = true :=
  Symmetric.join (u:=80) (k:=8) (n:=145) blockR80 tailR88

private theorem tailR72 : Symmetric.test 161 (Symmetric.strip R 72) = true :=
  Symmetric.join (u:=72) (k:=8) (n:=153) blockR72 tailR80

private theorem tailR64 : Symmetric.test 169 (Symmetric.strip R 64) = true :=
  Symmetric.join (u:=64) (k:=8) (n:=161) blockR64 tailR72

private theorem tailR56 : Symmetric.test 177 (Symmetric.strip R 56) = true :=
  Symmetric.join (u:=56) (k:=8) (n:=169) blockR56 tailR64

private theorem tailR48 : Symmetric.test 185 (Symmetric.strip R 48) = true :=
  Symmetric.join (u:=48) (k:=8) (n:=177) blockR48 tailR56

private theorem tailR40 : Symmetric.test 193 (Symmetric.strip R 40) = true :=
  Symmetric.join (u:=40) (k:=8) (n:=185) blockR40 tailR48

private theorem tailR32 : Symmetric.test 201 (Symmetric.strip R 32) = true :=
  Symmetric.join (u:=32) (k:=8) (n:=193) blockR32 tailR40

private theorem tailR24 : Symmetric.test 209 (Symmetric.strip R 24) = true :=
  Symmetric.join (u:=24) (k:=8) (n:=201) blockR24 tailR32

private theorem tailR16 : Symmetric.test 217 (Symmetric.strip R 16) = true :=
  Symmetric.join (u:=16) (k:=8) (n:=209) blockR16 tailR24

private theorem tailR8 : Symmetric.test 225 (Symmetric.strip R 8) = true :=
  Symmetric.join (u:=8) (k:=8) (n:=217) blockR8 tailR16

private theorem tailR0 : Symmetric.test 233 (Symmetric.strip R 0) = true :=
  Symmetric.join (u:=0) (k:=8) (n:=225) blockR0 tailR8

theorem symR : Symmetric.test R.length R = true :=
  Symmetric.start (n:=233) (by decide +kernel) tailR0

end Erdos699.Peaks.Eight.Ord0143.P232
