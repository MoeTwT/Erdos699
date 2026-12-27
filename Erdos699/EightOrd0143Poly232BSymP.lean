module

public import Erdos699.EightOrd0143Poly232BData

/-!
# Symmetry of table P
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private theorem blockP0 : Symmetric.test 8 (Symmetric.strip P 0) = true := by
  decide +kernel

private theorem blockP8 : Symmetric.test 8 (Symmetric.strip P 8) = true := by
  decide +kernel

private theorem blockP16 : Symmetric.test 8 (Symmetric.strip P 16) = true := by
  decide +kernel

private theorem blockP24 : Symmetric.test 8 (Symmetric.strip P 24) = true := by
  decide +kernel

private theorem blockP32 : Symmetric.test 8 (Symmetric.strip P 32) = true := by
  decide +kernel

private theorem blockP40 : Symmetric.test 8 (Symmetric.strip P 40) = true := by
  decide +kernel

private theorem blockP48 : Symmetric.test 8 (Symmetric.strip P 48) = true := by
  decide +kernel

private theorem blockP56 : Symmetric.test 8 (Symmetric.strip P 56) = true := by
  decide +kernel

private theorem blockP64 : Symmetric.test 8 (Symmetric.strip P 64) = true := by
  decide +kernel

private theorem blockP72 : Symmetric.test 8 (Symmetric.strip P 72) = true := by
  decide +kernel

private theorem blockP80 : Symmetric.test 8 (Symmetric.strip P 80) = true := by
  decide +kernel

private theorem blockP88 : Symmetric.test 8 (Symmetric.strip P 88) = true := by
  decide +kernel

private theorem blockP96 : Symmetric.test 8 (Symmetric.strip P 96) = true := by
  decide +kernel

private theorem blockP104 : Symmetric.test 8 (Symmetric.strip P 104) = true := by
  decide +kernel

private theorem blockP112 : Symmetric.test 8 (Symmetric.strip P 112) = true := by
  decide +kernel

private theorem blockP120 : Symmetric.test 8 (Symmetric.strip P 120) = true := by
  decide +kernel

private theorem blockP128 : Symmetric.test 8 (Symmetric.strip P 128) = true := by
  decide +kernel

private theorem blockP136 : Symmetric.test 8 (Symmetric.strip P 136) = true := by
  decide +kernel

private theorem blockP144 : Symmetric.test 8 (Symmetric.strip P 144) = true := by
  decide +kernel

private theorem blockP152 : Symmetric.test 8 (Symmetric.strip P 152) = true := by
  decide +kernel

private theorem blockP160 : Symmetric.test 8 (Symmetric.strip P 160) = true := by
  decide +kernel

private theorem blockP168 : Symmetric.test 8 (Symmetric.strip P 168) = true := by
  decide +kernel

private theorem blockP176 : Symmetric.test 8 (Symmetric.strip P 176) = true := by
  decide +kernel

private theorem blockP184 : Symmetric.test 8 (Symmetric.strip P 184) = true := by
  decide +kernel

private theorem blockP192 : Symmetric.test 8 (Symmetric.strip P 192) = true := by
  decide +kernel

private theorem blockP200 : Symmetric.test 8 (Symmetric.strip P 200) = true := by
  decide +kernel

private theorem blockP208 : Symmetric.test 8 (Symmetric.strip P 208) = true := by
  decide +kernel

private theorem blockP216 : Symmetric.test 8 (Symmetric.strip P 216) = true := by
  decide +kernel

private theorem blockP224 : Symmetric.test 8 (Symmetric.strip P 224) = true := by
  decide +kernel

private theorem blockP232 : Symmetric.test 1 (Symmetric.strip P 232) = true := by
  decide +kernel

private theorem tailP224 : Symmetric.test 9 (Symmetric.strip P 224) = true :=
  Symmetric.join (u:=224) (k:=8) (n:=1) blockP224 blockP232

private theorem tailP216 : Symmetric.test 17 (Symmetric.strip P 216) = true :=
  Symmetric.join (u:=216) (k:=8) (n:=9) blockP216 tailP224

private theorem tailP208 : Symmetric.test 25 (Symmetric.strip P 208) = true :=
  Symmetric.join (u:=208) (k:=8) (n:=17) blockP208 tailP216

private theorem tailP200 : Symmetric.test 33 (Symmetric.strip P 200) = true :=
  Symmetric.join (u:=200) (k:=8) (n:=25) blockP200 tailP208

private theorem tailP192 : Symmetric.test 41 (Symmetric.strip P 192) = true :=
  Symmetric.join (u:=192) (k:=8) (n:=33) blockP192 tailP200

private theorem tailP184 : Symmetric.test 49 (Symmetric.strip P 184) = true :=
  Symmetric.join (u:=184) (k:=8) (n:=41) blockP184 tailP192

private theorem tailP176 : Symmetric.test 57 (Symmetric.strip P 176) = true :=
  Symmetric.join (u:=176) (k:=8) (n:=49) blockP176 tailP184

private theorem tailP168 : Symmetric.test 65 (Symmetric.strip P 168) = true :=
  Symmetric.join (u:=168) (k:=8) (n:=57) blockP168 tailP176

private theorem tailP160 : Symmetric.test 73 (Symmetric.strip P 160) = true :=
  Symmetric.join (u:=160) (k:=8) (n:=65) blockP160 tailP168

private theorem tailP152 : Symmetric.test 81 (Symmetric.strip P 152) = true :=
  Symmetric.join (u:=152) (k:=8) (n:=73) blockP152 tailP160

private theorem tailP144 : Symmetric.test 89 (Symmetric.strip P 144) = true :=
  Symmetric.join (u:=144) (k:=8) (n:=81) blockP144 tailP152

private theorem tailP136 : Symmetric.test 97 (Symmetric.strip P 136) = true :=
  Symmetric.join (u:=136) (k:=8) (n:=89) blockP136 tailP144

private theorem tailP128 : Symmetric.test 105 (Symmetric.strip P 128) = true :=
  Symmetric.join (u:=128) (k:=8) (n:=97) blockP128 tailP136

private theorem tailP120 : Symmetric.test 113 (Symmetric.strip P 120) = true :=
  Symmetric.join (u:=120) (k:=8) (n:=105) blockP120 tailP128

private theorem tailP112 : Symmetric.test 121 (Symmetric.strip P 112) = true :=
  Symmetric.join (u:=112) (k:=8) (n:=113) blockP112 tailP120

private theorem tailP104 : Symmetric.test 129 (Symmetric.strip P 104) = true :=
  Symmetric.join (u:=104) (k:=8) (n:=121) blockP104 tailP112

private theorem tailP96 : Symmetric.test 137 (Symmetric.strip P 96) = true :=
  Symmetric.join (u:=96) (k:=8) (n:=129) blockP96 tailP104

private theorem tailP88 : Symmetric.test 145 (Symmetric.strip P 88) = true :=
  Symmetric.join (u:=88) (k:=8) (n:=137) blockP88 tailP96

private theorem tailP80 : Symmetric.test 153 (Symmetric.strip P 80) = true :=
  Symmetric.join (u:=80) (k:=8) (n:=145) blockP80 tailP88

private theorem tailP72 : Symmetric.test 161 (Symmetric.strip P 72) = true :=
  Symmetric.join (u:=72) (k:=8) (n:=153) blockP72 tailP80

private theorem tailP64 : Symmetric.test 169 (Symmetric.strip P 64) = true :=
  Symmetric.join (u:=64) (k:=8) (n:=161) blockP64 tailP72

private theorem tailP56 : Symmetric.test 177 (Symmetric.strip P 56) = true :=
  Symmetric.join (u:=56) (k:=8) (n:=169) blockP56 tailP64

private theorem tailP48 : Symmetric.test 185 (Symmetric.strip P 48) = true :=
  Symmetric.join (u:=48) (k:=8) (n:=177) blockP48 tailP56

private theorem tailP40 : Symmetric.test 193 (Symmetric.strip P 40) = true :=
  Symmetric.join (u:=40) (k:=8) (n:=185) blockP40 tailP48

private theorem tailP32 : Symmetric.test 201 (Symmetric.strip P 32) = true :=
  Symmetric.join (u:=32) (k:=8) (n:=193) blockP32 tailP40

private theorem tailP24 : Symmetric.test 209 (Symmetric.strip P 24) = true :=
  Symmetric.join (u:=24) (k:=8) (n:=201) blockP24 tailP32

private theorem tailP16 : Symmetric.test 217 (Symmetric.strip P 16) = true :=
  Symmetric.join (u:=16) (k:=8) (n:=209) blockP16 tailP24

private theorem tailP8 : Symmetric.test 225 (Symmetric.strip P 8) = true :=
  Symmetric.join (u:=8) (k:=8) (n:=217) blockP8 tailP16

private theorem tailP0 : Symmetric.test 233 (Symmetric.strip P 0) = true :=
  Symmetric.join (u:=0) (k:=8) (n:=225) blockP0 tailP8

theorem symP : Symmetric.test P.length P = true :=
  Symmetric.start (n:=233) (by decide +kernel) tailP0

end Erdos699.Peaks.Eight.Ord0143.P232
