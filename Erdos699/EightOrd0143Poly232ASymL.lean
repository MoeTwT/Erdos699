module

public import Erdos699.EightOrd0143Poly232AData

/-!
# Symmetry of table L
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private theorem blockL0 : Symmetric.test 8 (Symmetric.strip L 0) = true := by
  decide +kernel

private theorem blockL8 : Symmetric.test 8 (Symmetric.strip L 8) = true := by
  decide +kernel

private theorem blockL16 : Symmetric.test 8 (Symmetric.strip L 16) = true := by
  decide +kernel

private theorem blockL24 : Symmetric.test 8 (Symmetric.strip L 24) = true := by
  decide +kernel

private theorem blockL32 : Symmetric.test 8 (Symmetric.strip L 32) = true := by
  decide +kernel

private theorem blockL40 : Symmetric.test 8 (Symmetric.strip L 40) = true := by
  decide +kernel

private theorem blockL48 : Symmetric.test 8 (Symmetric.strip L 48) = true := by
  decide +kernel

private theorem blockL56 : Symmetric.test 8 (Symmetric.strip L 56) = true := by
  decide +kernel

private theorem blockL64 : Symmetric.test 8 (Symmetric.strip L 64) = true := by
  decide +kernel

private theorem blockL72 : Symmetric.test 8 (Symmetric.strip L 72) = true := by
  decide +kernel

private theorem blockL80 : Symmetric.test 8 (Symmetric.strip L 80) = true := by
  decide +kernel

private theorem blockL88 : Symmetric.test 8 (Symmetric.strip L 88) = true := by
  decide +kernel

private theorem blockL96 : Symmetric.test 8 (Symmetric.strip L 96) = true := by
  decide +kernel

private theorem blockL104 : Symmetric.test 8 (Symmetric.strip L 104) = true := by
  decide +kernel

private theorem blockL112 : Symmetric.test 8 (Symmetric.strip L 112) = true := by
  decide +kernel

private theorem blockL120 : Symmetric.test 8 (Symmetric.strip L 120) = true := by
  decide +kernel

private theorem blockL128 : Symmetric.test 8 (Symmetric.strip L 128) = true := by
  decide +kernel

private theorem blockL136 : Symmetric.test 8 (Symmetric.strip L 136) = true := by
  decide +kernel

private theorem blockL144 : Symmetric.test 8 (Symmetric.strip L 144) = true := by
  decide +kernel

private theorem blockL152 : Symmetric.test 8 (Symmetric.strip L 152) = true := by
  decide +kernel

private theorem blockL160 : Symmetric.test 8 (Symmetric.strip L 160) = true := by
  decide +kernel

private theorem blockL168 : Symmetric.test 8 (Symmetric.strip L 168) = true := by
  decide +kernel

private theorem blockL176 : Symmetric.test 8 (Symmetric.strip L 176) = true := by
  decide +kernel

private theorem blockL184 : Symmetric.test 8 (Symmetric.strip L 184) = true := by
  decide +kernel

private theorem blockL192 : Symmetric.test 8 (Symmetric.strip L 192) = true := by
  decide +kernel

private theorem blockL200 : Symmetric.test 8 (Symmetric.strip L 200) = true := by
  decide +kernel

private theorem blockL208 : Symmetric.test 8 (Symmetric.strip L 208) = true := by
  decide +kernel

private theorem blockL216 : Symmetric.test 8 (Symmetric.strip L 216) = true := by
  decide +kernel

private theorem blockL224 : Symmetric.test 8 (Symmetric.strip L 224) = true := by
  decide +kernel

private theorem blockL232 : Symmetric.test 1 (Symmetric.strip L 232) = true := by
  decide +kernel

private theorem tailL224 : Symmetric.test 9 (Symmetric.strip L 224) = true :=
  Symmetric.join (u:=224) (k:=8) (n:=1) blockL224 blockL232

private theorem tailL216 : Symmetric.test 17 (Symmetric.strip L 216) = true :=
  Symmetric.join (u:=216) (k:=8) (n:=9) blockL216 tailL224

private theorem tailL208 : Symmetric.test 25 (Symmetric.strip L 208) = true :=
  Symmetric.join (u:=208) (k:=8) (n:=17) blockL208 tailL216

private theorem tailL200 : Symmetric.test 33 (Symmetric.strip L 200) = true :=
  Symmetric.join (u:=200) (k:=8) (n:=25) blockL200 tailL208

private theorem tailL192 : Symmetric.test 41 (Symmetric.strip L 192) = true :=
  Symmetric.join (u:=192) (k:=8) (n:=33) blockL192 tailL200

private theorem tailL184 : Symmetric.test 49 (Symmetric.strip L 184) = true :=
  Symmetric.join (u:=184) (k:=8) (n:=41) blockL184 tailL192

private theorem tailL176 : Symmetric.test 57 (Symmetric.strip L 176) = true :=
  Symmetric.join (u:=176) (k:=8) (n:=49) blockL176 tailL184

private theorem tailL168 : Symmetric.test 65 (Symmetric.strip L 168) = true :=
  Symmetric.join (u:=168) (k:=8) (n:=57) blockL168 tailL176

private theorem tailL160 : Symmetric.test 73 (Symmetric.strip L 160) = true :=
  Symmetric.join (u:=160) (k:=8) (n:=65) blockL160 tailL168

private theorem tailL152 : Symmetric.test 81 (Symmetric.strip L 152) = true :=
  Symmetric.join (u:=152) (k:=8) (n:=73) blockL152 tailL160

private theorem tailL144 : Symmetric.test 89 (Symmetric.strip L 144) = true :=
  Symmetric.join (u:=144) (k:=8) (n:=81) blockL144 tailL152

private theorem tailL136 : Symmetric.test 97 (Symmetric.strip L 136) = true :=
  Symmetric.join (u:=136) (k:=8) (n:=89) blockL136 tailL144

private theorem tailL128 : Symmetric.test 105 (Symmetric.strip L 128) = true :=
  Symmetric.join (u:=128) (k:=8) (n:=97) blockL128 tailL136

private theorem tailL120 : Symmetric.test 113 (Symmetric.strip L 120) = true :=
  Symmetric.join (u:=120) (k:=8) (n:=105) blockL120 tailL128

private theorem tailL112 : Symmetric.test 121 (Symmetric.strip L 112) = true :=
  Symmetric.join (u:=112) (k:=8) (n:=113) blockL112 tailL120

private theorem tailL104 : Symmetric.test 129 (Symmetric.strip L 104) = true :=
  Symmetric.join (u:=104) (k:=8) (n:=121) blockL104 tailL112

private theorem tailL96 : Symmetric.test 137 (Symmetric.strip L 96) = true :=
  Symmetric.join (u:=96) (k:=8) (n:=129) blockL96 tailL104

private theorem tailL88 : Symmetric.test 145 (Symmetric.strip L 88) = true :=
  Symmetric.join (u:=88) (k:=8) (n:=137) blockL88 tailL96

private theorem tailL80 : Symmetric.test 153 (Symmetric.strip L 80) = true :=
  Symmetric.join (u:=80) (k:=8) (n:=145) blockL80 tailL88

private theorem tailL72 : Symmetric.test 161 (Symmetric.strip L 72) = true :=
  Symmetric.join (u:=72) (k:=8) (n:=153) blockL72 tailL80

private theorem tailL64 : Symmetric.test 169 (Symmetric.strip L 64) = true :=
  Symmetric.join (u:=64) (k:=8) (n:=161) blockL64 tailL72

private theorem tailL56 : Symmetric.test 177 (Symmetric.strip L 56) = true :=
  Symmetric.join (u:=56) (k:=8) (n:=169) blockL56 tailL64

private theorem tailL48 : Symmetric.test 185 (Symmetric.strip L 48) = true :=
  Symmetric.join (u:=48) (k:=8) (n:=177) blockL48 tailL56

private theorem tailL40 : Symmetric.test 193 (Symmetric.strip L 40) = true :=
  Symmetric.join (u:=40) (k:=8) (n:=185) blockL40 tailL48

private theorem tailL32 : Symmetric.test 201 (Symmetric.strip L 32) = true :=
  Symmetric.join (u:=32) (k:=8) (n:=193) blockL32 tailL40

private theorem tailL24 : Symmetric.test 209 (Symmetric.strip L 24) = true :=
  Symmetric.join (u:=24) (k:=8) (n:=201) blockL24 tailL32

private theorem tailL16 : Symmetric.test 217 (Symmetric.strip L 16) = true :=
  Symmetric.join (u:=16) (k:=8) (n:=209) blockL16 tailL24

private theorem tailL8 : Symmetric.test 225 (Symmetric.strip L 8) = true :=
  Symmetric.join (u:=8) (k:=8) (n:=217) blockL8 tailL16

private theorem tailL0 : Symmetric.test 233 (Symmetric.strip L 0) = true :=
  Symmetric.join (u:=0) (k:=8) (n:=225) blockL0 tailL8

theorem symL : Symmetric.test L.length L = true :=
  Symmetric.start (n:=233) (by decide +kernel) tailL0

end Erdos699.Peaks.Eight.Ord0143.P232
