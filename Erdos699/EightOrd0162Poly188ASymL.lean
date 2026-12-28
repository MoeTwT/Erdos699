module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Symmetry of table L
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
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

private theorem blockL184 : Symmetric.test 5 (Symmetric.strip L 184) = true := by
  decide +kernel

private theorem tailL176 : Symmetric.test 13 (Symmetric.strip L 176) = true :=
  Symmetric.join (u:=176) (k:=8) (n:=5) blockL176 blockL184

private theorem tailL168 : Symmetric.test 21 (Symmetric.strip L 168) = true :=
  Symmetric.join (u:=168) (k:=8) (n:=13) blockL168 tailL176

private theorem tailL160 : Symmetric.test 29 (Symmetric.strip L 160) = true :=
  Symmetric.join (u:=160) (k:=8) (n:=21) blockL160 tailL168

private theorem tailL152 : Symmetric.test 37 (Symmetric.strip L 152) = true :=
  Symmetric.join (u:=152) (k:=8) (n:=29) blockL152 tailL160

private theorem tailL144 : Symmetric.test 45 (Symmetric.strip L 144) = true :=
  Symmetric.join (u:=144) (k:=8) (n:=37) blockL144 tailL152

private theorem tailL136 : Symmetric.test 53 (Symmetric.strip L 136) = true :=
  Symmetric.join (u:=136) (k:=8) (n:=45) blockL136 tailL144

private theorem tailL128 : Symmetric.test 61 (Symmetric.strip L 128) = true :=
  Symmetric.join (u:=128) (k:=8) (n:=53) blockL128 tailL136

private theorem tailL120 : Symmetric.test 69 (Symmetric.strip L 120) = true :=
  Symmetric.join (u:=120) (k:=8) (n:=61) blockL120 tailL128

private theorem tailL112 : Symmetric.test 77 (Symmetric.strip L 112) = true :=
  Symmetric.join (u:=112) (k:=8) (n:=69) blockL112 tailL120

private theorem tailL104 : Symmetric.test 85 (Symmetric.strip L 104) = true :=
  Symmetric.join (u:=104) (k:=8) (n:=77) blockL104 tailL112

private theorem tailL96 : Symmetric.test 93 (Symmetric.strip L 96) = true :=
  Symmetric.join (u:=96) (k:=8) (n:=85) blockL96 tailL104

private theorem tailL88 : Symmetric.test 101 (Symmetric.strip L 88) = true :=
  Symmetric.join (u:=88) (k:=8) (n:=93) blockL88 tailL96

private theorem tailL80 : Symmetric.test 109 (Symmetric.strip L 80) = true :=
  Symmetric.join (u:=80) (k:=8) (n:=101) blockL80 tailL88

private theorem tailL72 : Symmetric.test 117 (Symmetric.strip L 72) = true :=
  Symmetric.join (u:=72) (k:=8) (n:=109) blockL72 tailL80

private theorem tailL64 : Symmetric.test 125 (Symmetric.strip L 64) = true :=
  Symmetric.join (u:=64) (k:=8) (n:=117) blockL64 tailL72

private theorem tailL56 : Symmetric.test 133 (Symmetric.strip L 56) = true :=
  Symmetric.join (u:=56) (k:=8) (n:=125) blockL56 tailL64

private theorem tailL48 : Symmetric.test 141 (Symmetric.strip L 48) = true :=
  Symmetric.join (u:=48) (k:=8) (n:=133) blockL48 tailL56

private theorem tailL40 : Symmetric.test 149 (Symmetric.strip L 40) = true :=
  Symmetric.join (u:=40) (k:=8) (n:=141) blockL40 tailL48

private theorem tailL32 : Symmetric.test 157 (Symmetric.strip L 32) = true :=
  Symmetric.join (u:=32) (k:=8) (n:=149) blockL32 tailL40

private theorem tailL24 : Symmetric.test 165 (Symmetric.strip L 24) = true :=
  Symmetric.join (u:=24) (k:=8) (n:=157) blockL24 tailL32

private theorem tailL16 : Symmetric.test 173 (Symmetric.strip L 16) = true :=
  Symmetric.join (u:=16) (k:=8) (n:=165) blockL16 tailL24

private theorem tailL8 : Symmetric.test 181 (Symmetric.strip L 8) = true :=
  Symmetric.join (u:=8) (k:=8) (n:=173) blockL8 tailL16

private theorem tailL0 : Symmetric.test 189 (Symmetric.strip L 0) = true :=
  Symmetric.join (u:=0) (k:=8) (n:=181) blockL0 tailL8

theorem symL : Symmetric.test L.length L = true :=
  Symmetric.start (n:=189) (by decide +kernel) tailL0

end Erdos699.Peaks.Eight.Ord0162.P188
