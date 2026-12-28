module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Symmetry of table R
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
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

private theorem blockR184 : Symmetric.test 5 (Symmetric.strip R 184) = true := by
  decide +kernel

private theorem tailR176 : Symmetric.test 13 (Symmetric.strip R 176) = true :=
  Symmetric.join (u:=176) (k:=8) (n:=5) blockR176 blockR184

private theorem tailR168 : Symmetric.test 21 (Symmetric.strip R 168) = true :=
  Symmetric.join (u:=168) (k:=8) (n:=13) blockR168 tailR176

private theorem tailR160 : Symmetric.test 29 (Symmetric.strip R 160) = true :=
  Symmetric.join (u:=160) (k:=8) (n:=21) blockR160 tailR168

private theorem tailR152 : Symmetric.test 37 (Symmetric.strip R 152) = true :=
  Symmetric.join (u:=152) (k:=8) (n:=29) blockR152 tailR160

private theorem tailR144 : Symmetric.test 45 (Symmetric.strip R 144) = true :=
  Symmetric.join (u:=144) (k:=8) (n:=37) blockR144 tailR152

private theorem tailR136 : Symmetric.test 53 (Symmetric.strip R 136) = true :=
  Symmetric.join (u:=136) (k:=8) (n:=45) blockR136 tailR144

private theorem tailR128 : Symmetric.test 61 (Symmetric.strip R 128) = true :=
  Symmetric.join (u:=128) (k:=8) (n:=53) blockR128 tailR136

private theorem tailR120 : Symmetric.test 69 (Symmetric.strip R 120) = true :=
  Symmetric.join (u:=120) (k:=8) (n:=61) blockR120 tailR128

private theorem tailR112 : Symmetric.test 77 (Symmetric.strip R 112) = true :=
  Symmetric.join (u:=112) (k:=8) (n:=69) blockR112 tailR120

private theorem tailR104 : Symmetric.test 85 (Symmetric.strip R 104) = true :=
  Symmetric.join (u:=104) (k:=8) (n:=77) blockR104 tailR112

private theorem tailR96 : Symmetric.test 93 (Symmetric.strip R 96) = true :=
  Symmetric.join (u:=96) (k:=8) (n:=85) blockR96 tailR104

private theorem tailR88 : Symmetric.test 101 (Symmetric.strip R 88) = true :=
  Symmetric.join (u:=88) (k:=8) (n:=93) blockR88 tailR96

private theorem tailR80 : Symmetric.test 109 (Symmetric.strip R 80) = true :=
  Symmetric.join (u:=80) (k:=8) (n:=101) blockR80 tailR88

private theorem tailR72 : Symmetric.test 117 (Symmetric.strip R 72) = true :=
  Symmetric.join (u:=72) (k:=8) (n:=109) blockR72 tailR80

private theorem tailR64 : Symmetric.test 125 (Symmetric.strip R 64) = true :=
  Symmetric.join (u:=64) (k:=8) (n:=117) blockR64 tailR72

private theorem tailR56 : Symmetric.test 133 (Symmetric.strip R 56) = true :=
  Symmetric.join (u:=56) (k:=8) (n:=125) blockR56 tailR64

private theorem tailR48 : Symmetric.test 141 (Symmetric.strip R 48) = true :=
  Symmetric.join (u:=48) (k:=8) (n:=133) blockR48 tailR56

private theorem tailR40 : Symmetric.test 149 (Symmetric.strip R 40) = true :=
  Symmetric.join (u:=40) (k:=8) (n:=141) blockR40 tailR48

private theorem tailR32 : Symmetric.test 157 (Symmetric.strip R 32) = true :=
  Symmetric.join (u:=32) (k:=8) (n:=149) blockR32 tailR40

private theorem tailR24 : Symmetric.test 165 (Symmetric.strip R 24) = true :=
  Symmetric.join (u:=24) (k:=8) (n:=157) blockR24 tailR32

private theorem tailR16 : Symmetric.test 173 (Symmetric.strip R 16) = true :=
  Symmetric.join (u:=16) (k:=8) (n:=165) blockR16 tailR24

private theorem tailR8 : Symmetric.test 181 (Symmetric.strip R 8) = true :=
  Symmetric.join (u:=8) (k:=8) (n:=173) blockR8 tailR16

private theorem tailR0 : Symmetric.test 189 (Symmetric.strip R 0) = true :=
  Symmetric.join (u:=0) (k:=8) (n:=181) blockR0 tailR8

theorem symR : Symmetric.test R.length R = true :=
  Symmetric.start (n:=189) (by decide +kernel) tailR0

end Erdos699.Peaks.Eight.Ord0162.P188
