module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Symmetry of table P
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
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

private theorem blockP184 : Symmetric.test 5 (Symmetric.strip P 184) = true := by
  decide +kernel

private theorem tailP176 : Symmetric.test 13 (Symmetric.strip P 176) = true :=
  Symmetric.join (u:=176) (k:=8) (n:=5) blockP176 blockP184

private theorem tailP168 : Symmetric.test 21 (Symmetric.strip P 168) = true :=
  Symmetric.join (u:=168) (k:=8) (n:=13) blockP168 tailP176

private theorem tailP160 : Symmetric.test 29 (Symmetric.strip P 160) = true :=
  Symmetric.join (u:=160) (k:=8) (n:=21) blockP160 tailP168

private theorem tailP152 : Symmetric.test 37 (Symmetric.strip P 152) = true :=
  Symmetric.join (u:=152) (k:=8) (n:=29) blockP152 tailP160

private theorem tailP144 : Symmetric.test 45 (Symmetric.strip P 144) = true :=
  Symmetric.join (u:=144) (k:=8) (n:=37) blockP144 tailP152

private theorem tailP136 : Symmetric.test 53 (Symmetric.strip P 136) = true :=
  Symmetric.join (u:=136) (k:=8) (n:=45) blockP136 tailP144

private theorem tailP128 : Symmetric.test 61 (Symmetric.strip P 128) = true :=
  Symmetric.join (u:=128) (k:=8) (n:=53) blockP128 tailP136

private theorem tailP120 : Symmetric.test 69 (Symmetric.strip P 120) = true :=
  Symmetric.join (u:=120) (k:=8) (n:=61) blockP120 tailP128

private theorem tailP112 : Symmetric.test 77 (Symmetric.strip P 112) = true :=
  Symmetric.join (u:=112) (k:=8) (n:=69) blockP112 tailP120

private theorem tailP104 : Symmetric.test 85 (Symmetric.strip P 104) = true :=
  Symmetric.join (u:=104) (k:=8) (n:=77) blockP104 tailP112

private theorem tailP96 : Symmetric.test 93 (Symmetric.strip P 96) = true :=
  Symmetric.join (u:=96) (k:=8) (n:=85) blockP96 tailP104

private theorem tailP88 : Symmetric.test 101 (Symmetric.strip P 88) = true :=
  Symmetric.join (u:=88) (k:=8) (n:=93) blockP88 tailP96

private theorem tailP80 : Symmetric.test 109 (Symmetric.strip P 80) = true :=
  Symmetric.join (u:=80) (k:=8) (n:=101) blockP80 tailP88

private theorem tailP72 : Symmetric.test 117 (Symmetric.strip P 72) = true :=
  Symmetric.join (u:=72) (k:=8) (n:=109) blockP72 tailP80

private theorem tailP64 : Symmetric.test 125 (Symmetric.strip P 64) = true :=
  Symmetric.join (u:=64) (k:=8) (n:=117) blockP64 tailP72

private theorem tailP56 : Symmetric.test 133 (Symmetric.strip P 56) = true :=
  Symmetric.join (u:=56) (k:=8) (n:=125) blockP56 tailP64

private theorem tailP48 : Symmetric.test 141 (Symmetric.strip P 48) = true :=
  Symmetric.join (u:=48) (k:=8) (n:=133) blockP48 tailP56

private theorem tailP40 : Symmetric.test 149 (Symmetric.strip P 40) = true :=
  Symmetric.join (u:=40) (k:=8) (n:=141) blockP40 tailP48

private theorem tailP32 : Symmetric.test 157 (Symmetric.strip P 32) = true :=
  Symmetric.join (u:=32) (k:=8) (n:=149) blockP32 tailP40

private theorem tailP24 : Symmetric.test 165 (Symmetric.strip P 24) = true :=
  Symmetric.join (u:=24) (k:=8) (n:=157) blockP24 tailP32

private theorem tailP16 : Symmetric.test 173 (Symmetric.strip P 16) = true :=
  Symmetric.join (u:=16) (k:=8) (n:=165) blockP16 tailP24

private theorem tailP8 : Symmetric.test 181 (Symmetric.strip P 8) = true :=
  Symmetric.join (u:=8) (k:=8) (n:=173) blockP8 tailP16

private theorem tailP0 : Symmetric.test 189 (Symmetric.strip P 0) = true :=
  Symmetric.join (u:=0) (k:=8) (n:=181) blockP0 tailP8

theorem symP : Symmetric.test P.length P = true :=
  Symmetric.start (n:=189) (by decide +kernel) tailP0

end Erdos699.Peaks.Eight.Ord0162.P188
