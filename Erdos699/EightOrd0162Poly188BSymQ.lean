module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Symmetry of table Q
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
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

private theorem blockQ184 : Symmetric.test 5 (Symmetric.strip Q 184) = true := by
  decide +kernel

private theorem tailQ176 : Symmetric.test 13 (Symmetric.strip Q 176) = true :=
  Symmetric.join (u:=176) (k:=8) (n:=5) blockQ176 blockQ184

private theorem tailQ168 : Symmetric.test 21 (Symmetric.strip Q 168) = true :=
  Symmetric.join (u:=168) (k:=8) (n:=13) blockQ168 tailQ176

private theorem tailQ160 : Symmetric.test 29 (Symmetric.strip Q 160) = true :=
  Symmetric.join (u:=160) (k:=8) (n:=21) blockQ160 tailQ168

private theorem tailQ152 : Symmetric.test 37 (Symmetric.strip Q 152) = true :=
  Symmetric.join (u:=152) (k:=8) (n:=29) blockQ152 tailQ160

private theorem tailQ144 : Symmetric.test 45 (Symmetric.strip Q 144) = true :=
  Symmetric.join (u:=144) (k:=8) (n:=37) blockQ144 tailQ152

private theorem tailQ136 : Symmetric.test 53 (Symmetric.strip Q 136) = true :=
  Symmetric.join (u:=136) (k:=8) (n:=45) blockQ136 tailQ144

private theorem tailQ128 : Symmetric.test 61 (Symmetric.strip Q 128) = true :=
  Symmetric.join (u:=128) (k:=8) (n:=53) blockQ128 tailQ136

private theorem tailQ120 : Symmetric.test 69 (Symmetric.strip Q 120) = true :=
  Symmetric.join (u:=120) (k:=8) (n:=61) blockQ120 tailQ128

private theorem tailQ112 : Symmetric.test 77 (Symmetric.strip Q 112) = true :=
  Symmetric.join (u:=112) (k:=8) (n:=69) blockQ112 tailQ120

private theorem tailQ104 : Symmetric.test 85 (Symmetric.strip Q 104) = true :=
  Symmetric.join (u:=104) (k:=8) (n:=77) blockQ104 tailQ112

private theorem tailQ96 : Symmetric.test 93 (Symmetric.strip Q 96) = true :=
  Symmetric.join (u:=96) (k:=8) (n:=85) blockQ96 tailQ104

private theorem tailQ88 : Symmetric.test 101 (Symmetric.strip Q 88) = true :=
  Symmetric.join (u:=88) (k:=8) (n:=93) blockQ88 tailQ96

private theorem tailQ80 : Symmetric.test 109 (Symmetric.strip Q 80) = true :=
  Symmetric.join (u:=80) (k:=8) (n:=101) blockQ80 tailQ88

private theorem tailQ72 : Symmetric.test 117 (Symmetric.strip Q 72) = true :=
  Symmetric.join (u:=72) (k:=8) (n:=109) blockQ72 tailQ80

private theorem tailQ64 : Symmetric.test 125 (Symmetric.strip Q 64) = true :=
  Symmetric.join (u:=64) (k:=8) (n:=117) blockQ64 tailQ72

private theorem tailQ56 : Symmetric.test 133 (Symmetric.strip Q 56) = true :=
  Symmetric.join (u:=56) (k:=8) (n:=125) blockQ56 tailQ64

private theorem tailQ48 : Symmetric.test 141 (Symmetric.strip Q 48) = true :=
  Symmetric.join (u:=48) (k:=8) (n:=133) blockQ48 tailQ56

private theorem tailQ40 : Symmetric.test 149 (Symmetric.strip Q 40) = true :=
  Symmetric.join (u:=40) (k:=8) (n:=141) blockQ40 tailQ48

private theorem tailQ32 : Symmetric.test 157 (Symmetric.strip Q 32) = true :=
  Symmetric.join (u:=32) (k:=8) (n:=149) blockQ32 tailQ40

private theorem tailQ24 : Symmetric.test 165 (Symmetric.strip Q 24) = true :=
  Symmetric.join (u:=24) (k:=8) (n:=157) blockQ24 tailQ32

private theorem tailQ16 : Symmetric.test 173 (Symmetric.strip Q 16) = true :=
  Symmetric.join (u:=16) (k:=8) (n:=165) blockQ16 tailQ24

private theorem tailQ8 : Symmetric.test 181 (Symmetric.strip Q 8) = true :=
  Symmetric.join (u:=8) (k:=8) (n:=173) blockQ8 tailQ16

private theorem tailQ0 : Symmetric.test 189 (Symmetric.strip Q 0) = true :=
  Symmetric.join (u:=0) (k:=8) (n:=181) blockQ0 tailQ8

theorem symQ : Symmetric.test Q.length Q = true :=
  Symmetric.start (n:=189) (by decide +kernel) tailQ0

end Erdos699.Peaks.Eight.Ord0162.P188
