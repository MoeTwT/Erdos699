module

public import Erdos699.EightP27dWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 766415224 16182497442575 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 19200 20676 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 20676 22153 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 22153 23630 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 23630 25107 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 25107 26584 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 26584 28061 766415224 16182497442575 35 1176000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 28061 29538 766415224 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 29538 31015 766415224 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 31015 32492 766415224 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem band8_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 32492 33969 766415224 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem band8_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 33969 35446 766415224 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem band8_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 35446 36923 766415224 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem band8_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 36923 38400 766415224 16182497442575 36 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 4915200 9830400 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19200) (t:=20676) (u:=256)
      (by decide) (l:=4915200) (h:=5293056) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20676) (t:=22153) (u:=256)
      (by decide) (l:=5293056) (h:=5671168) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=0) (k:=0) (s:=22153) (t:=23630) (u:=256)
      (by decide) (l:=5671168) (h:=6049280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23630) (t:=25107) (u:=256)
      (by decide) (l:=6049280) (h:=6427392) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25107) (t:=26584) (u:=256)
      (by decide) (l:=6427392) (h:=6805504) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=0) (k:=0) (s:=26584) (t:=28061) (u:=256)
      (by decide) (l:=6805504) (h:=7183616) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_5)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28061) (t:=29538) (u:=256)
      (by decide) (l:=7183616) (h:=7561728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29538) (t:=31015) (u:=256)
      (by decide) (l:=7561728) (h:=7939840) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_7))
      (Bands.prune (j:=0) (k:=0) (s:=31015) (t:=32492) (u:=256)
      (by decide) (l:=7939840) (h:=8317952) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_8))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32492) (t:=33969) (u:=256)
      (by decide) (l:=8317952) (h:=8696064) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_9))
      (Bands.prune (j:=0) (k:=0) (s:=33969) (t:=35446) (u:=256)
      (by decide) (l:=8696064) (h:=9074176) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_10)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35446) (t:=36923) (u:=256)
      (by decide) (l:=9074176) (h:=9452288) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_11))
      (Bands.prune (j:=0) (k:=0) (s:=36923) (t:=38400) (u:=256)
      (by decide) (l:=9452288) (h:=9830400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_12))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 4915200 9830400 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
