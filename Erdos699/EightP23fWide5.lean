module

public import Erdos699.EightP23fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23fFloor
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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1142519080 21020995971579 1176000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 19200 20676 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 20676 22153 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 22153 23630 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 23630 25107 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 25107 26584 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 26584 28061 1142519080 21020995971579 35 1176000 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 28061 29538 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 29538 31015 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 31015 32492 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem band5_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 32492 33969 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem band5_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 33969 35446 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem band5_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 35446 36923 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem band5_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 36923 38400 1142519080 21020995971579 36 1176000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 2457600 4915200 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19200) (t:=20676) (u:=128)
      (by decide) (l:=2457600) (h:=2646528) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20676) (t:=22153) (u:=128)
      (by decide) (l:=2646528) (h:=2835584) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1))
      (Bands.prune (j:=0) (k:=0) (s:=22153) (t:=23630) (u:=128)
      (by decide) (l:=2835584) (h:=3024640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23630) (t:=25107) (u:=128)
      (by decide) (l:=3024640) (h:=3213696) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25107) (t:=26584) (u:=128)
      (by decide) (l:=3213696) (h:=3402752) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=0) (k:=0) (s:=26584) (t:=28061) (u:=128)
      (by decide) (l:=3402752) (h:=3591808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28061) (t:=29538) (u:=128)
      (by decide) (l:=3591808) (h:=3780864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29538) (t:=31015) (u:=128)
      (by decide) (l:=3780864) (h:=3969920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7))
      (Bands.prune (j:=0) (k:=0) (s:=31015) (t:=32492) (u:=128)
      (by decide) (l:=3969920) (h:=4158976) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32492) (t:=33969) (u:=128)
      (by decide) (l:=4158976) (h:=4348032) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_9))
      (Bands.prune (j:=0) (k:=0) (s:=33969) (t:=35446) (u:=128)
      (by decide) (l:=4348032) (h:=4537088) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_10)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35446) (t:=36923) (u:=128)
      (by decide) (l:=4537088) (h:=4726144) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_11))
      (Bands.prune (j:=0) (k:=0) (s:=36923) (t:=38400) (u:=128)
      (by decide) (l:=4726144) (h:=4915200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_12))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 2457600 4915200 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
