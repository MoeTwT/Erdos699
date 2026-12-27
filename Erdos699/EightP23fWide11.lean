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

private theorem plus4Rate1262x :
    Bands.exactRates (plus4.take 1262) = true := by
  decide +kernel

private theorem minus4Rate1098x :
    Bands.exactRates (minus4.take 1098) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 1262 1098)
      (Bands.reduced minus4 plus4 1098 1262) 170202842 18039329233613 1176000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 1262 1098)
      (Bands.reduced minus4 plus4 1098 1262) fees4
      ((minus4.take 1098).map Term.w).sum 61 16384 9600 10971 170202842 18039329233613 34 1176000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 1262 1098)
      (Bands.reduced minus4 plus4 1098 1262) fees4
      ((minus4.take 1098).map Term.w).sum 61 16384 10971 12342 170202842 18039329233613 34 1176000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 1262 1098)
      (Bands.reduced minus4 plus4 1098 1262) fees4
      ((minus4.take 1098).map Term.w).sum 61 16384 12342 13714 170202842 18039329233613 34 1176000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 1262 1098)
      (Bands.reduced minus4 plus4 1098 1262) fees4
      ((minus4.take 1098).map Term.w).sum 62 16384 13714 15085 170202842 18039329233613 35 1176000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 1262 1098)
      (Bands.reduced minus4 plus4 1098 1262) fees4
      ((minus4.take 1098).map Term.w).sum 63 16384 15085 16457 170202842 18039329233613 35 1176000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 1262 1098)
      (Bands.reduced minus4 plus4 1098 1262) fees4
      ((minus4.take 1098).map Term.w).sum 63 16384 16457 17828 170202842 18039329233613 35 1176000 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 1262 1098)
      (Bands.reduced minus4 plus4 1098 1262) fees4
      ((minus4.take 1098).map Term.w).sum 63 16384 17828 19200 170202842 18039329233613 35 1176000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 157286400 314572800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1262) (k:=1098) (s:=9600) (t:=10971) (u:=16384)
      (by decide) (l:=157286400) (h:=179748864) rfl rfl plus4Rate1262x minus4Rate1098x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.join
      (Bands.prune (j:=1262) (k:=1098) (s:=10971) (t:=12342) (u:=16384)
      (by decide) (l:=179748864) (h:=202211328) rfl rfl plus4Rate1262x minus4Rate1098x
      (Fast6.endpoints reduced11 band11_1))
      (Bands.prune (j:=1262) (k:=1098) (s:=12342) (t:=13714) (u:=16384)
      (by decide) (l:=202211328) (h:=224690176) rfl rfl plus4Rate1262x minus4Rate1098x
      (Fast6.endpoints reduced11 band11_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1262) (k:=1098) (s:=13714) (t:=15085) (u:=16384)
      (by decide) (l:=224690176) (h:=247152640) rfl rfl plus4Rate1262x minus4Rate1098x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.prune (j:=1262) (k:=1098) (s:=15085) (t:=16457) (u:=16384)
      (by decide) (l:=247152640) (h:=269631488) rfl rfl plus4Rate1262x minus4Rate1098x
      (Fast6.endpoints reduced11 band11_4)))
      (Bands.join
      (Bands.prune (j:=1262) (k:=1098) (s:=16457) (t:=17828) (u:=16384)
      (by decide) (l:=269631488) (h:=292093952) rfl rfl plus4Rate1262x minus4Rate1098x
      (Fast6.endpoints reduced11 band11_5))
      (Bands.prune (j:=1262) (k:=1098) (s:=17828) (t:=19200) (u:=16384)
      (by decide) (l:=292093952) (h:=314572800) rfl rfl plus4Rate1262x minus4Rate1098x
      (Fast6.endpoints reduced11 band11_6)))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 157286400 314572800 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
