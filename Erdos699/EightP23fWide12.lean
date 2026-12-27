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

private theorem plus4Rate1532x :
    Bands.exactRates (plus4.take 1532) = true := by
  decide +kernel

private theorem minus4Rate1373x :
    Bands.exactRates (minus4.take 1373) = true := by
  decide +kernel

private theorem reduced12 :
    Fast6.ready (Bands.reduced plus4 minus4 1532 1373)
      (Bands.reduced minus4 plus4 1373 1532) 99909852 16487662633262 1176000 = true := by
  decide +kernel

private theorem band12_0 :
    Fast6.band (Bands.reduced plus4 minus4 1532 1373)
      (Bands.reduced minus4 plus4 1373 1532) fees4
      ((minus4.take 1373).map Term.w).sum 62 32768 9600 10971 99909852 16487662633262 34 1176000 = true := by
  decide +kernel

private theorem band12_1 :
    Fast6.band (Bands.reduced plus4 minus4 1532 1373)
      (Bands.reduced minus4 plus4 1373 1532) fees4
      ((minus4.take 1373).map Term.w).sum 62 32768 10971 12342 99909852 16487662633262 34 1176000 = true := by
  decide +kernel

private theorem band12_2 :
    Fast6.band (Bands.reduced plus4 minus4 1532 1373)
      (Bands.reduced minus4 plus4 1373 1532) fees4
      ((minus4.take 1373).map Term.w).sum 62 32768 12342 13714 99909852 16487662633262 34 1176000 = true := by
  decide +kernel

private theorem band12_3 :
    Fast6.band (Bands.reduced plus4 minus4 1532 1373)
      (Bands.reduced minus4 plus4 1373 1532) fees4
      ((minus4.take 1373).map Term.w).sum 63 32768 13714 15085 99909852 16487662633262 35 1176000 = true := by
  decide +kernel

private theorem band12_4 :
    Fast6.band (Bands.reduced plus4 minus4 1532 1373)
      (Bands.reduced minus4 plus4 1373 1532) fees4
      ((minus4.take 1373).map Term.w).sum 64 32768 15085 16457 99909852 16487662633262 35 1176000 = true := by
  decide +kernel

private theorem band12_5 :
    Fast6.band (Bands.reduced plus4 minus4 1532 1373)
      (Bands.reduced minus4 plus4 1373 1532) fees4
      ((minus4.take 1373).map Term.w).sum 64 32768 16457 17828 99909852 16487662633262 35 1176000 = true := by
  decide +kernel

private theorem band12_6 :
    Fast6.band (Bands.reduced plus4 minus4 1532 1373)
      (Bands.reduced minus4 plus4 1373 1532) fees4
      ((minus4.take 1373).map Term.w).sum 64 32768 17828 19200 99909852 16487662633262 35 1176000 = true := by
  decide +kernel

private theorem strip12 : Bands.Band plus4 minus4 fees4 0 314572800 629145600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1532) (k:=1373) (s:=9600) (t:=10971) (u:=32768)
      (by decide) (l:=314572800) (h:=359497728) rfl rfl plus4Rate1532x minus4Rate1373x
      (Fast6.endpoints reduced12 band12_0))
      (Bands.join
      (Bands.prune (j:=1532) (k:=1373) (s:=10971) (t:=12342) (u:=32768)
      (by decide) (l:=359497728) (h:=404422656) rfl rfl plus4Rate1532x minus4Rate1373x
      (Fast6.endpoints reduced12 band12_1))
      (Bands.prune (j:=1532) (k:=1373) (s:=12342) (t:=13714) (u:=32768)
      (by decide) (l:=404422656) (h:=449380352) rfl rfl plus4Rate1532x minus4Rate1373x
      (Fast6.endpoints reduced12 band12_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1532) (k:=1373) (s:=13714) (t:=15085) (u:=32768)
      (by decide) (l:=449380352) (h:=494305280) rfl rfl plus4Rate1532x minus4Rate1373x
      (Fast6.endpoints reduced12 band12_3))
      (Bands.prune (j:=1532) (k:=1373) (s:=15085) (t:=16457) (u:=32768)
      (by decide) (l:=494305280) (h:=539262976) rfl rfl plus4Rate1532x minus4Rate1373x
      (Fast6.endpoints reduced12 band12_4)))
      (Bands.join
      (Bands.prune (j:=1532) (k:=1373) (s:=16457) (t:=17828) (u:=32768)
      (by decide) (l:=539262976) (h:=584187904) rfl rfl plus4Rate1532x minus4Rate1373x
      (Fast6.endpoints reduced12 band12_5))
      (Bands.prune (j:=1532) (k:=1373) (s:=17828) (t:=19200) (u:=32768)
      (by decide) (l:=584187904) (h:=629145600) rfl rfl plus4Rate1532x minus4Rate1373x
      (Fast6.endpoints reduced12 band12_6)))))

theorem wide12 : Bands.Band plus4 minus4 fees4 0 314572800 629145600 :=
  strip12

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
