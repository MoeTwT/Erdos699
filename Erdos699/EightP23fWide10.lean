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

private theorem plus4Rate894x :
    Bands.exactRates (plus4.take 894) = true := by
  decide +kernel

private theorem minus4Rate785x :
    Bands.exactRates (minus4.take 785) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 894 785)
      (Bands.reduced minus4 plus4 785 894) 283680160 19181009524935 1176000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 894 785)
      (Bands.reduced minus4 plus4 785 894) fees4
      ((minus4.take 785).map Term.w).sum 60 7680 10240 11702 283680160 19181009524935 34 1176000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 894 785)
      (Bands.reduced minus4 plus4 785 894) fees4
      ((minus4.take 785).map Term.w).sum 60 7680 11702 13165 283680160 19181009524935 34 1176000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 894 785)
      (Bands.reduced minus4 plus4 785 894) fees4
      ((minus4.take 785).map Term.w).sum 61 7680 13165 14628 283680160 19181009524935 35 1176000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 894 785)
      (Bands.reduced minus4 plus4 785 894) fees4
      ((minus4.take 785).map Term.w).sum 61 7680 14628 16091 283680160 19181009524935 35 1176000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 894 785)
      (Bands.reduced minus4 plus4 785 894) fees4
      ((minus4.take 785).map Term.w).sum 62 7680 16091 17554 283680160 19181009524935 35 1176000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 894 785)
      (Bands.reduced minus4 plus4 785 894) fees4
      ((minus4.take 785).map Term.w).sum 62 7680 17554 19017 283680160 19181009524935 35 1176000 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 894 785)
      (Bands.reduced minus4 plus4 785 894) fees4
      ((minus4.take 785).map Term.w).sum 62 7680 19017 20480 283680160 19181009524935 35 1176000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=894) (k:=785) (s:=10240) (t:=11702) (u:=7680)
      (by decide) (l:=78643200) (h:=89871360) rfl rfl plus4Rate894x minus4Rate785x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.join
      (Bands.prune (j:=894) (k:=785) (s:=11702) (t:=13165) (u:=7680)
      (by decide) (l:=89871360) (h:=101107200) rfl rfl plus4Rate894x minus4Rate785x
      (Fast6.endpoints reduced10 band10_1))
      (Bands.prune (j:=894) (k:=785) (s:=13165) (t:=14628) (u:=7680)
      (by decide) (l:=101107200) (h:=112343040) rfl rfl plus4Rate894x minus4Rate785x
      (Fast6.endpoints reduced10 band10_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=894) (k:=785) (s:=14628) (t:=16091) (u:=7680)
      (by decide) (l:=112343040) (h:=123578880) rfl rfl plus4Rate894x minus4Rate785x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.prune (j:=894) (k:=785) (s:=16091) (t:=17554) (u:=7680)
      (by decide) (l:=123578880) (h:=134814720) rfl rfl plus4Rate894x minus4Rate785x
      (Fast6.endpoints reduced10 band10_4)))
      (Bands.join
      (Bands.prune (j:=894) (k:=785) (s:=17554) (t:=19017) (u:=7680)
      (by decide) (l:=134814720) (h:=146050560) rfl rfl plus4Rate894x minus4Rate785x
      (Fast6.endpoints reduced10 band10_5))
      (Bands.prune (j:=894) (k:=785) (s:=19017) (t:=20480) (u:=7680)
      (by decide) (l:=146050560) (h:=157286400) rfl rfl plus4Rate894x minus4Rate785x
      (Fast6.endpoints reduced10 band10_6)))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
