module

public import Erdos699.EightNext25Rank23hWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1133x :
    Bands.exactRates (plus4.take 1133) = true := by
  decide +kernel

private theorem minus4Rate975x :
    Bands.exactRates (minus4.take 975) = true := by
  decide +kernel

private theorem reduced21 :
    Fast6.ready (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) 157200734 34728218158439 3586198 = true := by
  decide +kernel

private theorem band21_0 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 43008 44441 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_1 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 44441 45875 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_2 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 45875 47308 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_3 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 47308 48742 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_4 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 48742 50176 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_5 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 50176 51609 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_6 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 51609 53043 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_7 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 53043 54476 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_8 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 54476 55910 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem band21_9 :
    Fast6.band (Bands.reduced plus4 minus4 1133 975)
      (Bands.reduced minus4 plus4 975 1133) fees4
      ((minus4.take 975).map Term.w).sum 67 16384 55910 57344 157200734 34728218158439 38 3586198 = true := by
  decide +kernel

private theorem strip21 : Bands.Band plus4 minus4 fees4 0 704643072 939524096 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=43008) (t:=44441) (u:=16384)
      (by decide) (l:=704643072) (h:=728121344) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_0))
      (Bands.prune (j:=1133) (k:=975) (s:=44441) (t:=45875) (u:=16384)
      (by decide) (l:=728121344) (h:=751616000) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_1)))
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=45875) (t:=47308) (u:=16384)
      (by decide) (l:=751616000) (h:=775094272) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_2))
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=47308) (t:=48742) (u:=16384)
      (by decide) (l:=775094272) (h:=798588928) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_3))
      (Bands.prune (j:=1133) (k:=975) (s:=48742) (t:=50176) (u:=16384)
      (by decide) (l:=798588928) (h:=822083584) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=50176) (t:=51609) (u:=16384)
      (by decide) (l:=822083584) (h:=845561856) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_5))
      (Bands.prune (j:=1133) (k:=975) (s:=51609) (t:=53043) (u:=16384)
      (by decide) (l:=845561856) (h:=869056512) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_6)))
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=53043) (t:=54476) (u:=16384)
      (by decide) (l:=869056512) (h:=892534784) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_7))
      (Bands.join
      (Bands.prune (j:=1133) (k:=975) (s:=54476) (t:=55910) (u:=16384)
      (by decide) (l:=892534784) (h:=916029440) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_8))
      (Bands.prune (j:=1133) (k:=975) (s:=55910) (t:=57344) (u:=16384)
      (by decide) (l:=916029440) (h:=939524096) rfl rfl plus4Rate1133x minus4Rate975x
      (Fast6.endpoints reduced21 band21_9))))))

theorem wide21 : Bands.Band plus4 minus4 fees4 0 704643072 939524096 :=
  strip21

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
