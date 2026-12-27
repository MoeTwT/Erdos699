module

public import Erdos699.EightP23eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate240x :
    Bands.exactRates (plus4.take 240) = true := by
  decide +kernel

private theorem minus4Rate255x :
    Bands.exactRates (minus4.take 255) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 240 255)
      (Bands.reduced minus4 plus4 255 240) 385523813 14002989431026 1159842 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 240 255)
      (Bands.reduced minus4 plus4 255 240) fees4
      ((minus4.take 255).map Term.w).sum 58 2048 9600 10971 385523813 14002989431026 34 1159842 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 240 255)
      (Bands.reduced minus4 plus4 255 240) fees4
      ((minus4.take 255).map Term.w).sum 58 2048 10971 12342 385523813 14002989431026 34 1159842 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 240 255)
      (Bands.reduced minus4 plus4 255 240) fees4
      ((minus4.take 255).map Term.w).sum 58 2048 12342 13714 385523813 14002989431026 34 1159842 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 240 255)
      (Bands.reduced minus4 plus4 255 240) fees4
      ((minus4.take 255).map Term.w).sum 59 2048 13714 15085 385523813 14002989431026 35 1159842 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 240 255)
      (Bands.reduced minus4 plus4 255 240) fees4
      ((minus4.take 255).map Term.w).sum 60 2048 15085 16457 385523813 14002989431026 35 1159842 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 240 255)
      (Bands.reduced minus4 plus4 255 240) fees4
      ((minus4.take 255).map Term.w).sum 60 2048 16457 17828 385523813 14002989431026 35 1159842 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 240 255)
      (Bands.reduced minus4 plus4 255 240) fees4
      ((minus4.take 255).map Term.w).sum 60 2048 17828 19200 385523813 14002989431026 35 1159842 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=240) (k:=255) (s:=9600) (t:=10971) (u:=2048)
      (by decide) (l:=19660800) (h:=22468608) rfl rfl plus4Rate240x minus4Rate255x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.join
      (Bands.prune (j:=240) (k:=255) (s:=10971) (t:=12342) (u:=2048)
      (by decide) (l:=22468608) (h:=25276416) rfl rfl plus4Rate240x minus4Rate255x
      (Fast6.endpoints reduced9 band9_1))
      (Bands.prune (j:=240) (k:=255) (s:=12342) (t:=13714) (u:=2048)
      (by decide) (l:=25276416) (h:=28086272) rfl rfl plus4Rate240x minus4Rate255x
      (Fast6.endpoints reduced9 band9_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=240) (k:=255) (s:=13714) (t:=15085) (u:=2048)
      (by decide) (l:=28086272) (h:=30894080) rfl rfl plus4Rate240x minus4Rate255x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.prune (j:=240) (k:=255) (s:=15085) (t:=16457) (u:=2048)
      (by decide) (l:=30894080) (h:=33703936) rfl rfl plus4Rate240x minus4Rate255x
      (Fast6.endpoints reduced9 band9_4)))
      (Bands.join
      (Bands.prune (j:=240) (k:=255) (s:=16457) (t:=17828) (u:=2048)
      (by decide) (l:=33703936) (h:=36511744) rfl rfl plus4Rate240x minus4Rate255x
      (Fast6.endpoints reduced9 band9_5))
      (Bands.prune (j:=240) (k:=255) (s:=17828) (t:=19200) (u:=2048)
      (by decide) (l:=36511744) (h:=39321600) rfl rfl plus4Rate240x minus4Rate255x
      (Fast6.endpoints reduced9 band9_6)))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
