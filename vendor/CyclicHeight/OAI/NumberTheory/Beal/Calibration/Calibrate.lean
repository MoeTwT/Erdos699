module

public import OAI.NumberTheory.Beal.WindowPrice.System
public import OAI.NumberTheory.Beal.Calibration.Calibrated
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Profile.Existence
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.Calibration.TreeSelect
import OAI.NumberTheory.Beal.Calibration.MoveCosts
import OAI.NumberTheory.Beal.Calibration.PolarProof
import OAI.NumberTheory.Beal.Calibration.Sweep
import OAI.NumberTheory.Beal.Calibration.Taper
import OAI.NumberTheory.Beal.Width.Result
import OAI.NumberTheory.Beal.Segre
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Beal.WindowPrice.TestPrice


namespace OAI.NumberTheory.Beal.Calibration

public theorem calibrate {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [JetAPI K]
    (s : Spectral.Input K) (P : WindowPrice.System K) : Calibrated s P.C := by
  exact Tree.calibrate s P.C
    (Width.of_saturated P (fun Z h => Segre.saturated P Z h))
    (sweepUpper K P) (movesAPI s) (polar s P) (taper P s)

end OAI.NumberTheory.Beal.Calibration

-- Adapted for Lean and Mathlib 4.37.1 in the Erdos699 project.
