module

public import OAI.NumberTheory.Beal.Sensor.Formula
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Sensor.FormulaLimit
import OAI.NumberTheory.Beal.Sensor.Account
import OAI.NumberTheory.Beal.Sensor.Send
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.ScaledModel
import OAI.NumberTheory.Beal.Sensor.Bracket
public import OAI.NumberTheory.Beal.Sensor.Multiplexing
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs


/-! Main theorem on sensor costs. -/


namespace OAI.NumberTheory.Beal.WindowPrice

public theorem sensorFormula : SensorFormula := by
  intro K _ _ X _ _ A J D _ _ N P
  refine ⟨Mux.formula_limit ?_, P.bounded⟩
  exact fun R => R.bracket_of_cost R.cost_full

end OAI.NumberTheory.Beal.WindowPrice

-- Adapted for Lean and Mathlib 4.37.1 in the Erdos699 project.
