module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Real functions for the four-pole Toeplitz estimate

The normalized number of nodes is t, the length scale is R, and the
normalized weight exponent is a. The definition also covers t = 0.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Real

def V (x : ℝ) : ℝ := x^2/2 * (log x - 3/2)

def J (t R a : ℝ) : ℝ :=
  t^2*log R + (t^2 - 2*t*a)*log 2 + V t + V (2*a-t) - V (2*a-2*t) -
    2*V a + 2*V (a-t)

end Erdos699.Peaks.Eight.FourPoint
