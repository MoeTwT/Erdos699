module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Parameters of three lines with uniform pole multiplicities
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.FreshArch
open Real

def q : Fin 3 → ℝ := ![19699/10000, 74362/10000, 85831/10000]
def r : Fin 3 → ℝ := ![19699/10000, 4362/10000, 4169/10000]
def ρ : Fin 3 → ℝ := ![301247793/9557500, 69658883/73480000, 63205659/45552500]
def A : Fin 3 → ℕ := ![1423, 1849, 1728]
def L (R : ℕ) (i : Fin 3) := A i * R
def α (i : Fin 3) : ℝ := A i / 10000
def h : ℝ := 12400/10000
def μ : ℝ := 250/10000

def pole : Fin 4 → ℝ := ![0,7,8,9]
def w : Fin 4 → ℝ := ![2500/10000, 2500/10000, 2500/10000, 2500/10000]
def b (i : Fin 3) : ℝ :=
  (if i = 0 then h else 0) - ∑ j, w j * log |q i - pole j|
def f : Fin 3 → ℝ := ![5542/10000, 3236/10000, 1222/10000]

end Erdos699.Peaks.Eight.FourPoint.FreshArch
