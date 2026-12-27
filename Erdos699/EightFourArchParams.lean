module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Parameters of the three vertical lines in the four-pole estimate
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Arch
open Real

def q : Fin 3 → ℝ := ![19875/10000, 74170/10000, 86023/10000]
def r : Fin 3 → ℝ := ![19875/10000, 4170/10000, 3977/10000]
def ρ : Fin 3 → ℝ := ![179575283/5926500, 128711727/132296000, 196013061/135737500]
def A : Fin 3 → ℕ := ![1256, 1528, 1446]
def L (R : ℕ) (i : Fin 3) := A i * R
def α (i : Fin 3) : ℝ := A i / 10000
def h : ℝ := 12185/10000
def μ : ℝ := 432/10000

def pole : Fin 4 → ℝ := ![0,7,8,9]
def w : Fin 4 → ℝ := ![2516/10000, 2392/10000, 2639/10000, 2453/10000]
def b (i : Fin 3) : ℝ :=
  (if i = 0 then h else 0) - ∑ j, w j * log |q i - pole j|
def f : Fin 3 → ℝ := ![5169/10000, 2859/10000, 1972/10000]

end Erdos699.Peaks.Eight.FourPoint.Arch
