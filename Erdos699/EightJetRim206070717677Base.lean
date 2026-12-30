module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim206070717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 10), (1, 0, 9), (1, 1, 6), (2, 1, 8), (2, 2, 6), (3, 0, 14), (3, 1, 13), (3, 2, 11), (3, 3, 11), (4, 0, 11), (4, 1, 10), (4, 2, 10), (4, 3, 10), (4, 4, 8), (5, 0, 3), (5, 1, 2), (5, 2, 2), (5, 3, 4), (5, 4, 2), (5, 5, 0), (6, 1, 8), (6, 2, 8), (6, 3, 10), (6, 4, 10), (6, 5, 8), (6, 6, 6), (7, 2, 11), (7, 3, 13), (7, 4, 13), (7, 5, 13)]

def lines : List ℕ := [23, 20, 10, 22, 0, 19, 23, 8, 1, 9, 11, 10, 2, 19, 23, 22, 20, 0, 23, 3, 0, 19, 22, 23, 9, 20, 8, 23, 19, 22, 1, 23, 20, 19, 0, 11, 23, 9, 8, 22, 23, 19, 0, 20, 1, 2, 23, 22, 0, 3, 10, 8, 1, 23, 22, 18]

def required : List (ℕ × ℕ) := [(30, 22), (43, 9), (44, 8), (45, 7), (46, 6), (47, 5), (48, 4), (49, 3), (49, 4), (49, 5), (50, 2), (50, 3), (50, 4), (50, 5), (51, 1), (52, 0), (52, 1), (52, 2), (53, 0), (53, 1), (54, 0), (55, 0)]

theorem schedule : checkSchedule 11 51 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim206070717677
