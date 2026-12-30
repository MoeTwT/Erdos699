module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap60616672
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 11), (1, 0, 7), (1, 1, 7), (2, 0, 4), (2, 1, 4), (2, 2, 5), (3, 0, 11), (3, 1, 11), (3, 2, 12), (3, 3, 11), (4, 0, 10), (4, 1, 9), (4, 2, 10), (4, 3, 9), (4, 4, 8), (5, 0, 0), (5, 1, 3), (5, 2, 3), (5, 3, 2), (5, 4, 1), (5, 5, 0), (6, 2, 14), (6, 3, 12), (6, 4, 11), (6, 5, 8), (7, 0, 3), (7, 1, 6), (7, 3, 12), (7, 4, 10), (7, 5, 7), (7, 6, 4), (7, 7, 1)]

def lines : List ℕ := [20, 22, 19, 23, 11, 10, 9, 8, 0, 19, 22, 12, 22, 8, 11, 20, 19, 23, 22, 10, 3, 20, 2, 1, 0, 23, 8, 3, 22, 19, 12, 9, 2, 0, 23, 22, 20, 1, 8, 10, 0, 12, 22, 23, 9, 8, 23, 10, 19, 11, 2, 23, 8, 2, 8]

def required : List (ℕ × ℕ) := [(40, 8), (41, 7), (42, 6), (43, 5), (43, 6), (44, 4), (44, 5), (45, 3), (45, 4), (46, 2), (46, 3), (46, 4), (47, 1), (47, 2), (47, 3), (48, 0), (48, 1), (48, 2), (48, 3), (48, 4), (49, 0), (49, 1), (49, 2), (49, 3), (50, 0), (50, 1), (50, 2), (50, 3), (51, 0), (51, 1), (52, 0), (52, 1), (53, 0), (53, 1), (54, 0)]

theorem schedule : checkSchedule 11 47 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap60616672
