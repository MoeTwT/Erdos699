module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Single20
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 12), (1, 0, 5), (1, 1, 8), (2, 0, 13), (3, 0, 9), (3, 1, 11), (3, 2, 14), (3, 3, 12), (4, 0, 5), (4, 1, 10), (4, 2, 8), (4, 3, 10), (4, 4, 8), (5, 0, 0), (5, 1, 3), (5, 2, 4), (5, 3, 1), (5, 4, 3), (5, 5, 0), (6, 0, 0), (6, 1, 7), (6, 2, 10), (6, 3, 10), (6, 4, 7), (6, 5, 7), (6, 6, 3), (7, 0, 0), (7, 1, 5), (7, 2, 8), (7, 3, 10), (7, 4, 10), (7, 5, 5), (7, 6, 5), (7, 7, 1)]

def lines : List ℕ := [1, 2, 10, 19, 23, 8, 0, 22, 9, 0, 19, 3, 22, 2, 1, 11, 8, 9, 10, 11, 3, 0, 2, 23, 20, 8, 23, 8, 3, 1, 0, 2, 10, 3, 9, 22, 11, 8, 0, 9, 23, 0, 2, 20, 1, 23, 2, 10, 19, 0, 23, 20, 18, 2, 23, 18]

def required : List (ℕ × ℕ) := [(40, 7), (41, 6), (42, 5), (42, 6), (43, 4), (43, 5), (44, 3), (44, 4), (44, 5), (45, 2), (45, 3), (45, 4), (46, 1), (46, 2), (46, 3), (46, 4), (47, 0), (47, 1), (47, 2), (47, 3), (47, 4), (47, 5), (47, 6), (48, 0), (48, 1), (48, 2), (48, 3), (49, 0), (49, 1), (49, 2), (49, 3), (50, 0), (50, 1), (50, 2), (51, 0), (51, 1), (52, 0), (52, 1), (53, 0), (53, 1), (54, 0), (55, 0)]

theorem schedule : checkSchedule 11 46 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Single20
