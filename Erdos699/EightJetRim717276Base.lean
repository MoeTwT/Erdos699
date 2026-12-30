module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim717276
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 11), (1, 0, 7), (1, 1, 7), (2, 0, 2), (2, 1, 5), (2, 2, 4), (3, 0, 10), (3, 1, 12), (3, 2, 14), (3, 3, 10), (4, 0, 8), (4, 1, 9), (4, 2, 10), (4, 3, 9), (4, 4, 7), (5, 0, 0), (5, 1, 3), (5, 2, 3), (5, 3, 1), (5, 4, 2), (5, 5, 0), (6, 0, 2), (6, 1, 7), (6, 2, 11), (6, 3, 8), (6, 4, 8), (6, 5, 6), (6, 6, 1), (7, 0, 4), (7, 3, 14), (7, 4, 13), (7, 5, 10), (7, 7, 3)]

def lines : List ℕ := [19, 23, 9, 22, 8, 19, 11, 20, 23, 2, 20, 1, 23, 10, 19, 9, 22, 23, 0, 1, 8, 3, 22, 23, 2, 0, 19, 20, 23, 23, 19, 22, 20, 0, 23, 8, 1, 12, 10, 19, 9, 22, 0, 3, 12, 11, 23, 2, 8, 2, 23, 8, 19, 8, 4, 8]

def required : List (ℕ × ℕ) := [(37, 10), (38, 9), (39, 8), (40, 7), (41, 6), (41, 7), (42, 5), (43, 4), (43, 5), (44, 3), (44, 4), (44, 5), (45, 2), (45, 3), (45, 4), (46, 1), (46, 2), (46, 3), (46, 4), (47, 0), (47, 1), (47, 2), (47, 3), (47, 4), (47, 5), (47, 6), (48, 0), (48, 1), (48, 2), (48, 3), (48, 4), (49, 0), (49, 1), (49, 2), (49, 3), (50, 0), (50, 1), (50, 2), (51, 0), (51, 1), (51, 2), (52, 0), (52, 1), (53, 0), (53, 1), (54, 0), (54, 1), (55, 0)]

theorem schedule : checkSchedule 11 46 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim717276
