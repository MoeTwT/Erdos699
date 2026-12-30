module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim62
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 13), (1, 0, 9), (1, 1, 9), (2, 0, 4), (2, 1, 4), (2, 2, 7), (3, 0, 12), (3, 1, 13), (3, 2, 16), (3, 3, 13), (4, 0, 11), (4, 1, 9), (4, 2, 13), (4, 3, 10), (4, 4, 10), (5, 0, 0), (5, 1, 4), (5, 2, 5), (5, 3, 3), (5, 4, 3), (5, 5, 0), (6, 0, 3), (6, 1, 9), (6, 3, 13), (6, 4, 14), (6, 5, 8), (6, 6, 2), (7, 0, 0), (7, 1, 3), (7, 2, 12), (7, 3, 15), (7, 4, 13), (7, 5, 8), (7, 6, 2), (7, 7, 0)]

def lines : List ℕ := [10, 19, 20, 3, 9, 8, 23, 19, 22, 20, 23, 19, 8, 11, 0, 2, 22, 23, 20, 19, 1, 23, 8, 2, 22, 0, 3, 0, 23, 22, 1, 20, 9, 23, 2, 19, 22, 10, 0, 8, 23, 4, 10, 19, 0, 23, 1, 22, 3, 0, 3, 4, 2, 9, 22, 12, 10, 8, 23, 2, 11, 8, 19, 23, 22, 19, 8]

def required : List (ℕ × ℕ) := [(45, 11), (46, 10), (47, 9), (47, 10), (47, 11), (48, 8), (48, 9), (48, 10), (48, 11), (49, 7), (50, 6), (50, 7), (51, 5), (51, 6), (51, 7), (52, 4), (52, 5), (52, 6), (52, 7), (52, 8), (52, 9), (53, 3), (53, 4), (54, 2), (54, 3), (54, 4), (55, 1), (55, 2), (55, 3), (55, 4), (56, 0), (56, 1), (56, 2), (56, 3), (56, 4), (57, 0), (57, 1), (57, 2), (57, 3), (57, 4), (58, 0), (58, 1), (58, 2), (58, 3), (59, 0), (59, 1), (59, 2), (59, 3), (60, 0), (60, 1), (60, 2), (61, 0), (61, 1), (61, 2), (62, 0), (62, 1), (63, 0), (64, 0), (65, 0), (66, 0)]

theorem schedule : checkSchedule 11 55 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim62
