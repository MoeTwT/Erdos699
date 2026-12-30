module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Single51
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 11), (1, 0, 9), (1, 1, 7), (2, 0, 5), (2, 1, 3), (2, 2, 5), (3, 0, 12), (3, 1, 11), (3, 2, 13), (3, 3, 12), (4, 0, 7), (4, 1, 9), (4, 2, 12), (4, 3, 11), (4, 4, 8), (5, 1, 12), (6, 0, 1), (6, 1, 3), (6, 2, 9), (6, 3, 12), (6, 4, 10), (6, 5, 6), (6, 6, 2), (7, 0, 0), (7, 1, 2), (7, 2, 8), (7, 3, 11), (7, 4, 12), (7, 5, 9), (7, 6, 5), (7, 7, 1)]

def lines : List ℕ := [10, 9, 8, 3, 2, 11, 0, 1, 10, 23, 11, 2, 9, 8, 3, 10, 19, 12, 11, 12, 9, 20, 8, 19, 23, 1, 0, 11, 10, 22, 3, 2, 8, 12, 11, 9, 23, 10, 19, 4, 3, 2, 8, 9, 11, 1, 0, 4, 1, 10, 12, 21, 0, 21, 2, 22, 21, 8, 23, 21, 20, 8]

def required : List (ℕ × ℕ) := [(37, 13), (41, 9), (42, 8), (43, 7), (44, 6), (44, 7), (45, 5), (45, 6), (45, 7), (46, 4), (46, 5), (46, 6), (46, 7), (47, 3), (47, 4), (47, 5), (48, 2), (48, 3), (48, 4), (48, 5), (49, 1), (49, 2), (49, 3), (49, 4), (50, 0), (50, 1), (50, 2), (50, 3), (50, 4), (50, 5), (50, 6), (51, 0), (51, 1), (51, 2), (51, 3), (52, 0), (52, 1), (52, 2), (52, 3), (53, 0), (53, 1), (53, 2), (54, 0), (54, 1), (54, 2), (55, 0), (55, 1), (56, 0), (56, 1), (57, 0), (57, 1), (58, 0), (59, 0), (60, 0), (61, 0)]

theorem schedule : checkSchedule 11 49 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Single51
