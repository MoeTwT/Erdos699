module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Single52
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 10), (1, 0, 7), (1, 1, 7), (2, 0, 5), (2, 1, 6), (2, 2, 2), (3, 0, 9), (3, 1, 13), (3, 2, 10), (3, 3, 13), (4, 0, 10), (4, 1, 7), (4, 2, 7), (4, 3, 11), (4, 4, 10), (5, 2, 10), (6, 0, 2), (6, 1, 7), (6, 2, 8), (6, 3, 8), (6, 4, 11), (6, 5, 7), (6, 6, 2), (7, 0, 0), (7, 1, 4), (7, 2, 5), (7, 3, 13), (7, 4, 9), (7, 5, 8), (7, 6, 4), (7, 7, 0)]

def lines : List ℕ := [19, 9, 22, 20, 23, 19, 8, 11, 20, 10, 23, 8, 9, 3, 1, 22, 0, 2, 10, 3, 8, 10, 11, 12, 19, 11, 9, 8, 12, 0, 10, 3, 1, 2, 23, 22, 0, 20, 10, 12, 11, 4, 9, 19, 3, 11, 1, 8, 12, 22, 21, 8, 23, 21, 10, 23, 21, 8]

def required : List (ℕ × ℕ) := [(40, 7), (41, 6), (41, 7), (42, 5), (42, 6), (43, 4), (43, 5), (43, 6), (44, 3), (44, 4), (44, 5), (44, 6), (45, 2), (45, 3), (45, 4), (46, 1), (46, 2), (46, 3), (46, 4), (47, 0), (47, 1), (47, 2), (47, 3), (47, 4), (47, 5), (48, 0), (48, 1), (48, 2), (48, 3), (49, 0), (49, 1), (49, 2), (50, 0), (50, 1), (50, 2), (51, 0), (51, 1), (51, 2), (52, 0), (52, 1), (53, 0), (53, 1), (54, 0), (54, 1), (55, 0), (56, 0), (57, 0)]

theorem schedule : checkSchedule 11 46 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Single52
