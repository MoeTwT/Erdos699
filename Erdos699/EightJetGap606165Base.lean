module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap606165
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 11), (1, 0, 9), (1, 1, 8), (2, 0, 4), (2, 1, 7), (2, 2, 3), (3, 0, 12), (3, 1, 13), (3, 2, 13), (3, 3, 11), (4, 0, 10), (4, 1, 11), (4, 2, 9), (4, 3, 11), (4, 4, 8), (5, 0, 0), (5, 1, 4), (5, 2, 2), (5, 3, 2), (5, 4, 3), (5, 5, 0), (6, 2, 14), (6, 3, 14), (6, 4, 13), (6, 6, 7), (7, 0, 2), (7, 1, 6), (7, 2, 7), (7, 3, 10), (7, 4, 9), (7, 5, 6), (7, 6, 5), (7, 7, 0)]

def lines : List ℕ := [0, 20, 1, 2, 22, 19, 3, 22, 1, 19, 22, 23, 20, 9, 22, 19, 0, 23, 20, 22, 3, 8, 1, 9, 0, 19, 23, 2, 22, 19, 0, 20, 11, 10, 22, 8, 23, 22, 9, 8, 1, 0, 23, 2, 4, 10, 12, 19, 3, 8, 4, 22, 11, 9, 12, 8, 1, 8]

def required : List (ℕ × ℕ) := [(42, 9), (43, 8), (44, 7), (45, 6), (46, 5), (46, 6), (47, 4), (47, 5), (48, 3), (48, 4), (48, 5), (48, 6), (49, 2), (49, 3), (50, 1), (50, 2), (50, 3), (51, 0), (51, 1), (51, 2), (51, 3), (51, 4), (52, 0), (52, 1), (52, 2), (52, 3), (53, 0), (53, 1), (53, 2), (54, 0), (54, 1), (55, 0), (55, 1), (56, 0), (56, 1), (57, 0)]

theorem schedule : checkSchedule 11 50 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap606165
