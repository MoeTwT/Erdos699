module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim70717277
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 13), (1, 0, 6), (1, 1, 8), (2, 0, 4), (2, 1, 6), (2, 2, 7), (3, 0, 12), (3, 1, 13), (3, 2, 14), (3, 3, 12), (4, 0, 10), (4, 1, 12), (4, 2, 12), (4, 3, 10), (4, 4, 8), (5, 0, 0), (5, 1, 4), (5, 2, 5), (5, 3, 2), (5, 4, 0), (5, 5, 0), (6, 0, 5), (6, 1, 9), (6, 2, 12), (6, 3, 10), (6, 4, 7), (6, 5, 5), (6, 6, 3), (7, 3, 16), (7, 4, 14), (7, 5, 11), (7, 6, 9)]

def lines : List ℕ := [11, 8, 10, 20, 23, 19, 22, 1, 23, 2, 0, 19, 20, 1, 23, 3, 2, 23, 19, 0, 22, 20, 23, 1, 2, 3, 23, 0, 3, 2, 1, 19, 8, 23, 22, 0, 20, 23, 19, 22, 8, 23, 2, 20, 19, 22, 11, 8, 12, 0, 23, 9, 0, 9, 23, 10, 8, 23, 19, 8, 22, 20, 8]

def required : List (ℕ × ℕ) := [(48, 6), (49, 5), (49, 6), (50, 4), (50, 5), (50, 6), (51, 3), (51, 4), (51, 5), (51, 6), (51, 7), (52, 2), (52, 3), (53, 1), (53, 2), (53, 3), (54, 0), (54, 1), (54, 2), (54, 3), (55, 0), (55, 1), (55, 2), (55, 3), (56, 0), (56, 1), (56, 2), (57, 0), (57, 1), (58, 0), (58, 1), (59, 0), (59, 1), (60, 0), (61, 0), (62, 0)]

theorem schedule : checkSchedule 11 53 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim70717277
