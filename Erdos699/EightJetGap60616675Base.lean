module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap60616675
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 11), (1, 0, 7), (1, 1, 8), (2, 0, 6), (2, 1, 5), (2, 2, 4), (3, 0, 12), (3, 1, 14), (3, 2, 11), (3, 3, 11), (4, 0, 9), (4, 1, 10), (4, 2, 10), (4, 3, 8), (4, 4, 9), (5, 0, 0), (5, 1, 3), (5, 2, 2), (5, 3, 3), (5, 4, 2), (5, 5, 0), (6, 2, 12), (6, 3, 12), (6, 4, 14), (6, 5, 9), (7, 0, 2), (7, 1, 6), (7, 2, 8), (7, 3, 11), (7, 4, 12), (7, 6, 5), (7, 7, 2)]

def lines : List ℕ := [0, 22, 11, 1, 19, 20, 22, 8, 23, 19, 22, 20, 10, 23, 9, 8, 2, 0, 22, 1, 19, 22, 23, 20, 19, 22, 3, 0, 10, 23, 11, 8, 22, 19, 20, 23, 10, 9, 12, 23, 0, 4, 10, 2, 19, 11, 8, 8, 3, 12, 1, 4, 0, 23, 22, 19, 8]

def required : List (ℕ × ℕ) := [(41, 9), (42, 8), (43, 7), (44, 6), (44, 7), (45, 5), (45, 6), (46, 4), (46, 5), (46, 6), (46, 7), (46, 8), (47, 3), (47, 4), (48, 2), (48, 3), (48, 4), (49, 1), (49, 2), (49, 3), (50, 0), (50, 1), (50, 2), (50, 3), (50, 4), (51, 0), (51, 1), (51, 2), (51, 3), (52, 0), (52, 1), (52, 2), (53, 0), (53, 1), (54, 0), (54, 1), (55, 0), (55, 1), (56, 0)]

theorem schedule : checkSchedule 11 49 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap60616675
