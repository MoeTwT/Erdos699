module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for the grid outside (1,0) and (2,2) -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Near12
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 13), (1, 1, 15), (2, 0, 6), (2, 1, 6), (3, 0, 13), (3, 1, 11), (3, 2, 15), (3, 3, 11), (4, 0, 10), (4, 1, 9), (4, 2, 11), (4, 3, 12), (4, 4, 8), (5, 0, 0), (5, 1, 2), (5, 2, 5), (5, 3, 4), (5, 4, 5), (5, 5, 0), (6, 0, 3), (6, 1, 5), (6, 2, 11), (6, 3, 11), (6, 4, 10), (6, 5, 8), (6, 6, 1), (7, 0, 1), (7, 1, 3), (7, 2, 9), (7, 3, 12), (7, 4, 12), (7, 5, 8), (7, 6, 6), (7, 7, 0)]

def lines : List ℕ := [2, 23, 19, 9, 8, 20, 22, 10, 11, 8, 11, 23, 20, 9, 8, 1, 3, 0, 2, 10, 9, 22, 19, 19, 8, 2, 23, 8, 3, 0, 1, 0, 22, 23, 9, 11, 12, 10, 8, 2, 11, 12, 1, 9, 12, 23, 1, 22, 20, 19, 8, 23, 11, 8, 8, 20, 4, 19, 8, 22, 9, 23, 22, 17]

def required : List (ℕ × ℕ) := [(40, 13), (45, 8), (46, 7), (47, 6), (48, 5), (48, 6), (49, 4), (49, 5), (49, 6), (50, 3), (50, 4), (50, 5), (50, 6), (50, 7), (50, 8), (51, 2), (51, 3), (51, 4), (52, 1), (52, 2), (52, 3), (52, 4), (53, 0), (53, 1), (53, 2), (53, 3), (53, 4), (53, 5), (53, 6), (54, 0), (54, 1), (54, 2), (54, 3), (54, 4), (55, 0), (55, 1), (55, 2), (55, 3), (56, 0), (56, 1), (56, 2), (56, 3), (57, 0), (57, 1), (57, 2), (58, 0), (58, 1), (58, 2), (59, 0), (59, 1), (60, 0), (60, 1), (61, 0), (62, 0), (63, 0)]

theorem schedule : checkSchedule 11 52 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Near12
