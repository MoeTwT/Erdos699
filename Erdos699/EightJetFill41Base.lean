module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for the grid outside (4,1) -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Fill41
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 9), (1, 0, 6), (1, 1, 8), (2, 0, 3), (2, 1, 6), (2, 2, 3), (3, 0, 12), (3, 1, 12), (3, 2, 10), (3, 3, 9), (4, 0, 10), (4, 2, 11), (4, 3, 11), (4, 4, 10), (5, 0, 0), (5, 1, 4), (5, 2, 5), (5, 3, 2), (5, 4, 2), (5, 5, 0), (6, 0, 1), (6, 1, 7), (6, 2, 8), (6, 3, 11), (6, 4, 8), (6, 5, 5), (6, 6, 1), (7, 0, 0), (7, 1, 5), (7, 2, 6), (7, 3, 9), (7, 4, 12), (7, 5, 6), (7, 6, 3), (7, 7, 0)]

def lines : List ℕ := [1, 20, 22, 19, 20, 23, 3, 2, 0, 1, 2, 19, 11, 20, 9, 11, 0, 10, 8, 23, 22, 1, 20, 19, 23, 8, 11, 22, 3, 0, 20, 10, 9, 4, 23, 0, 22, 3, 19, 11, 20, 8, 19, 10, 2, 23, 1, 23, 8, 23, 22, 8]

def required : List (ℕ × ℕ) := [(37, 8), (38, 7), (38, 8), (38, 9), (40, 5), (41, 4), (41, 5), (41, 6), (42, 3), (42, 4), (43, 2), (43, 3), (44, 1), (44, 2), (45, 0), (45, 1), (45, 2), (45, 3), (45, 4), (46, 0), (46, 1), (46, 2), (46, 3), (46, 4), (47, 0), (47, 1), (47, 2), (48, 0), (48, 1), (48, 2), (49, 0), (50, 0), (51, 0)]

theorem schedule : checkSchedule 11 44 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Fill41
