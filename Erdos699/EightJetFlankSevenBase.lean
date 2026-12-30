module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for the grid outside (7,2) and (7,5) -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.FlankSeven
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 9), (1, 0, 6), (1, 1, 6), (2, 0, 4), (2, 1, 2), (2, 2, 4), (3, 0, 8), (3, 1, 10), (3, 2, 10), (3, 3, 8), (4, 0, 7), (4, 1, 6), (4, 2, 10), (4, 3, 6), (4, 4, 7), (5, 0, 0), (5, 1, 2), (5, 2, 3), (5, 3, 3), (5, 4, 2), (5, 5, 0), (6, 0, 1), (6, 1, 5), (6, 2, 10), (6, 3, 7), (6, 4, 10), (6, 5, 4), (6, 6, 1), (7, 0, 1), (7, 1, 5), (7, 3, 12), (7, 4, 12), (7, 6, 5), (7, 7, 2)]

def lines : List ℕ := [23, 2, 3, 0, 1, 2, 22, 0, 10, 19, 23, 20, 19, 23, 22, 8, 22, 20, 23, 4, 0, 2, 19, 3, 4, 1, 23, 2, 0, 8, 11, 3, 2, 4, 1, 9, 4, 0, 2, 3, 10, 23, 23, 10, 8, 12, 19, 8]

def required : List (ℕ × ℕ) := [(32, 8), (33, 7), (33, 8), (34, 6), (35, 5), (36, 4), (36, 5), (37, 3), (37, 4), (38, 2), (38, 3), (38, 4), (39, 1), (39, 2), (39, 3), (40, 0), (40, 1), (40, 2), (40, 3), (40, 4), (40, 5), (41, 0), (41, 1), (41, 2), (41, 3), (41, 4), (42, 0), (42, 1), (42, 2), (43, 0), (43, 1), (43, 2), (44, 0), (44, 1), (44, 2), (45, 0), (45, 1), (46, 0), (47, 0)]

theorem schedule : checkSchedule 11 39 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.FlankSeven
