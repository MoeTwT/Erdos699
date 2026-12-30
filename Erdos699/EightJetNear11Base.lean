module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for the grid outside (1,0) and (2,1) -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Near11
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 10), (1, 1, 11), (2, 0, 6), (2, 2, 4), (3, 0, 9), (3, 1, 9), (3, 2, 11), (3, 3, 7), (4, 0, 7), (4, 1, 8), (4, 2, 7), (4, 3, 10), (4, 4, 5), (5, 0, 0), (5, 1, 2), (5, 2, 2), (5, 3, 2), (5, 4, 4), (5, 5, 0), (6, 0, 2), (6, 1, 5), (6, 2, 7), (6, 3, 8), (6, 4, 7), (6, 5, 7), (6, 6, 0), (7, 0, 0), (7, 1, 3), (7, 2, 5), (7, 3, 8), (7, 4, 8), (7, 5, 5), (7, 6, 5), (7, 7, 0)]

def lines : List ℕ := [1, 8, 9, 10, 11, 3, 9, 2, 0, 1, 0, 9, 8, 11, 23, 2, 10, 22, 8, 20, 11, 19, 22, 0, 23, 3, 1, 9, 8, 12, 19, 2, 23, 10, 3, 20, 0, 22, 17, 8, 23, 19, 8, 9, 4, 17]

def required : List (ℕ × ℕ) := [(33, 6), (34, 5), (35, 4), (36, 3), (36, 4), (37, 2), (37, 3), (38, 1), (38, 2), (38, 3), (39, 0), (39, 1), (39, 2), (39, 3), (39, 4), (40, 0), (40, 1), (40, 2), (41, 0), (41, 1), (41, 2), (42, 0), (42, 1), (42, 2), (43, 0), (43, 1), (44, 0), (44, 1), (45, 0)]

theorem schedule : checkSchedule 11 38 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Near11
