module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for the grid outside (1,0) and (2,0) -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Near10
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 10), (1, 1, 8), (2, 1, 5), (2, 2, 3), (3, 0, 10), (3, 1, 8), (3, 2, 9), (3, 3, 6), (4, 0, 8), (4, 1, 5), (4, 2, 7), (4, 3, 7), (4, 4, 4), (5, 0, 0), (5, 1, 0), (5, 2, 1), (5, 3, 2), (5, 4, 2), (5, 5, 0), (6, 0, 3), (6, 1, 3), (6, 2, 7), (6, 3, 7), (6, 4, 8), (6, 5, 5), (6, 6, 0), (7, 0, 1), (7, 1, 1), (7, 2, 5), (7, 3, 8), (7, 4, 8), (7, 5, 6), (7, 6, 3), (7, 7, 0)]

def lines : List ℕ := [0, 9, 2, 11, 3, 10, 0, 1, 2, 22, 8, 23, 19, 0, 20, 9, 23, 19, 22, 8, 10, 23, 0, 1, 22, 11, 20, 3, 10, 23, 19, 12, 0, 8, 2, 8, 4, 9, 8, 23, 22, 17]

def required : List (ℕ × ℕ) := [(30, 5), (31, 4), (31, 5), (32, 3), (32, 4), (32, 5), (33, 2), (33, 3), (33, 4), (33, 5), (33, 6), (34, 1), (34, 2), (35, 0), (35, 1), (35, 2), (35, 3), (35, 4), (36, 0), (36, 1), (36, 2), (36, 3), (37, 0), (37, 1), (37, 2), (38, 0), (38, 1), (38, 2), (39, 0), (39, 1), (40, 0), (41, 0)]

theorem schedule : checkSchedule 11 34 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Near10
