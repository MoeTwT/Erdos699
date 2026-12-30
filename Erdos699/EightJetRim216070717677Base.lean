module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim216070717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 10), (1, 0, 7), (1, 1, 6), (2, 0, 7), (2, 2, 6), (3, 0, 9), (3, 1, 11), (3, 2, 11), (3, 3, 8), (4, 0, 7), (4, 1, 11), (4, 2, 7), (4, 3, 11), (4, 4, 6), (5, 0, 0), (5, 1, 4), (5, 2, 2), (5, 3, 2), (5, 4, 4), (5, 5, 0), (6, 1, 8), (6, 2, 6), (6, 3, 8), (6, 4, 6), (6, 5, 8), (6, 6, 3), (7, 2, 9), (7, 3, 11), (7, 4, 11), (7, 5, 9)]

def lines : List ℕ := [10, 9, 8, 11, 23, 9, 1, 11, 0, 3, 2, 1, 0, 2, 23, 20, 22, 23, 19, 20, 23, 9, 8, 1, 10, 3, 0, 22, 23, 1, 19, 9, 23, 8, 22, 19, 23, 20, 0, 9, 0, 3, 8, 19, 11, 22, 23, 1, 8]

def required : List (ℕ × ℕ) := [(30, 14), (37, 7), (37, 8), (37, 9), (38, 6), (38, 7), (41, 3), (42, 2), (43, 1), (43, 2), (44, 0), (44, 1), (44, 2), (44, 3), (45, 0), (45, 1), (45, 2), (46, 0), (46, 1), (47, 0), (47, 1), (48, 0)]

theorem schedule : checkSchedule 11 43 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim216070717677
