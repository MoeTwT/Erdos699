module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Later505154556066707176
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 11), (1, 0, 9), (1, 1, 8), (2, 0, 4), (2, 1, 7), (2, 2, 3), (3, 0, 13), (3, 1, 13), (3, 2, 13), (3, 3, 12), (4, 0, 12), (4, 1, 10), (4, 2, 7), (4, 3, 10), (4, 4, 10), (5, 2, 6), (5, 3, 6), (6, 1, 11), (6, 2, 11), (6, 3, 9), (6, 4, 10), (6, 5, 10), (7, 2, 10), (7, 3, 13), (7, 4, 12), (7, 5, 9), (7, 7, 5)]

def lines : List ℕ := [22, 0, 23, 19, 22, 3, 20, 1, 19, 2, 20, 23, 0, 22, 19, 23, 0, 8, 22, 19, 1, 9, 2, 11, 10, 23, 8, 3, 9, 20, 1, 23, 0, 22, 19, 23, 20, 22, 0, 23, 1, 3, 4, 9, 11, 12, 19, 8, 0, 22, 8, 19, 21, 23, 12, 10, 11, 8, 19]

def required : List (ℕ × ℕ) := [(45, 8), (46, 7), (46, 8), (47, 6), (47, 7), (47, 8), (47, 9), (48, 5), (49, 4), (49, 5), (50, 3), (50, 4), (51, 2), (51, 3), (52, 1), (52, 2), (52, 3), (53, 0), (53, 1), (53, 2), (53, 3), (53, 4), (53, 5), (54, 0), (54, 1), (54, 2), (55, 0), (55, 1), (55, 2), (56, 0), (56, 1), (57, 0), (57, 1), (58, 0)]

theorem schedule : checkSchedule 11 52 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Later505154556066707176
