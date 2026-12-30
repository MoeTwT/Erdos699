module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim6170717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 10), (1, 0, 8), (1, 1, 10), (2, 0, 4), (2, 1, 9), (2, 2, 4), (3, 0, 12), (3, 1, 15), (3, 2, 13), (3, 3, 12), (4, 0, 10), (4, 1, 14), (4, 2, 10), (4, 3, 12), (4, 4, 9), (5, 0, 0), (5, 1, 5), (5, 2, 2), (5, 3, 2), (5, 4, 2), (5, 5, 0), (6, 0, 7), (6, 2, 10), (6, 3, 11), (6, 4, 9), (6, 5, 9), (6, 6, 6), (7, 2, 13), (7, 3, 15), (7, 4, 14), (7, 5, 12)]

def lines : List ℕ := [20, 22, 23, 20, 19, 19, 23, 1, 22, 20, 23, 1, 0, 3, 9, 23, 19, 22, 8, 23, 2, 1, 0, 23, 11, 9, 10, 20, 8, 19, 23, 1, 22, 3, 23, 0, 2, 1, 19, 20, 23, 9, 22, 8, 11, 10, 3, 19, 2, 8, 11, 9, 10, 0, 12, 8, 23, 23, 22, 1, 8]

def required : List (ℕ × ℕ) := [(44, 12), (50, 6), (51, 5), (52, 4), (53, 3), (53, 4), (53, 5), (54, 2), (54, 3), (54, 4), (54, 5), (55, 1), (55, 2), (56, 0), (56, 1), (56, 2), (56, 3), (56, 4), (57, 0), (57, 1), (58, 0), (58, 1), (59, 0), (59, 1), (60, 0)]

theorem schedule : checkSchedule 11 55 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim6170717677
