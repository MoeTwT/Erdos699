module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim226070717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 14), (1, 0, 8), (1, 1, 9), (2, 0, 8), (2, 1, 10), (3, 0, 14), (3, 1, 14), (3, 2, 16), (3, 3, 15), (4, 0, 10), (4, 1, 12), (4, 2, 12), (4, 3, 12), (4, 4, 11), (5, 0, 1), (5, 1, 3), (5, 2, 5), (5, 3, 3), (5, 4, 3), (5, 5, 2), (6, 1, 9), (6, 2, 11), (6, 3, 11), (6, 4, 9), (6, 5, 9), (6, 6, 8), (7, 2, 15), (7, 3, 15), (7, 4, 15), (7, 5, 13)]

def lines : List ℕ := [19, 23, 22, 8, 20, 10, 9, 23, 19, 20, 2, 8, 1, 23, 0, 11, 23, 2, 22, 0, 19, 9, 3, 1, 23, 22, 20, 19, 23, 8, 9, 23, 10, 11, 8, 0, 2, 1, 19, 23, 22, 0, 20, 23, 9, 3, 8, 10, 2, 19, 3, 22, 23, 8, 20, 19, 23, 22, 11, 8, 9, 0, 1, 23, 8, 22, 18, 8]

def required : List (ℕ × ℕ) := [(42, 19), (45, 16), (52, 9), (53, 8), (54, 7), (56, 5), (57, 4), (58, 3), (58, 4), (59, 2), (59, 3), (60, 1), (60, 2), (60, 3), (61, 0), (61, 1), (61, 2), (61, 3), (61, 4), (62, 0), (62, 1), (62, 2), (62, 3), (63, 0), (63, 1), (64, 0), (64, 1), (65, 0), (66, 0), (67, 0)]

theorem schedule : checkSchedule 11 60 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim226070717677
