module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim70717577
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 15), (1, 0, 10), (1, 1, 12), (2, 0, 8), (2, 1, 6), (2, 2, 5), (3, 0, 15), (3, 1, 19), (3, 2, 14), (3, 3, 14), (4, 0, 11), (4, 1, 14), (4, 2, 15), (4, 3, 11), (4, 4, 12), (5, 0, 0), (5, 1, 4), (5, 2, 4), (5, 3, 6), (5, 4, 3), (5, 5, 0), (6, 0, 4), (6, 1, 9), (6, 2, 11), (6, 3, 12), (6, 4, 15), (6, 5, 8), (6, 6, 5), (7, 2, 15), (7, 3, 18), (7, 4, 20), (7, 6, 12)]

def lines : List ℕ := [23, 20, 1, 0, 23, 10, 8, 22, 19, 23, 11, 9, 8, 19, 20, 2, 10, 23, 0, 22, 23, 1, 10, 23, 11, 9, 8, 19, 10, 23, 20, 22, 8, 23, 3, 19, 1, 0, 22, 20, 23, 0, 2, 1, 3, 11, 19, 4, 23, 2, 0, 22, 19, 23, 4, 0, 1, 10, 2, 3, 8, 4, 1, 9, 0, 12, 11, 10, 23, 8, 23, 10, 12, 9, 8, 8]

def required : List (ℕ × ℕ) := [(56, 11), (57, 10), (57, 11), (58, 9), (59, 8), (59, 9), (59, 10), (59, 11), (60, 7), (60, 8), (60, 9), (60, 10), (61, 6), (61, 7), (62, 5), (62, 6), (63, 4), (63, 5), (63, 6), (64, 3), (64, 4), (64, 5), (65, 2), (65, 3), (65, 4), (65, 5), (66, 1), (66, 2), (66, 3), (66, 4), (67, 0), (67, 1), (67, 2), (67, 3), (67, 4), (67, 5), (68, 0), (68, 1), (68, 2), (68, 3), (68, 4), (69, 0), (69, 1), (69, 2), (69, 3), (70, 0), (70, 1), (70, 2), (71, 0), (71, 1), (71, 2), (72, 0), (72, 1), (73, 0), (73, 1), (74, 0), (74, 1), (75, 0)]

theorem schedule : checkSchedule 11 66 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim70717577
