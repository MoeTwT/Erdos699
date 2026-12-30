module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap22606166
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 16), (1, 0, 8), (1, 1, 12), (2, 0, 8), (2, 1, 9), (3, 0, 15), (3, 1, 16), (3, 2, 16), (3, 3, 17), (4, 0, 12), (4, 1, 13), (4, 2, 13), (4, 3, 11), (4, 4, 13), (5, 0, 0), (5, 1, 5), (5, 2, 5), (5, 3, 3), (5, 4, 2), (5, 5, 1), (6, 2, 19), (6, 3, 17), (6, 4, 16), (6, 5, 12), (7, 0, 2), (7, 1, 7), (7, 2, 11), (7, 3, 13), (7, 4, 12), (7, 5, 8), (7, 6, 4), (7, 7, 3)]

def lines : List ℕ := [2, 1, 19, 22, 22, 19, 0, 3, 8, 2, 20, 1, 0, 22, 23, 22, 19, 20, 22, 9, 10, 8, 11, 20, 8, 23, 19, 22, 19, 22, 10, 0, 2, 23, 8, 1, 22, 8, 3, 11, 20, 0, 23, 9, 2, 12, 8, 10, 11, 3, 22, 1, 23, 9, 12, 2, 0, 8, 8, 4, 10, 12, 1, 23, 22, 19, 11, 9, 8, 23, 22, 19, 8, 8]

def required : List (ℕ × ℕ) := [(48, 18), (51, 15), (55, 11), (56, 10), (56, 11), (56, 12), (57, 9), (57, 10), (57, 11), (57, 12), (58, 8), (59, 7), (59, 8), (60, 6), (60, 7), (61, 5), (61, 6), (62, 4), (62, 5), (62, 6), (63, 3), (63, 4), (63, 5), (64, 2), (64, 3), (64, 4), (64, 5), (65, 1), (65, 2), (65, 3), (65, 4), (65, 5), (65, 6), (65, 7), (66, 0), (66, 1), (66, 2), (66, 3), (66, 4), (67, 0), (67, 1), (67, 2), (67, 3), (68, 0), (68, 1), (68, 2), (69, 0), (69, 1), (70, 0), (70, 1), (71, 0), (71, 1), (72, 0), (72, 1), (73, 0)]

theorem schedule : checkSchedule 11 65 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap22606166
