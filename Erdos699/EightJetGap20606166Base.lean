module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap20606166
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 16), (1, 0, 9), (1, 1, 9), (2, 1, 10), (2, 2, 9), (3, 0, 17), (3, 1, 18), (3, 2, 14), (3, 3, 16), (4, 0, 14), (4, 1, 13), (4, 2, 13), (4, 3, 12), (4, 4, 11), (5, 0, 2), (5, 1, 5), (5, 2, 3), (5, 3, 6), (5, 4, 2), (5, 5, 0), (6, 2, 17), (6, 3, 18), (6, 4, 18), (6, 5, 12), (7, 0, 4), (7, 1, 7), (7, 2, 9), (7, 3, 14), (7, 4, 12), (7, 5, 10), (7, 6, 4), (7, 7, 1)]

def lines : List ℕ := [22, 20, 19, 19, 22, 3, 23, 20, 1, 2, 0, 8, 22, 10, 22, 9, 8, 0, 19, 23, 22, 11, 10, 8, 1, 19, 22, 11, 20, 3, 23, 0, 22, 2, 0, 10, 8, 1, 3, 2, 0, 1, 22, 19, 20, 23, 22, 19, 0, 3, 10, 12, 11, 9, 4, 12, 19, 0, 22, 1, 2, 8, 23, 9, 8, 22, 1, 23, 23, 10, 0, 23, 9, 8, 22, 8]

def required : List (ℕ × ℕ) := [(53, 14), (53, 15), (53, 16), (58, 9), (59, 8), (59, 9), (60, 7), (60, 8), (60, 9), (61, 6), (61, 7), (61, 8), (62, 5), (62, 6), (62, 7), (62, 8), (62, 9), (62, 10), (63, 4), (63, 5), (64, 3), (64, 4), (65, 2), (65, 3), (65, 4), (66, 1), (66, 2), (66, 3), (66, 4), (67, 0), (67, 1), (67, 2), (67, 3), (67, 4), (67, 5), (67, 6), (68, 0), (68, 1), (68, 2), (68, 3), (69, 0), (69, 1), (69, 2), (69, 3), (70, 0), (70, 1), (70, 2), (70, 3), (71, 0), (71, 1), (72, 0), (72, 1), (73, 0), (73, 1), (74, 0), (75, 0)]

theorem schedule : checkSchedule 11 66 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap20606166
