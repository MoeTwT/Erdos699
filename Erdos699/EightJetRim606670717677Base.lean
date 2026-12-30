module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim606670717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 17), (1, 0, 10), (1, 1, 10), (2, 0, 6), (2, 1, 8), (2, 2, 6), (3, 0, 16), (3, 1, 16), (3, 2, 16), (3, 3, 16), (4, 0, 13), (4, 1, 14), (4, 2, 12), (4, 3, 14), (4, 4, 13), (5, 0, 3), (5, 1, 4), (5, 2, 3), (5, 3, 3), (5, 4, 4), (5, 5, 3), (6, 1, 13), (6, 2, 12), (6, 3, 13), (6, 4, 12), (6, 5, 13), (7, 2, 16), (7, 3, 17), (7, 4, 17), (7, 5, 16)]

def lines : List ℕ := [20, 23, 19, 22, 23, 20, 19, 1, 8, 0, 9, 23, 23, 22, 19, 20, 22, 23, 0, 1, 8, 23, 2, 0, 19, 22, 23, 9, 10, 8, 20, 23, 22, 19, 20, 3, 1, 23, 0, 22, 19, 11, 8, 23, 9, 20, 22, 19, 23, 0, 8, 22, 10, 23, 1, 20, 0, 19, 22, 9, 2, 3, 8, 23, 8, 2, 0, 10, 3, 11, 23, 8, 19, 11, 8, 8]

def required : List (ℕ × ℕ) := [(44, 25), (44, 26), (48, 21), (53, 16), (57, 12), (59, 10), (60, 9), (60, 10), (61, 8), (61, 9), (62, 7), (62, 8), (63, 6), (63, 7), (63, 8), (63, 9), (63, 10), (65, 4), (66, 3), (66, 4), (67, 2), (67, 3), (68, 1), (68, 2), (68, 3), (69, 0), (69, 1), (69, 2), (69, 3), (69, 4), (70, 0), (70, 1), (70, 2), (71, 0), (71, 1), (71, 2), (72, 0), (72, 1), (73, 0), (73, 1), (74, 0), (74, 1), (75, 0)]

theorem schedule : checkSchedule 11 68 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim606670717677
