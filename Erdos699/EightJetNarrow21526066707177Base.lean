module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 29 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow21526066707177
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 17), (1, 0, 10), (1, 1, 12), (2, 0, 10), (2, 2, 11), (3, 0, 18), (3, 1, 18), (3, 2, 17), (3, 3, 17), (4, 0, 13), (4, 1, 17), (4, 2, 13), (4, 3, 14), (4, 4, 12), (5, 0, 2), (5, 1, 6), (5, 3, 4), (5, 4, 3), (5, 5, 1), (6, 1, 14), (6, 2, 14), (6, 3, 16), (6, 4, 12), (6, 5, 11), (7, 2, 14), (7, 3, 16), (7, 4, 16), (7, 5, 12), (7, 6, 11)]

def lines : List ℕ := [19, 2, 23, 0, 20, 22, 19, 8, 20, 23, 11, 22, 1, 23, 8, 19, 0, 10, 23, 9, 3, 22, 8, 1, 0, 22, 20, 19, 2, 23, 0, 22, 1, 23, 3, 2, 0, 11, 20, 19, 8, 1, 23, 22, 19, 20, 9, 10, 8, 23, 22, 0, 19, 1, 3, 2, 23, 0, 20, 3, 22, 19, 23, 8, 1, 9, 11, 8, 23, 4, 22, 19, 20, 0, 23, 19, 8, 22, 20, 8]

def required : List (ℕ × ℕ) := [(39, 33), (54, 18), (55, 17), (60, 12), (63, 9), (64, 8), (64, 9), (65, 7), (66, 6), (66, 7), (66, 8), (66, 9), (68, 4), (69, 3), (70, 2), (70, 3), (71, 1), (71, 2), (71, 3), (72, 0), (72, 1), (72, 2), (72, 3), (73, 0), (73, 1), (73, 2), (73, 3), (74, 0), (74, 1), (75, 0), (75, 1), (76, 0), (76, 1), (77, 0), (78, 0), (79, 0)]

theorem schedule : checkSchedule 11 71 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow21526066707177
