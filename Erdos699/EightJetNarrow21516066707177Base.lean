module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 29 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow21516066707177
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 13), (1, 0, 7), (1, 1, 10), (2, 0, 8), (2, 2, 8), (3, 0, 13), (3, 1, 16), (3, 2, 13), (3, 3, 13), (4, 0, 11), (4, 1, 15), (4, 2, 9), (4, 3, 12), (4, 4, 9), (5, 0, 2), (5, 2, 3), (5, 3, 3), (5, 4, 3), (5, 5, 0), (6, 1, 14), (6, 2, 11), (6, 3, 12), (6, 4, 9), (6, 5, 9), (7, 2, 11), (7, 3, 14), (7, 4, 12), (7, 5, 9), (7, 6, 9)]

def lines : List ℕ := [20, 23, 2, 22, 1, 0, 19, 3, 20, 1, 23, 19, 22, 0, 23, 1, 3, 19, 8, 22, 20, 23, 8, 0, 9, 2, 1, 22, 23, 19, 11, 22, 20, 0, 23, 8, 19, 22, 10, 1, 9, 23, 20, 0, 1, 8, 11, 19, 3, 23, 22, 0, 2, 9, 19, 12, 10, 3, 11, 8, 1, 23, 8, 8]

def required : List (ℕ × ℕ) := [(38, 20), (48, 10), (49, 9), (50, 8), (52, 6), (52, 7), (52, 8), (55, 3), (56, 2), (56, 3), (57, 1), (57, 2), (58, 0), (58, 1), (58, 2), (58, 3), (59, 0), (59, 1), (59, 2), (59, 3), (60, 0), (60, 1), (60, 2), (61, 0), (61, 1), (62, 0), (62, 1), (63, 0)]

theorem schedule : checkSchedule 11 57 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow21516066707177
