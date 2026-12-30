module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 30 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow206066707177
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 18), (1, 0, 11), (1, 1, 11), (2, 1, 9), (2, 2, 10), (3, 0, 20), (3, 1, 19), (3, 2, 14), (3, 3, 17), (4, 0, 16), (4, 1, 15), (4, 2, 15), (4, 3, 12), (4, 4, 13), (5, 0, 4), (5, 1, 3), (5, 2, 3), (5, 3, 5), (5, 4, 0), (5, 5, 1), (6, 1, 14), (6, 2, 14), (6, 3, 16), (6, 4, 16), (6, 5, 11), (7, 2, 13), (7, 3, 15), (7, 4, 15), (7, 5, 15), (7, 6, 10)]

def lines : List ℕ := [22, 20, 19, 23, 8, 22, 1, 0, 23, 0, 19, 20, 22, 23, 1, 10, 2, 0, 8, 11, 19, 20, 22, 23, 10, 0, 22, 8, 19, 23, 1, 20, 19, 9, 22, 23, 8, 10, 3, 0, 22, 11, 2, 20, 23, 0, 8, 19, 23, 22, 1, 0, 3, 10, 2, 11, 8, 20, 23, 22, 19, 0, 3, 0, 10, 1, 2, 23, 9, 1, 22, 19, 20, 23, 8, 23, 8, 22, 18, 8]

def required : List (ℕ × ℕ) := [(47, 26), (52, 21), (60, 13), (60, 14), (60, 15), (61, 12), (61, 13), (64, 9), (64, 10), (65, 8), (65, 9), (65, 10), (66, 7), (67, 6), (68, 5), (68, 6), (68, 7), (68, 8), (69, 4), (70, 3), (71, 2), (71, 3), (72, 1), (72, 2), (73, 0), (73, 1), (73, 2), (73, 3), (74, 0), (74, 1), (74, 2), (75, 0), (75, 1), (76, 0), (76, 1), (77, 0), (78, 0), (79, 0)]

theorem schedule : checkSchedule 11 72 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow206066707177
