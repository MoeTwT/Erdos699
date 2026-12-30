module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 30 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow206065707177
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 14), (1, 0, 11), (1, 1, 8), (2, 1, 10), (2, 2, 8), (3, 0, 16), (3, 1, 15), (3, 2, 13), (3, 3, 13), (4, 0, 12), (4, 1, 12), (4, 2, 12), (4, 3, 12), (4, 4, 9), (5, 0, 2), (5, 1, 2), (5, 2, 3), (5, 3, 5), (5, 4, 2), (5, 5, 0), (6, 1, 10), (6, 2, 11), (6, 3, 14), (6, 4, 13), (6, 6, 7), (7, 2, 10), (7, 3, 13), (7, 4, 13), (7, 5, 12), (7, 6, 9)]

def lines : List ℕ := [19, 8, 10, 11, 9, 22, 23, 20, 19, 0, 23, 22, 20, 1, 19, 3, 2, 0, 23, 8, 10, 1, 0, 9, 22, 11, 23, 8, 22, 10, 9, 3, 20, 0, 23, 2, 1, 0, 19, 22, 11, 23, 8, 10, 20, 0, 22, 9, 11, 8, 19, 10, 2, 12, 11, 1, 12, 9, 3, 4, 23, 8, 10, 8, 23, 18, 8]

def required : List (ℕ × ℕ) := [(50, 10), (51, 9), (52, 8), (53, 7), (53, 8), (54, 6), (55, 5), (56, 4), (56, 5), (57, 3), (57, 4), (57, 5), (58, 2), (58, 3), (58, 4), (58, 5), (59, 1), (59, 2), (59, 3), (60, 0), (60, 1), (60, 2), (60, 3), (60, 4), (61, 0), (61, 1), (61, 2), (62, 0), (62, 1), (63, 0), (63, 1), (64, 0), (65, 0), (66, 0)]

theorem schedule : checkSchedule 11 59 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow206065707177
