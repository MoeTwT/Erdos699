module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 32 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow61657071
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 13), (1, 0, 7), (1, 1, 9), (2, 0, 3), (2, 1, 8), (2, 2, 3), (3, 0, 11), (3, 1, 15), (3, 2, 13), (3, 3, 12), (4, 0, 9), (4, 1, 12), (4, 2, 9), (4, 3, 11), (4, 4, 8), (5, 0, 0), (5, 1, 6), (5, 2, 2), (5, 3, 3), (5, 4, 3), (5, 5, 0), (6, 0, 6), (6, 2, 13), (6, 3, 13), (6, 4, 12), (6, 6, 5), (7, 2, 9), (7, 3, 13), (7, 4, 11), (7, 5, 8), (7, 6, 6), (7, 7, 1)]

def lines : List ℕ := [19, 22, 20, 3, 19, 1, 23, 22, 2, 0, 23, 20, 1, 0, 19, 3, 22, 8, 2, 1, 23, 1, 9, 22, 10, 11, 8, 9, 3, 23, 10, 19, 12, 0, 20, 11, 8, 22, 23, 19, 2, 4, 22, 9, 11, 10, 1, 3, 12, 8, 0, 4, 19, 8, 23, 8, 22, 8, 20, 19, 12, 8, 8]

def required : List (ℕ × ℕ) := [(45, 8), (46, 7), (46, 8), (47, 6), (47, 7), (48, 5), (48, 6), (48, 7), (49, 4), (49, 5), (49, 6), (49, 7), (49, 8), (50, 3), (50, 4), (50, 5), (50, 6), (50, 7), (51, 2), (51, 3), (52, 1), (52, 2), (52, 3), (53, 0), (53, 1), (53, 2), (53, 3), (53, 4), (54, 0), (54, 1), (54, 2), (54, 3), (55, 0), (55, 1), (55, 2), (55, 3), (56, 0), (56, 1), (56, 2), (57, 0), (57, 1), (57, 2), (58, 0), (58, 1), (59, 0), (59, 1), (60, 0), (60, 1), (61, 0), (61, 1), (62, 0)]

theorem schedule : checkSchedule 13 52 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 13 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow61657071
