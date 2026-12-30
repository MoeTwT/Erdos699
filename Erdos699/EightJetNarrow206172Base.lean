module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 33 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow206172
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 12), (1, 0, 8), (1, 1, 8), (2, 1, 6), (2, 2, 7), (3, 0, 12), (3, 1, 13), (3, 2, 13), (3, 3, 12), (4, 0, 10), (4, 1, 9), (4, 2, 11), (4, 3, 9), (4, 4, 8), (5, 0, 0), (5, 1, 3), (5, 2, 3), (5, 3, 3), (5, 4, 1), (5, 5, 0), (6, 0, 4), (6, 2, 13), (6, 3, 11), (6, 4, 11), (6, 5, 6), (6, 6, 2), (7, 0, 2), (7, 1, 6), (7, 3, 14), (7, 4, 12), (7, 5, 9), (7, 6, 4), (7, 7, 0)]

def lines : List ℕ := [19, 8, 23, 9, 22, 19, 3, 20, 19, 11, 10, 8, 2, 0, 12, 23, 11, 22, 20, 8, 10, 1, 22, 19, 12, 9, 23, 8, 0, 23, 2, 10, 3, 0, 11, 10, 12, 9, 2, 23, 19, 20, 4, 11, 0, 12, 10, 9, 12, 22, 1, 8, 23, 8, 22, 23, 19, 8, 8]

def required : List (ℕ × ℕ) := [(37, 14), (41, 10), (43, 8), (44, 7), (45, 6), (45, 7), (46, 5), (46, 6), (47, 4), (47, 5), (48, 3), (48, 4), (48, 5), (49, 2), (49, 3), (49, 4), (49, 5), (50, 1), (50, 2), (50, 3), (50, 4), (50, 5), (50, 6), (51, 0), (51, 1), (51, 2), (51, 3), (51, 4), (51, 5), (51, 6), (52, 0), (52, 1), (52, 2), (52, 3), (53, 0), (53, 1), (53, 2), (53, 3), (54, 0), (54, 1), (54, 2), (55, 0), (55, 1), (56, 0), (56, 1), (57, 0), (57, 1), (58, 0)]

theorem schedule : checkSchedule 11 50 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow206172
