module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 31 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Direct2170717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 13), (1, 0, 9), (1, 1, 9), (2, 0, 8), (2, 2, 8), (3, 0, 12), (3, 1, 15), (3, 2, 15), (3, 3, 12), (4, 0, 8), (4, 1, 14), (4, 2, 8), (4, 3, 14), (4, 4, 8), (5, 0, 0), (5, 1, 5), (5, 2, 2), (5, 3, 2), (5, 4, 5), (5, 5, 0), (6, 0, 4), (6, 1, 10), (6, 2, 7), (6, 3, 10), (6, 4, 7), (6, 5, 10), (6, 6, 4), (7, 2, 12), (7, 3, 15), (7, 4, 15), (7, 5, 12)]

def lines : List ℕ := [19, 20, 23, 9, 22, 19, 23, 0, 1, 8, 23, 9, 20, 23, 11, 19, 1, 3, 8, 22, 2, 0, 23, 10, 20, 1, 9, 23, 19, 23, 0, 22, 1, 8, 9, 23, 11, 3, 10, 8, 2, 9, 0, 23, 19, 20, 11, 22, 3, 1, 2, 8, 9, 11, 1, 8, 3, 10, 23, 0, 23, 19, 8, 8]

def required : List (ℕ × ℕ) := [(46, 11), (47, 10), (49, 8), (49, 9), (49, 10), (53, 4), (54, 3), (54, 4), (55, 2), (55, 3), (56, 1), (56, 2), (56, 3), (57, 0), (57, 1), (57, 2), (57, 3), (57, 4), (57, 5), (58, 0), (58, 1), (58, 2), (58, 3), (59, 0), (59, 1), (59, 2), (59, 3), (60, 0), (60, 1), (61, 0), (61, 1), (62, 0), (62, 1), (63, 0)]

theorem schedule : checkSchedule 11 56 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Direct2170717677
