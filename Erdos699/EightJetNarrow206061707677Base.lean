module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 30 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow206061707677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 13), (1, 0, 10), (1, 1, 7), (2, 1, 9), (2, 2, 7), (3, 0, 16), (3, 1, 15), (3, 2, 13), (3, 3, 13), (4, 0, 12), (4, 1, 11), (4, 2, 11), (4, 3, 11), (4, 4, 8), (5, 0, 2), (5, 1, 2), (5, 2, 2), (5, 3, 4), (5, 4, 1), (5, 5, 0), (6, 2, 12), (6, 3, 14), (6, 4, 13), (6, 5, 10), (6, 6, 7), (7, 1, 9), (7, 2, 10), (7, 3, 13), (7, 4, 12), (7, 5, 11)]

def lines : List ℕ := [19, 22, 19, 23, 0, 22, 1, 20, 23, 3, 2, 10, 19, 0, 8, 9, 11, 10, 23, 22, 20, 19, 23, 22, 20, 0, 19, 1, 8, 9, 23, 22, 0, 3, 23, 2, 0, 11, 10, 8, 22, 1, 0, 2, 20, 19, 23, 11, 3, 22, 9, 12, 9, 4, 19, 23, 22, 10, 8, 0, 1, 8, 23, 18, 8]

def required : List (ℕ × ℕ) := [(48, 10), (48, 11), (49, 9), (49, 10), (50, 8), (50, 9), (50, 10), (53, 5), (54, 4), (55, 3), (56, 2), (56, 3), (57, 1), (57, 2), (57, 3), (58, 0), (58, 1), (58, 2), (58, 3), (58, 4), (58, 5), (59, 0), (59, 1), (59, 2), (59, 3), (60, 0), (60, 1), (60, 2), (60, 3), (61, 0), (61, 1), (62, 0), (63, 0), (64, 0)]

theorem schedule : checkSchedule 11 57 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow206061707677
