module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 30 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow206066707176
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 14), (1, 0, 11), (1, 1, 7), (2, 1, 9), (2, 2, 6), (3, 0, 16), (3, 1, 15), (3, 2, 14), (3, 3, 13), (4, 0, 13), (4, 1, 12), (4, 2, 12), (4, 3, 13), (4, 4, 9), (5, 0, 2), (5, 1, 2), (5, 2, 2), (5, 3, 4), (5, 4, 2), (5, 5, 0), (6, 1, 10), (6, 2, 11), (6, 3, 13), (6, 4, 12), (6, 5, 10), (7, 2, 11), (7, 3, 14), (7, 4, 13), (7, 5, 12), (7, 7, 6)]

def lines : List ℕ := [20, 19, 22, 20, 23, 19, 9, 22, 19, 23, 20, 0, 23, 22, 1, 0, 3, 2, 0, 23, 8, 22, 10, 1, 19, 0, 20, 9, 23, 22, 3, 0, 11, 10, 8, 19, 23, 2, 1, 0, 9, 3, 23, 22, 10, 11, 19, 2, 1, 3, 8, 23, 0, 4, 10, 12, 11, 9, 9, 12, 8, 10, 8, 11, 8, 8]

def required : List (ℕ × ℕ) := [(45, 15), (50, 10), (50, 11), (51, 9), (52, 8), (52, 9), (52, 10), (52, 11), (53, 7), (54, 6), (55, 5), (56, 4), (56, 5), (57, 3), (57, 4), (57, 5), (57, 6), (57, 7), (58, 2), (59, 1), (59, 2), (60, 0), (60, 1), (60, 2), (60, 3), (60, 4), (61, 0), (61, 1), (61, 2), (62, 0), (62, 1), (62, 2), (63, 0), (63, 1), (64, 0), (64, 1), (65, 0)]

theorem schedule : checkSchedule 11 59 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow206066707176
