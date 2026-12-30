module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 30 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow216066707176
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 10), (1, 0, 7), (1, 1, 6), (2, 0, 7), (2, 2, 6), (3, 0, 10), (3, 1, 12), (3, 2, 12), (3, 3, 10), (4, 0, 7), (4, 1, 10), (4, 2, 6), (4, 3, 11), (4, 4, 6), (5, 0, 0), (5, 1, 4), (5, 2, 1), (5, 3, 2), (5, 4, 4), (5, 5, 0), (6, 1, 9), (6, 2, 7), (6, 3, 9), (6, 4, 7), (6, 5, 9), (7, 2, 8), (7, 3, 11), (7, 4, 10), (7, 5, 8), (7, 7, 5)]

def lines : List ℕ := [19, 23, 0, 1, 22, 9, 23, 8, 9, 20, 19, 22, 10, 8, 3, 0, 23, 19, 22, 1, 2, 0, 20, 23, 19, 11, 9, 1, 23, 22, 20, 23, 8, 9, 10, 19, 22, 23, 8, 20, 19, 12, 20, 23, 22, 0, 11, 8, 19, 0, 3]

def required : List (ℕ × ℕ) := [(39, 6), (41, 4), (42, 3), (43, 2), (43, 3), (44, 1), (44, 2), (45, 0), (45, 1), (45, 2), (45, 3), (45, 4), (46, 0), (46, 1), (46, 2), (47, 0), (47, 1), (47, 2), (48, 0), (48, 1), (49, 0), (49, 1), (50, 0), (50, 1)]

theorem schedule : checkSchedule 11 44 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow216066707176
