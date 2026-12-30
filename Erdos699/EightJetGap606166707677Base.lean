module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap606166707677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 10), (1, 0, 8), (1, 1, 8), (2, 0, 5), (2, 1, 6), (2, 2, 5), (3, 0, 11), (3, 1, 11), (3, 2, 11), (3, 3, 11), (4, 0, 9), (4, 1, 10), (4, 2, 9), (4, 3, 10), (4, 4, 9), (5, 0, 1), (5, 1, 2), (5, 2, 2), (5, 3, 2), (5, 4, 2), (5, 5, 1), (6, 2, 11), (6, 3, 12), (6, 4, 11), (6, 5, 11), (7, 1, 9), (7, 2, 9), (7, 3, 10), (7, 4, 10), (7, 5, 9)]

def lines : List ℕ := [23, 20, 22, 1, 0, 19, 9, 23, 22, 20, 8, 22, 10, 11, 23, 9, 8, 19, 22, 2, 0, 3, 1, 23, 20, 19, 22, 23, 0, 8, 22, 19, 20, 23, 9, 22, 10, 11, 2, 1, 19, 20, 23, 3, 22, 8, 0, 9, 0, 23, 22, 8, 19]

def required : List (ℕ × ℕ) := [(32, 17), (43, 6), (44, 5), (45, 4), (45, 5), (45, 6), (45, 7), (46, 3), (46, 4), (46, 5), (46, 6), (48, 1), (49, 0), (49, 1), (50, 0), (50, 1), (51, 0), (51, 1), (52, 0)]

theorem schedule : checkSchedule 11 48 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap606166707677
