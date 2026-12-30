module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap21606166
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 11), (1, 0, 7), (1, 1, 9), (2, 0, 7), (2, 2, 7), (3, 0, 11), (3, 1, 14), (3, 2, 12), (3, 3, 11), (4, 0, 9), (4, 1, 12), (4, 2, 8), (4, 3, 10), (4, 4, 8), (5, 0, 0), (5, 1, 6), (5, 2, 2), (5, 3, 2), (5, 4, 3), (5, 5, 0), (6, 2, 13), (6, 3, 13), (6, 4, 12), (6, 5, 11), (7, 0, 2), (7, 1, 8), (7, 2, 7), (7, 3, 10), (7, 4, 9), (7, 5, 6), (7, 6, 5), (7, 7, 1)]

def lines : List ℕ := [22, 19, 23, 20, 19, 8, 22, 1, 22, 20, 23, 10, 0, 2, 9, 1, 22, 19, 22, 0, 8, 23, 3, 1, 2, 0, 1, 11, 3, 22, 20, 9, 8, 19, 22, 0, 10, 11, 12, 2, 1, 23, 4, 22, 9, 0, 1, 19, 23, 20, 0, 3, 8, 23, 22, 19, 8]

def required : List (ℕ × ℕ) := [(44, 7), (45, 6), (46, 5), (47, 4), (47, 5), (48, 3), (48, 4), (49, 2), (49, 3), (50, 1), (50, 2), (51, 0), (51, 1), (51, 2), (51, 3), (51, 4), (52, 0), (52, 1), (52, 2), (53, 0), (53, 1), (54, 0), (54, 1), (55, 0), (55, 1), (56, 0)]

theorem schedule : checkSchedule 11 50 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap21606166
