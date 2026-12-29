module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a 26-point interpolation system -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.ExampleC
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 11), (1, 0, 8), (1, 1, 9), (2, 0, 7), (2, 2, 6), (3, 0, 11), (3, 1, 13), (3, 2, 11), (3, 3, 13), (4, 0, 9), (4, 1, 10), (4, 2, 8), (4, 3, 11), (4, 4, 9), (5, 1, 8), (5, 2, 5), (6, 1, 10), (6, 2, 9), (6, 3, 11), (6, 4, 10), (6, 5, 9), (7, 2, 8), (7, 3, 12), (7, 4, 10), (7, 5, 9), (7, 6, 8)]

def lines : List ℕ := [19, 1, 23, 22, 8, 22, 0, 20, 23, 19, 20, 2, 3, 1, 0, 23, 22, 19, 1, 9, 8, 10, 3, 0, 11, 23, 22, 8, 9, 10, 3, 1, 2, 0, 23, 20, 22, 8, 11, 9, 12, 1, 23, 19, 3, 8, 4, 19, 9, 0, 1, 10, 12, 11, 22, 8]

def required : List (ℕ × ℕ) := [(32, 19), (40, 11), (43, 8), (43, 9), (43, 10), (46, 5), (47, 4), (48, 3), (49, 2), (49, 3), (50, 1), (50, 2), (51, 0), (51, 1), (51, 2), (51, 3), (52, 0), (52, 1), (52, 2), (53, 0), (53, 1), (54, 0), (55, 0)]

theorem schedule : checkSchedule 1009 50 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 1009 := by decide +kernel

end Erdos699.JetCover.LineReduction.ExampleC
