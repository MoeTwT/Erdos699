module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap606166707177
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 6), (1, 0, 4), (1, 1, 6), (2, 0, 2), (2, 1, 3), (2, 2, 2), (3, 0, 8), (3, 1, 9), (3, 2, 7), (3, 3, 8), (4, 0, 7), (4, 1, 8), (4, 2, 6), (4, 3, 6), (4, 4, 6), (5, 0, 1), (5, 1, 3), (5, 2, 1), (5, 3, 1), (5, 4, 0), (5, 5, 0), (6, 2, 9), (6, 3, 9), (6, 4, 8), (6, 5, 7), (7, 2, 7), (7, 3, 8), (7, 4, 7), (7, 5, 6), (7, 6, 5)]

def lines : List ℕ := [22, 20, 23, 19, 19, 23, 22, 20, 22, 0, 1, 23, 2, 3, 22, 19, 1, 8, 20, 23, 0, 22, 1, 19, 23, 22, 0, 20, 19, 8, 10, 23, 9, 12, 8, 22, 11]

def required : List (ℕ × ℕ) := [(21, 14), (25, 10), (27, 8), (31, 4), (32, 3), (33, 2), (34, 1), (35, 0), (35, 1), (35, 2), (35, 3), (36, 0), (36, 1), (36, 2)]

theorem schedule : checkSchedule 11 34 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap606166707177
