module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim50515455606670717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 7), (1, 0, 5), (1, 1, 5), (2, 0, 2), (2, 1, 4), (2, 2, 2), (3, 0, 8), (3, 1, 7), (3, 2, 7), (3, 3, 8), (4, 0, 7), (4, 1, 6), (4, 2, 3), (4, 3, 6), (4, 4, 7), (5, 2, 4), (5, 3, 4), (6, 1, 7), (6, 2, 5), (6, 3, 5), (6, 4, 5), (6, 5, 7), (7, 2, 7), (7, 3, 8), (7, 4, 8), (7, 5, 7)]

def lines : List ℕ := [23, 9, 0, 22, 1, 8, 23, 19, 20, 23, 11, 8, 22, 19, 23, 10, 3, 0, 9, 20, 22, 19, 23, 8, 2, 0, 22, 23, 1, 19, 21, 20, 12, 22, 21, 8, 23]

def required : List (ℕ × ℕ) := [(28, 5), (28, 6), (28, 7), (30, 3), (31, 2), (31, 3), (31, 4), (31, 5), (32, 1), (33, 0), (33, 1), (34, 0), (34, 1), (35, 0), (35, 1), (36, 0)]

theorem schedule : checkSchedule 11 32 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim50515455606670717677
