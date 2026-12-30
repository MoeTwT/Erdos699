module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap606165707677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 7), (1, 0, 6), (1, 1, 4), (2, 0, 3), (2, 1, 5), (2, 2, 2), (3, 0, 7), (3, 1, 7), (3, 2, 8), (3, 3, 6), (4, 0, 6), (4, 1, 6), (4, 2, 5), (4, 3, 7), (4, 4, 5), (5, 0, 1), (5, 1, 2), (5, 2, 1), (5, 3, 1), (5, 4, 3), (5, 5, 0), (6, 2, 8), (6, 3, 8), (6, 4, 8), (6, 6, 6), (7, 1, 5), (7, 2, 5), (7, 3, 6), (7, 4, 6), (7, 5, 5)]

def lines : List ℕ := [22, 9, 0, 23, 20, 22, 1, 8, 19, 22, 20, 2, 23, 0, 9, 19, 22, 3, 1, 23, 0, 22, 19, 4, 10, 3, 20, 23, 9, 0, 1, 0, 22, 2, 23, 8]

def required : List (ℕ × ℕ) := [(29, 3), (30, 2), (31, 1), (32, 0), (32, 1), (32, 2), (32, 3), (33, 0), (33, 1), (34, 0), (35, 0)]

theorem schedule : checkSchedule 11 31 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap606165707677
