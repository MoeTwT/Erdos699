module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap6164
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 0, 3), (2, 1, 3), (2, 2, 1), (3, 0, 6), (3, 1, 9), (3, 2, 6), (3, 3, 6), (4, 0, 6), (4, 1, 6), (4, 2, 6), (4, 3, 5), (4, 4, 6), (5, 0, 0), (5, 1, 3), (5, 2, 0), (5, 3, 2), (5, 4, 2), (5, 5, 0), (6, 0, 2), (6, 2, 9), (6, 3, 8), (6, 5, 6), (6, 6, 2), (7, 0, 0), (7, 1, 2), (7, 2, 4), (7, 3, 8), (7, 4, 8), (7, 5, 6), (7, 6, 1), (7, 7, 0)]

def lines : List ℕ := [23, 11, 20, 19, 8, 12, 10, 9, 11, 12, 22, 10, 9, 8, 23, 11, 19, 22, 12, 8, 2, 10, 20, 3, 0, 11, 12, 22, 23, 19, 8, 1, 22, 19, 0, 23, 19]

def required : List (ℕ × ℕ) := [(27, 4), (28, 3), (28, 4), (29, 2), (29, 3), (29, 4), (30, 1), (30, 2), (30, 3), (30, 4), (31, 0), (31, 1), (31, 2), (31, 3), (31, 4), (32, 0), (32, 1), (33, 0), (33, 1), (34, 0), (34, 1), (35, 0), (36, 0)]

theorem schedule : checkSchedule 1009 30 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 1009 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap6164
