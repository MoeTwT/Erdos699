module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for the triangular grid with (7,3) omitted -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.CenterSeven
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 8), (1, 0, 3), (1, 1, 4), (2, 0, 2), (2, 1, 2), (2, 2, 2), (3, 0, 5), (3, 1, 6), (3, 2, 5), (3, 3, 9), (4, 0, 6), (4, 1, 4), (4, 2, 4), (4, 3, 7), (4, 4, 5), (5, 0, 0), (5, 1, 3), (5, 2, 0), (5, 3, 4), (5, 4, 1), (5, 5, 0), (6, 0, 0), (6, 1, 4), (6, 2, 7), (6, 3, 8), (6, 4, 6), (6, 5, 2), (6, 6, 0), (7, 0, 0), (7, 1, 4), (7, 2, 7), (7, 4, 9), (7, 5, 6), (7, 6, 2), (7, 7, 0)]

def lines : List ℕ := [3, 23, 8, 22, 0, 23, 3, 20, 19, 22, 8, 23, 19, 20, 22, 23, 1, 0, 2, 3, 4, 10, 0, 23, 12, 8, 9, 19, 23, 3, 22, 11, 12, 8, 23, 19, 8]

def required : List (ℕ × ℕ) := [(25, 5), (26, 4), (27, 3), (28, 2), (28, 3), (29, 1), (29, 2), (30, 0), (30, 1), (30, 2), (30, 3), (31, 0), (31, 1), (31, 2), (32, 0), (32, 1), (33, 0), (33, 1), (34, 0), (35, 0), (36, 0)]

theorem schedule : checkSchedule 1009 29 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 1009 := by decide +kernel

end Erdos699.JetCover.LineReduction.CenterSeven
