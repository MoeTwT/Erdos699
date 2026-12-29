module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for the triangular grid with (6,3) omitted -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.CenterSix
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 7), (1, 0, 5), (1, 1, 5), (2, 0, 2), (2, 1, 3), (2, 2, 3), (3, 0, 8), (3, 1, 6), (3, 2, 6), (3, 3, 8), (4, 0, 4), (4, 1, 8), (4, 2, 5), (4, 3, 7), (4, 4, 4), (5, 0, 0), (5, 1, 0), (5, 2, 3), (5, 3, 3), (5, 4, 0), (5, 5, 0), (6, 0, 2), (6, 1, 5), (6, 2, 8), (6, 4, 8), (6, 5, 5), (6, 6, 1), (7, 0, 0), (7, 1, 1), (7, 2, 4), (7, 3, 9), (7, 4, 10), (7, 5, 4), (7, 6, 1), (7, 7, 0)]

def lines : List ℕ := [11, 8, 9, 2, 23, 19, 22, 20, 11, 22, 23, 10, 3, 0, 1, 8, 3, 22, 23, 11, 19, 0, 22, 3, 4, 0, 11, 12, 10, 3, 8, 11, 9, 2, 1, 23, 22, 8]

def required : List (ℕ × ℕ) := [(27, 5), (28, 4), (28, 5), (29, 3), (29, 4), (30, 2), (30, 3), (31, 1), (31, 2), (31, 3), (32, 0), (32, 1), (32, 2), (32, 3), (32, 4), (33, 0), (33, 1), (33, 2), (33, 3), (34, 0), (34, 1), (34, 2), (35, 0), (35, 1), (36, 0), (36, 1), (37, 0)]

theorem schedule : checkSchedule 1009 31 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 1009 := by decide +kernel

end Erdos699.JetCover.LineReduction.CenterSix
