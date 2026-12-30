module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap60616571
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 8), (1, 0, 5), (1, 1, 5), (2, 0, 2), (2, 1, 5), (2, 2, 1), (3, 0, 7), (3, 1, 9), (3, 2, 8), (3, 3, 6), (4, 0, 7), (4, 1, 8), (4, 2, 6), (4, 3, 7), (4, 4, 5), (5, 0, 0), (5, 1, 4), (5, 2, 1), (5, 3, 1), (5, 4, 2), (5, 5, 0), (6, 2, 10), (6, 3, 9), (6, 4, 9), (6, 6, 4), (7, 0, 2), (7, 2, 6), (7, 3, 8), (7, 4, 7), (7, 5, 5), (7, 6, 4), (7, 7, 0)]

def lines : List ℕ := [22, 0, 1, 3, 23, 20, 19, 22, 20, 23, 22, 2, 1, 9, 0, 22, 1, 19, 23, 0, 2, 3, 10, 8, 22, 20, 19, 22, 0, 11, 1, 4, 12, 2, 3, 23, 8, 19, 8, 4, 8]

def required : List (ℕ × ℕ) := [(29, 6), (30, 5), (31, 4), (31, 5), (31, 6), (32, 3), (32, 4), (33, 2), (33, 3), (34, 1), (34, 2), (35, 0), (35, 1), (35, 2), (35, 3), (36, 0), (36, 1), (36, 2), (37, 0), (37, 1), (38, 0), (38, 1), (39, 0), (39, 1), (40, 0)]

theorem schedule : checkSchedule 11 34 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap60616571
