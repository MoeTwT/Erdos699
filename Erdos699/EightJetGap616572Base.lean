module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap616572
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 9), (1, 0, 6), (1, 1, 6), (2, 0, 2), (2, 1, 4), (2, 2, 4), (3, 0, 8), (3, 1, 9), (3, 2, 11), (3, 3, 9), (4, 0, 7), (4, 1, 7), (4, 2, 8), (4, 3, 8), (4, 4, 7), (5, 0, 0), (5, 1, 2), (5, 2, 2), (5, 3, 1), (5, 4, 2), (5, 5, 0), (6, 0, 3), (6, 2, 11), (6, 3, 9), (6, 4, 9), (6, 6, 3), (7, 0, 0), (7, 1, 4), (7, 3, 10), (7, 4, 9), (7, 5, 6), (7, 6, 4), (7, 7, 0)]

def lines : List ℕ := [8, 19, 10, 9, 11, 8, 20, 22, 12, 9, 3, 10, 19, 23, 2, 20, 23, 22, 19, 22, 11, 0, 2, 8, 1, 23, 0, 12, 22, 9, 10, 12, 19, 4, 20, 23, 11, 0, 22, 8, 23, 19, 8, 12, 9, 8]

def required : List (ℕ × ℕ) := [(32, 7), (33, 6), (33, 7), (34, 5), (35, 4), (35, 5), (36, 3), (36, 4), (37, 2), (37, 3), (37, 4), (38, 1), (38, 2), (38, 3), (39, 0), (39, 1), (39, 2), (39, 3), (39, 4), (39, 5), (40, 0), (40, 1), (40, 2), (41, 0), (41, 1), (41, 2), (42, 0), (42, 1), (42, 2), (43, 0), (43, 1), (44, 0), (44, 1), (45, 0)]

theorem schedule : checkSchedule 11 38 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap616572
