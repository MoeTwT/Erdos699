module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim62707176
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 9), (1, 0, 6), (1, 1, 6), (2, 0, 3), (2, 1, 4), (2, 2, 4), (3, 0, 9), (3, 1, 10), (3, 2, 11), (3, 3, 8), (4, 0, 8), (4, 1, 8), (4, 2, 9), (4, 3, 7), (4, 4, 6), (5, 0, 0), (5, 1, 3), (5, 2, 3), (5, 3, 1), (5, 4, 1), (5, 5, 0), (6, 0, 4), (6, 1, 8), (6, 3, 9), (6, 4, 9), (6, 5, 6), (6, 6, 2), (7, 2, 10), (7, 3, 11), (7, 4, 10), (7, 5, 7), (7, 7, 0)]

def lines : List ℕ := [0, 23, 22, 19, 1, 20, 23, 11, 19, 23, 22, 10, 20, 9, 8, 23, 19, 20, 2, 22, 0, 1, 3, 2, 23, 0, 22, 19, 23, 1, 3, 0, 8, 23, 9, 4, 22, 20, 8, 23, 2, 10, 19, 22, 8, 23, 19, 8]

def required : List (ℕ × ℕ) := [(32, 9), (35, 6), (36, 5), (37, 4), (38, 3), (39, 2), (39, 3), (40, 1), (40, 2), (40, 3), (40, 4), (41, 0), (41, 1), (41, 2), (41, 3), (41, 4), (42, 0), (42, 1), (42, 2), (43, 0), (43, 1), (44, 0), (44, 1), (45, 0), (46, 0), (47, 0)]

theorem schedule : checkSchedule 11 40 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim62707176
