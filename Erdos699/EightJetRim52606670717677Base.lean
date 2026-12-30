module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim52606670717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 11), (1, 0, 7), (1, 1, 7), (2, 0, 4), (2, 1, 5), (2, 2, 5), (3, 0, 12), (3, 1, 11), (3, 2, 12), (3, 3, 12), (4, 0, 9), (4, 1, 9), (4, 2, 8), (4, 3, 9), (4, 4, 9), (5, 0, 3), (5, 1, 3), (5, 3, 2), (5, 4, 3), (5, 5, 3), (6, 1, 9), (6, 2, 9), (6, 3, 9), (6, 4, 8), (6, 5, 9), (7, 2, 11), (7, 3, 11), (7, 4, 11), (7, 5, 10)]

def lines : List ℕ := [19, 0, 22, 8, 23, 20, 1, 19, 22, 23, 0, 9, 19, 23, 8, 20, 22, 23, 19, 20, 23, 22, 8, 9, 23, 2, 19, 0, 1, 22, 23, 3, 10, 11, 2, 0, 20, 8, 22, 9, 11, 10, 1, 8, 23, 23, 9, 12, 19, 8, 8]

def required : List (ℕ × ℕ) := [(28, 20), (31, 17), (36, 12), (43, 5), (44, 4), (44, 5), (44, 6), (44, 7), (45, 3), (46, 2), (47, 1), (47, 2), (48, 0), (48, 1), (48, 2), (48, 3), (49, 0), (49, 1), (50, 0)]

theorem schedule : checkSchedule 11 47 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim52606670717677
