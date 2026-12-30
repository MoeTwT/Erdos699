module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Single50
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 6), (1, 0, 3), (1, 1, 4), (2, 0, 1), (2, 1, 3), (2, 2, 2), (3, 0, 4), (3, 1, 6), (3, 2, 6), (3, 3, 5), (4, 0, 2), (4, 1, 5), (4, 2, 5), (4, 3, 5), (4, 4, 4), (5, 0, 6), (6, 0, 0), (6, 1, 2), (6, 2, 4), (6, 3, 5), (6, 4, 5), (6, 5, 3), (6, 6, 0), (7, 0, 0), (7, 1, 1), (7, 2, 3), (7, 3, 5), (7, 4, 6), (7, 5, 4), (7, 6, 2), (7, 7, 0)]

def lines : List ℕ := [0, 3, 23, 2, 8, 9, 20, 22, 10, 11, 1, 19, 0, 8, 10, 23, 9, 11, 0, 3, 1, 10, 13, 0, 2, 4, 23, 2, 21]

def required : List (ℕ × ℕ) := [(21, 3), (22, 2), (23, 1), (23, 2), (24, 0), (24, 1), (24, 2), (24, 3), (25, 0), (25, 1), (25, 2), (25, 3), (26, 0), (26, 1), (27, 0), (27, 1), (28, 0)]

theorem schedule : checkSchedule 13 23 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 13 := by decide +kernel

end Erdos699.JetCover.LineReduction.Single50
