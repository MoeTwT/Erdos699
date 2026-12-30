module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap606166707176
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 7), (1, 0, 4), (1, 1, 5), (2, 0, 2), (2, 1, 4), (2, 2, 2), (3, 0, 7), (3, 1, 8), (3, 2, 7), (3, 3, 7), (4, 0, 7), (4, 1, 7), (4, 2, 5), (4, 3, 6), (4, 4, 5), (5, 0, 2), (5, 1, 4), (5, 2, 1), (5, 3, 1), (5, 4, 1), (5, 5, 0), (6, 2, 9), (6, 3, 8), (6, 4, 7), (6, 5, 7), (7, 2, 7), (7, 3, 8), (7, 4, 6), (7, 5, 5), (7, 7, 4)]

def lines : List ℕ := [22, 23, 0, 1, 22, 20, 2, 19, 3, 1, 23, 22, 19, 8, 20, 0, 22, 23, 19, 22, 9, 12, 23, 8, 1, 0, 11, 23, 22, 10, 9, 0, 8, 2, 20, 23, 19]

def required : List (ℕ × ℕ) := [(17, 16), (28, 5), (29, 4), (30, 3), (31, 2), (32, 1), (32, 2), (33, 0), (33, 1), (33, 2), (33, 3), (34, 0), (34, 1), (35, 0), (36, 0)]

theorem schedule : checkSchedule 13 32 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 13 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap606166707176
