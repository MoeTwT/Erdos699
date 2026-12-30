module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap6264
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 5), (1, 0, 4), (1, 1, 3), (2, 0, 2), (2, 1, 1), (2, 2, 2), (3, 0, 4), (3, 1, 5), (3, 2, 6), (3, 3, 3), (4, 0, 4), (4, 1, 2), (4, 2, 5), (4, 3, 2), (4, 4, 4), (5, 0, 0), (5, 1, 1), (5, 2, 1), (5, 3, 0), (5, 4, 2), (5, 5, 0), (6, 0, 1), (6, 1, 5), (6, 3, 7), (6, 5, 6), (6, 6, 1), (7, 0, 0), (7, 1, 0), (7, 2, 3), (7, 3, 5), (7, 4, 6), (7, 5, 3), (7, 6, 0), (7, 7, 0)]

def lines : List ℕ := [9, 11, 8, 9, 23, 11, 22, 19, 0, 22, 23, 20, 1, 2, 10, 22, 8, 12, 9, 3, 0, 19, 23, 20, 22, 10, 23, 8]

def required : List (ℕ × ℕ) := [(16, 6), (19, 3), (20, 2), (21, 1), (21, 2), (22, 0), (22, 1), (22, 2), (23, 0), (23, 1), (23, 2), (24, 0), (24, 1), (25, 0), (25, 1), (26, 0), (27, 0)]

theorem schedule : checkSchedule 1009 21 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 1009 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap6264
