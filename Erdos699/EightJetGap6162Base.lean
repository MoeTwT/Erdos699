module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap6162
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 5), (1, 0, 3), (1, 1, 4), (2, 0, 1), (2, 1, 2), (2, 2, 2), (3, 0, 4), (3, 1, 6), (3, 2, 6), (3, 3, 4), (4, 0, 4), (4, 1, 4), (4, 2, 5), (4, 3, 3), (4, 4, 3), (5, 0, 0), (5, 1, 2), (5, 2, 1), (5, 3, 0), (5, 4, 0), (5, 5, 0), (6, 0, 2), (6, 3, 6), (6, 4, 7), (6, 5, 4), (6, 6, 1), (7, 0, 0), (7, 1, 2), (7, 2, 5), (7, 3, 6), (7, 4, 5), (7, 5, 3), (7, 6, 0), (7, 7, 0)]

def lines : List ℕ := [23, 8, 22, 10, 9, 19, 23, 0, 3, 1, 20, 2, 22, 11, 10, 8, 23, 0, 1, 3, 19, 4, 10, 22, 2, 12, 19, 8]

def required : List (ℕ × ℕ) := [(20, 3), (21, 2), (21, 3), (22, 1), (22, 2), (23, 0), (23, 1), (23, 2), (24, 0), (24, 1), (24, 2), (25, 0), (25, 1), (26, 0), (27, 0)]

theorem schedule : checkSchedule 1009 22 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 1009 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap6162
