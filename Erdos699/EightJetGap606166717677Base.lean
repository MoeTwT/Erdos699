module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap606166717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 8), (1, 0, 4), (1, 1, 6), (2, 0, 2), (2, 1, 5), (2, 2, 3), (3, 0, 7), (3, 1, 9), (3, 2, 8), (3, 3, 8), (4, 0, 6), (4, 1, 8), (4, 2, 6), (4, 3, 7), (4, 4, 6), (5, 0, 0), (5, 1, 3), (5, 2, 1), (5, 3, 1), (5, 4, 1), (5, 5, 0), (6, 2, 8), (6, 3, 8), (6, 4, 7), (6, 5, 7), (7, 0, 5), (7, 2, 7), (7, 3, 8), (7, 4, 7), (7, 5, 6)]

def lines : List ℕ := [20, 19, 23, 22, 2, 1, 23, 8, 0, 3, 1, 9, 22, 20, 19, 23, 22, 19, 20, 22, 8, 0, 23, 1, 22, 19, 23, 20, 22, 23, 19, 1, 22, 9, 23, 8, 8, 8, 20, 8]

def required : List (ℕ × ℕ) := [(22, 13), (26, 9), (30, 5), (33, 2), (34, 1), (35, 0), (35, 1), (35, 2), (35, 3), (36, 0), (36, 1), (36, 2), (37, 0), (37, 1), (38, 0), (39, 0)]

theorem schedule : checkSchedule 11 34 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap606166717677
