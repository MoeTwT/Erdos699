module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Gap606266
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 9), (1, 0, 4), (1, 1, 4), (2, 0, 3), (2, 1, 2), (2, 2, 5), (3, 0, 9), (3, 1, 8), (3, 2, 10), (3, 3, 9), (4, 0, 8), (4, 1, 6), (4, 2, 8), (4, 3, 6), (4, 4, 7), (5, 0, 0), (5, 1, 2), (5, 2, 3), (5, 3, 1), (5, 4, 1), (5, 5, 0), (6, 1, 8), (6, 3, 10), (6, 4, 10), (6, 5, 7), (7, 0, 1), (7, 1, 3), (7, 2, 8), (7, 3, 9), (7, 4, 8), (7, 5, 5), (7, 6, 2), (7, 7, 0)]

def lines : List ℕ := [19, 20, 23, 22, 19, 22, 20, 8, 23, 0, 22, 19, 2, 22, 8, 3, 23, 0, 2, 22, 1, 20, 19, 23, 0, 11, 10, 3, 4, 2, 1, 9, 23, 19, 8, 0, 22, 3, 10, 0, 23, 22, 19, 8]

def required : List (ℕ × ℕ) := [(34, 4), (35, 3), (35, 4), (36, 2), (36, 3), (36, 4), (36, 5), (36, 6), (37, 1), (37, 2), (38, 0), (38, 1), (38, 2), (39, 0), (39, 1), (39, 2), (40, 0), (40, 1), (41, 0), (42, 0), (43, 0)]

theorem schedule : checkSchedule 11 37 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Gap606266
