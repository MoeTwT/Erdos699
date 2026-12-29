module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for the triangular grid with (4,2) omitted -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.CenterFour
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 9), (1, 0, 6), (1, 1, 6), (2, 0, 5), (2, 1, 3), (2, 2, 5), (3, 0, 8), (3, 1, 11), (3, 2, 11), (3, 3, 8), (4, 0, 9), (4, 1, 11), (4, 3, 10), (4, 4, 8), (5, 0, 0), (5, 1, 1), (5, 2, 4), (5, 3, 5), (5, 4, 0), (5, 5, 0), (6, 0, 1), (6, 1, 4), (6, 2, 9), (6, 3, 8), (6, 4, 9), (6, 5, 4), (6, 6, 1), (7, 0, 0), (7, 1, 3), (7, 2, 8), (7, 3, 8), (7, 4, 8), (7, 5, 8), (7, 6, 3), (7, 7, 0)]

def lines : List ℕ := [3, 1, 0, 19, 2, 10, 20, 23, 20, 8, 22, 11, 23, 10, 2, 20, 0, 19, 9, 22, 20, 8, 3, 2, 1, 10, 23, 19, 0, 22, 11, 20, 23, 8, 10, 0, 19, 11, 12, 22, 19, 9, 23, 8, 22, 20, 19, 8]

def required : List (ℕ × ℕ) := [(32, 9), (36, 5), (37, 4), (38, 3), (38, 4), (39, 2), (39, 3), (40, 1), (40, 2), (40, 3), (41, 0), (41, 1), (41, 2), (41, 3), (41, 4), (42, 0), (42, 1), (42, 2), (43, 0), (43, 1), (43, 2), (44, 0), (44, 1), (45, 0), (45, 1), (46, 0), (47, 0)]

theorem schedule : checkSchedule 1009 40 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 1009 := by decide +kernel

end Erdos699.JetCover.LineReduction.CenterFour
