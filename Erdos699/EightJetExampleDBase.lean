module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a 26-point interpolation system -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.ExampleD
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

def sample : Sites := [(0, 0, 8), (1, 0, 4), (1, 1, 5), (2, 1, 8), (3, 0, 7), (3, 1, 7), (3, 2, 7), (3, 3, 8), (4, 0, 6), (4, 1, 6), (4, 2, 6), (4, 3, 6), (4, 4, 7), (5, 2, 4), (5, 3, 4), (6, 0, 3), (6, 1, 4), (6, 2, 5), (6, 3, 5), (6, 4, 5), (6, 5, 4), (6, 6, 4), (7, 2, 7), (7, 3, 8), (7, 4, 8), (7, 5, 7)]

def lines : List ℕ := [8, 23, 3, 9, 1, 2, 8, 20, 11, 10, 0, 23, 22, 19, 23, 0, 9, 8, 1, 23, 10, 2, 3, 11, 20, 19, 9, 4, 23, 12, 22, 18, 19, 8, 0, 18, 18, 8]

def required : List (ℕ × ℕ) := [(29, 4), (31, 2), (32, 1), (32, 2), (33, 0), (33, 1), (33, 2), (33, 3), (34, 0), (34, 1), (34, 2), (35, 0), (35, 1), (36, 0), (37, 0)]

theorem schedule : checkSchedule 1009 32 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 1009 := by decide +kernel

end Erdos699.JetCover.LineReduction.ExampleD
