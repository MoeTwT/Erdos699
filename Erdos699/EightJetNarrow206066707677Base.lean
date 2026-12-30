module

public import Erdos699.EightJetDenseStep

/-! # A line schedule for 30 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Narrow206066707677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 17), (1, 0, 14), (1, 1, 8), (2, 1, 10), (2, 2, 11), (3, 0, 21), (3, 1, 17), (3, 2, 17), (3, 3, 18), (4, 0, 16), (4, 1, 12), (4, 2, 15), (4, 3, 15), (4, 4, 13), (5, 0, 4), (5, 1, 0), (5, 2, 3), (5, 3, 6), (5, 4, 3), (5, 5, 1), (6, 1, 11), (6, 2, 14), (6, 3, 17), (6, 4, 17), (6, 5, 14), (7, 1, 10), (7, 2, 13), (7, 3, 16), (7, 4, 16), (7, 5, 16)]

def lines : List ℕ := [0, 19, 22, 23, 22, 20, 23, 2, 0, 19, 20, 19, 9, 23, 22, 3, 8, 10, 22, 19, 0, 23, 20, 9, 22, 8, 23, 0, 19, 20, 10, 11, 8, 22, 2, 1, 23, 3, 0, 9, 10, 23, 8, 19, 22, 20, 11, 9, 0, 23, 8, 22, 10, 0, 11, 2, 3, 10, 8, 0, 11, 10, 23, 19, 9, 9, 11, 23, 20, 19, 12, 22, 1, 8, 22, 23, 18, 0, 10, 23, 18, 8]

def required : List (ℕ × ℕ) := [(52, 23), (62, 13), (63, 12), (63, 13), (64, 11), (64, 12), (64, 13), (64, 14), (68, 7), (69, 6), (70, 5), (70, 6), (70, 7), (71, 4), (71, 5), (71, 6), (71, 7), (72, 3), (72, 4), (72, 5), (72, 6), (73, 2), (73, 3), (73, 4), (73, 5), (73, 6), (74, 1), (74, 2), (75, 0), (75, 1), (75, 2), (76, 0), (76, 1), (76, 2), (77, 0), (77, 1), (77, 2), (78, 0), (78, 1), (79, 0), (80, 0), (81, 0)]

theorem schedule : checkSchedule 11 74 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Narrow206066707677
