module

public import Erdos699.EightJetSchedule
public import Erdos699.EightJetWitness

/-! # A line schedule for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim216066707177
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000

def sample : Sites := [(0, 0, 21), (1, 0, 14), (1, 1, 15), (2, 0, 13), (2, 2, 12), (3, 0, 22), (3, 1, 23), (3, 2, 21), (3, 3, 21), (4, 0, 17), (4, 1, 21), (4, 2, 15), (4, 3, 19), (4, 4, 15), (5, 0, 2), (5, 1, 7), (5, 2, 4), (5, 3, 4), (5, 4, 4), (5, 5, 0), (6, 1, 19), (6, 2, 17), (6, 3, 20), (6, 4, 16), (6, 5, 16), (7, 2, 16), (7, 3, 20), (7, 4, 19), (7, 5, 15), (7, 6, 15)]

def lines : List ℕ := [0, 22, 23, 20, 19, 19, 9, 8, 22, 23, 1, 22, 20, 0, 23, 8, 19, 20, 22, 23, 11, 19, 10, 9, 1, 8, 22, 20, 0, 2, 23, 3, 0, 22, 1, 19, 23, 20, 19, 2, 3, 0, 1, 23, 22, 8, 9, 1, 11, 0, 10, 23, 8, 22, 19, 20, 23, 22, 19, 0, 3, 2, 1, 23, 0, 3, 8, 11, 2, 10, 9, 11, 1, 3, 0, 2, 22, 8, 10, 11, 1, 20, 9, 23, 19, 8, 0, 9, 4, 22, 23, 23, 19, 12, 8, 20, 8, 23, 19, 8]

def required : List (ℕ × ℕ) := [(70, 20), (70, 21), (72, 18), (76, 14), (77, 13), (81, 9), (82, 8), (82, 9), (82, 10), (83, 7), (83, 8), (83, 9), (83, 10), (84, 6), (85, 5), (86, 4), (87, 3), (87, 4), (88, 2), (88, 3), (88, 4), (89, 1), (89, 2), (89, 3), (90, 0), (90, 1), (90, 2), (90, 3), (90, 4), (90, 5), (91, 0), (91, 1), (91, 2), (91, 3), (92, 0), (92, 1), (92, 2), (93, 0), (93, 1), (93, 2), (94, 0), (94, 1), (94, 2), (95, 0), (95, 1), (96, 0), (96, 1), (97, 0), (98, 0), (99, 0)]

theorem schedule : checkSchedule 11 89 sample lines required = true := by
  decide +kernel

theorem modulus : Nat.Prime 11 := by decide +kernel

end Erdos699.JetCover.LineReduction.Rim216066707177
