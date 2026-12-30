module

public import Erdos699.EightJetFill40KernelA
public import Erdos699.EightJetFill40KernelB
public import Erdos699.EightJetFill40Base
public import Erdos699.EightTopCheck
public import Erdos699.EightJetBatchP11
public import Erdos699.EightJetBatchKernel

/-! # Two degree-69 solutions with coprime leading forms -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Fill40
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 20000

local instance : Fact (Nat.Prime 11) := ⟨modulus⟩

private def A : List ℕ := [3, 3, 2, 4, 1, 4, 7, 2, 9, 0, 6, 9, 7, 3, 8, 1, 9, 1, 3, 2, 4, 0, 6, 2, 2, 0, 2, 9, 5, 9, 9, 2, 1, 2, 7, 4, 10, 3, 7, 5, 2, 2, 6, 5, 2, 6, 1, 10, 6, 6, 5, 0, 1, 6, 8, 1, 10, 2, 1, 10, 0, 5, 10, 5, 5, 2, 7, 6, 0]

private def B : List ℕ := [1, 8, 3, 0, 5, 3, 5, 6, 6, 6, 4, 6, 10, 2, 7, 4, 9, 9, 2, 9, 6, 8, 2, 9, 0, 10, 1, 6, 1, 7, 10, 8, 6, 0, 7, 3, 3, 7, 1, 7, 3, 8, 6, 8, 3, 0, 4, 9, 2, 8, 9, 1, 3, 8, 0, 8, 0, 7, 3, 1, 6, 5, 2, 5, 8, 9, 8, 10, 8]

theorem coprime : PrimePair (topRow 69 11 first) (topRow 69 11 second) := by
  apply checkPrime_sound (a:=A) (b:=B)
  decide +kernel

end Erdos699.JetCover.LineReduction.Fill40
