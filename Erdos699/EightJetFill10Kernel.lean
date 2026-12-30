module

public import Erdos699.EightJetFill10KernelA
public import Erdos699.EightJetFill10KernelB
public import Erdos699.EightJetFill10Base
public import Erdos699.EightTopCheck
public import Erdos699.EightJetBatchP11
public import Erdos699.EightJetBatchKernel

/-! # Two degree-64 solutions with coprime leading forms -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Fill10
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 20000

local instance : Fact (Nat.Prime 11) := ⟨modulus⟩

private def A : List ℕ := [1, 4, 0, 1, 5, 10, 4, 4, 5, 7, 10, 9, 10, 4, 4, 0, 9, 7, 6, 8, 0, 5, 2, 4, 4, 8, 7, 3, 9, 7, 3, 10, 3, 7, 2, 2, 4, 3, 10, 9, 4, 4, 6, 7, 0, 0, 10, 9, 2, 4, 10, 5, 2, 5, 7, 10, 2, 7, 0, 10, 6, 3, 9, 0]

private def B : List ℕ := [7, 4, 2, 1, 7, 7, 3, 9, 5, 10, 5, 10, 7, 7, 9, 5, 0, 7, 1, 10, 10, 4, 2, 6, 5, 6, 6, 8, 0, 3, 7, 10, 7, 6, 7, 9, 5, 8, 10, 4, 5, 8, 9, 5, 3, 2, 0, 10, 7, 7, 9, 1, 1, 6, 5, 2, 5, 5, 3, 0, 3, 7, 3, 9]

theorem coprime : PrimePair (topRow 64 11 first) (topRow 64 11 second) := by
  apply checkPrime_sound (a:=A) (b:=B)
  decide +kernel

end Erdos699.JetCover.LineReduction.Fill10
