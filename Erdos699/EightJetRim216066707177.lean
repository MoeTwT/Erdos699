module

public import Erdos699.EightJetRim216066707177Part01
public import Erdos699.EightJetRim216066707177Part02
public import Erdos699.EightJetRim216066707177Part03
public import Erdos699.EightJetRim216066707177Part04
public import Erdos699.EightJetRim216066707177Part05
public import Erdos699.EightJetRim216066707177Part06
public import Erdos699.EightJetRim216066707177Part07
public import Erdos699.EightJetRim216066707177Part08
public import Erdos699.EightJetRim216066707177Part09
public import Erdos699.EightJetRim216066707177Part10
public import Erdos699.EightJetRim216066707177Kernel
public import Erdos699.EightJetSiteScore

/-! # A degree-89 score inequality for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim216066707177
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000

local instance : Fact (Nat.Prime 11) := ⟨modulus⟩

open Peaks.Eight.Quint
set_option exponentiation.threshold 1100000000

theorem onto : Interpolates (fun i j => (coords sample i j : ZMod 11))
    (orders sample) (89+1) := by
  apply scheduled 11 89 sample lines required schedule
  intro z hz
  simp only [required, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact power0
  · exact power1
  · exact power2
  · exact power3
  · exact power4
  · exact power5
  · exact power6
  · exact power7
  · exact power8
  · exact power9
  · exact power10
  · exact power11
  · exact power12
  · exact power13
  · exact power14
  · exact power15
  · exact power16
  · exact power17
  · exact power18
  · exact power19
  · exact power20
  · exact power21
  · exact power22
  · exact power23
  · exact power24
  · exact power25
  · exact power26
  · exact power27
  · exact power28
  · exact power29
  · exact power30
  · exact power31
  · exact power32
  · exact power33
  · exact power34
  · exact power35
  · exact power36
  · exact power37
  · exact power38
  · exact power39
  · exact power40
  · exact power41
  · exact power42
  · exact power43
  · exact power44
  · exact power45
  · exact power46
  · exact power47
  · exact power48
  · exact power49

theorem bound {n j : ℕ} (hj : 8 ≤ j) (hjn : j ≤ n) (hn : 2^1100000000 ≤ n) :
    (sample.map (fun u => u.2.2 * TwentyThree.score n j (u.1,u.2.1))).sum ≤
      1000000*89 + 1827 :=
  siteScore 11 89 (by decide) (by decide) (by decide) hj hjn hn sample
    (by decide +kernel) onto
    (fits_sound first_degree) (Batch.columns_table (S:=sample) Batch.P11.valid first first_vanish)
    (fits_sound second_degree) (Batch.columns_table (S:=sample) Batch.P11.valid second second_vanish) coprime

end Erdos699.JetCover.LineReduction.Rim216066707177
