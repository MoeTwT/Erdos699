module

public import Erdos699.EightJetRim6070717677Part01
public import Erdos699.EightJetRim6070717677Part02
public import Erdos699.EightJetRim6070717677Part03
public import Erdos699.EightJetRim6070717677Part04
public import Erdos699.EightJetRim6070717677Part05
public import Erdos699.EightJetRim6070717677Part06
public import Erdos699.EightJetRim6070717677Part07
public import Erdos699.EightJetRim6070717677Part08
public import Erdos699.EightJetRim6070717677Part09
public import Erdos699.EightJetRim6070717677Part10
public import Erdos699.EightJetRim6070717677Part11
public import Erdos699.EightJetRim6070717677Part12
public import Erdos699.EightJetRim6070717677Part13
public import Erdos699.EightJetRim6070717677Part14
public import Erdos699.EightJetRim6070717677Part15
public import Erdos699.EightJetRim6070717677Kernel
public import Erdos699.EightJetSiteScore

/-! # A degree-99 score inequality for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim6070717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000

local instance : Fact (Nat.Prime 11) := ⟨modulus⟩

open Peaks.Eight.Quint
set_option exponentiation.threshold 1100000000

theorem onto : Interpolates (fun i j => (coords sample i j : ZMod 11))
    (orders sample) (99+1) := by
  apply scheduled 11 99 sample lines required schedule
  intro z hz
  simp only [required, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact power50
  · exact power51
  · exact power52
  · exact power53
  · exact power54
  · exact power55
  · exact power56
  · exact power57
  · exact power58
  · exact power59

theorem bound {n j : ℕ} (hj : 8 ≤ j) (hjn : j ≤ n) (hn : 2^1100000000 ≤ n) :
    (sample.map (fun u => u.2.2 * TwentyThree.score n j (u.1,u.2.1))).sum ≤
      1000000*99 + 1827 :=
  siteScore 11 99 (by decide) (by decide) (by decide) hj hjn hn sample
    (by decide +kernel) onto
    (fits_sound first_degree) (Batch.columns_table (S:=sample) Batch.P11.valid first first_vanish)
    (fits_sound second_degree) (Batch.columns_table (S:=sample) Batch.P11.valid second second_vanish) coprime

end Erdos699.JetCover.LineReduction.Rim6070717677
