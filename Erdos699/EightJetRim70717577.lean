module

public import Erdos699.EightJetRim70717577Part01
public import Erdos699.EightJetRim70717577Part02
public import Erdos699.EightJetRim70717577Part03
public import Erdos699.EightJetRim70717577Part04
public import Erdos699.EightJetRim70717577Part05
public import Erdos699.EightJetRim70717577Part06
public import Erdos699.EightJetRim70717577Part07
public import Erdos699.EightJetRim70717577Part08
public import Erdos699.EightJetRim70717577Part09
public import Erdos699.EightJetRim70717577Part10
public import Erdos699.EightJetRim70717577Part11
public import Erdos699.EightJetRim70717577Part12
public import Erdos699.EightJetRim70717577Part13
public import Erdos699.EightJetRim70717577Part14
public import Erdos699.EightJetRim70717577Part15
public import Erdos699.EightJetRim70717577Part16
public import Erdos699.EightJetRim70717577Part17
public import Erdos699.EightJetRim70717577Part18
public import Erdos699.EightJetRim70717577Part19
public import Erdos699.EightJetRim70717577Part20
public import Erdos699.EightJetRim70717577Kernel
public import Erdos699.EightJetSiteScore

/-! # A degree-66 score inequality for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Rim70717577
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 53000000
set_option maxRecDepth 20000

local instance : Fact (Nat.Prime 11) := ⟨modulus⟩

open Peaks.Eight.Quint
set_option exponentiation.threshold 1100000000

theorem onto : Interpolates (fun i j => (coords sample i j : ZMod 11))
    (orders sample) (66+1) := by
  apply scheduled 11 66 sample lines required schedule
  intro z hz
  simp only [required, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem bound {n j : ℕ} (hj : 8 ≤ j) (hjn : j ≤ n) (hn : 2^1100000000 ≤ n) :
    (sample.map (fun u => u.2.2 * TwentyThree.score n j (u.1,u.2.1))).sum ≤
      1000000*66 + 1827 :=
  siteScore 11 66 (by decide) (by decide) (by decide) hj hjn hn sample
    (by decide +kernel) onto
    (fits_sound first_degree) (table_sound first_vanish)
    (fits_sound second_degree) (table_sound second_vanish) coprime

end Erdos699.JetCover.LineReduction.Rim70717577
