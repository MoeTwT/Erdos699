module

public import Erdos699.EightJetLater5272Part01
public import Erdos699.EightJetLater5272Part02
public import Erdos699.EightJetLater5272Part03
public import Erdos699.EightJetLater5272Part04
public import Erdos699.EightJetLater5272Part05
public import Erdos699.EightJetLater5272Part06
public import Erdos699.EightJetLater5272Part07
public import Erdos699.EightJetLater5272Part08
public import Erdos699.EightJetLater5272Part09
public import Erdos699.EightJetLater5272Part10
public import Erdos699.EightJetLater5272Part11
public import Erdos699.EightJetLater5272Part12
public import Erdos699.EightJetLater5272Part13
public import Erdos699.EightJetLater5272Part14
public import Erdos699.EightJetLater5272Part15
public import Erdos699.EightJetLater5272Part16
public import Erdos699.EightJetLater5272Part17
public import Erdos699.EightJetLater5272Part18
public import Erdos699.EightJetLater5272Part19
public import Erdos699.EightJetLater5272Part20
public import Erdos699.EightJetLater5272Part21
public import Erdos699.EightJetLater5272Part22
public import Erdos699.EightJetLater5272Part23
public import Erdos699.EightJetLater5272Part24
public import Erdos699.EightJetLater5272Part25
public import Erdos699.EightJetLater5272Part26
public import Erdos699.EightJetLater5272Part27
public import Erdos699.EightJetLater5272Part28
public import Erdos699.EightJetLater5272Part29
public import Erdos699.EightJetLater5272Part30
public import Erdos699.EightJetLater5272Part31
public import Erdos699.EightJetLater5272Kernel
public import Erdos699.EightJetSiteScore

/-! # A degree-83 score inequality for a punctured triangular grid -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Later5272
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000

local instance : Fact (Nat.Prime 11) := ⟨modulus⟩

open Peaks.Eight.Quint
set_option exponentiation.threshold 1100000000

theorem onto : Interpolates (fun i j => (coords sample i j : ZMod 11))
    (orders sample) (83+1) := by
  apply scheduled 11 83 sample lines required schedule
  intro z hz
  simp only [required, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact power60
  · exact power61
  · exact power62
  · exact power63
  · exact power64
  · exact power65
  · exact power66
  · exact power67
  · exact power68
  · exact power69
  · exact power70
  · exact power71
  · exact power72
  · exact power73
  · exact power74
  · exact power75
  · exact power76
  · exact power77
  · exact power78
  · exact power79
  · exact power80
  · exact power81
  · exact power82
  · exact power83
  · exact power84
  · exact power85
  · exact power86
  · exact power87
  · exact power88
  · exact power89
  · exact power90
  · exact power91
  · exact power92
  · exact power93
  · exact power94
  · exact power95
  · exact power96
  · exact power97
  · exact power98
  · exact power99
  · exact power100
  · exact power101
  · exact power102
  · exact power103
  · exact power104
  · exact power105
  · exact power106
  · exact power107
  · exact power108
  · exact power109
  · exact power110
  · exact power111
  · exact power112
  · exact power113
  · exact power114
  · exact power115
  · exact power116
  · exact power117
  · exact power118
  · exact power119
  · exact power120
  · exact power121

theorem bound {n j : ℕ} (hj : 8 ≤ j) (hjn : j ≤ n) (hn : 2^1100000000 ≤ n) :
    (sample.map (fun u => u.2.2 * TwentyThree.score n j (u.1,u.2.1))).sum ≤
      1000000*83 + 1827 :=
  siteScore 11 83 (by decide) (by decide) (by decide) hj hjn hn sample
    (by decide +kernel) onto
    (fits_sound first_degree) (Batch.columns_table (S:=sample) Batch.P11.valid first first_vanish)
    (fits_sound second_degree) (Batch.columns_table (S:=sample) Batch.P11.valid second second_vanish) coprime

end Erdos699.JetCover.LineReduction.Later5272
