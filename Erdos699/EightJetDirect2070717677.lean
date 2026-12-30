module

public import Erdos699.EightJetDirect2070717677Part01
public import Erdos699.EightJetDirect2070717677Part02
public import Erdos699.EightJetDirect2070717677Part03
public import Erdos699.EightJetDirect2070717677Part04
public import Erdos699.EightJetDirect2070717677Part05
public import Erdos699.EightJetDirect2070717677Part06
public import Erdos699.EightJetDirect2070717677Part07
public import Erdos699.EightJetDirect2070717677Part08
public import Erdos699.EightJetDirect2070717677Part09
public import Erdos699.EightJetDirect2070717677Part10
public import Erdos699.EightJetDirect2070717677Part11
public import Erdos699.EightJetDirect2070717677Part12
public import Erdos699.EightJetDirect2070717677Part13
public import Erdos699.EightJetDirect2070717677Part14
public import Erdos699.EightJetDirect2070717677Part15
public import Erdos699.EightJetDirect2070717677Part16
public import Erdos699.EightJetDirect2070717677Part17
public import Erdos699.EightJetDirect2070717677Part18
public import Erdos699.EightJetDirect2070717677Part19
public import Erdos699.EightJetDirect2070717677Kernel
public import Erdos699.EightJetSiteScore

/-! # A degree-91 score inequality for 31 grid sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Direct2070717677
open Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000

local instance : Fact (Nat.Prime 11) := ⟨modulus⟩

open Peaks.Eight.Quint
set_option exponentiation.threshold 1100000000

theorem onto : Interpolates (fun i j => (coords sample i j : ZMod 11))
    (orders sample) (91+1) := by
  apply dense_interpolates 11 91 sample lines required schedule
  intro z hz
  change z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem bound {n j : ℕ} (hj : 8 ≤ j) (hjn : j ≤ n) (hn : 2^1100000000 ≤ n) :
    (sample.map (fun u => u.2.2 * TwentyThree.score n j (u.1,u.2.1))).sum ≤
      1000000*91 + 1827 :=
  siteScore 11 91 (by decide) (by decide) (by decide) hj hjn hn sample
    (by decide +kernel) onto
    (fits_sound first_degree) (Batch.fast_table (S:=sample) Batch.P11.valid first first_vanish)
    (fits_sound second_degree) (Batch.fast_table (S:=sample) Batch.P11.valid second second_vanish) coprime

end Erdos699.JetCover.LineReduction.Direct2070717677
