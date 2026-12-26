module

public import Erdos699.EightAPOdd

/-!
# Joint bounds from the middle seed 49
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP
open Slots Nine
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 150000
set_option maxRecDepth 12000

def row49_0 : CostRow :=
  ⟨7,5,2,36,44,66,647851,654902,423076,
   91343852333181432387730302044767688728495783936,
   356664627712626932158446030053881426367542016815648996835019783006037462366382091,
   641025,480,1715316⟩

theorem row49_0_valid : row49_0.valid := by decide +kernel

theorem row49_0_ready : row49_0.ready :=
  ready49 (A:=23) (D:=1) (m:=8) (k:=14) row49_0_valid (by decide +kernel)

theorem row49_0_bound {n s7 s5 s2 : ℕ} (hn : 2^100000000 ≤ n)
    (h7 : s7 < 8) (h5 : s5 < 8) (h2 : s2 < 8)
    (d7 : top n 8 7 ∣ n-s7) (d5 : top n 8 5 ∣ n-s5) (d2 : top n 8 2 ∣ n-s2)
    (hap : s5+s2 = 2*s7) (hne : s5 ≠ s2) :
    let L := low 8 1000000 n
    min (L 7) 647851 + min (L 5) 654902 + min (L 2) 423076 < 1715316 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s7) (j:=s5) (l:=s2) row49_0_valid row49_0_ready hn h7 h5 h2 d7 d5 d2 hap hne
    simp only [CostRow.value,row49_0] at ht
    exact ht

def row49_1 : CostRow :=
  ⟨7,5,2,180,218,327,637230,638310,412358,
   52093862756873861516248842115009826540193424393093032503095764154406540920450250558761189069309017896429139926511197190983506262922807539690338719158834609735118418589953238737992799108686047068195039188561614077981958969042784853837217792,
   7873668627358392636884589959606554754732158693317045635522932711041296923259592593414345051541959952562801700435959504999774124355211335456420021110934453503792508827565349230270110373643272034747625840718227624954326513860715898590147106074365901904862350106108948552146841677550133413552517532152664180690474274453796083935886025709933512192007992014162360706877505699743193989561327022817558789573934,
   126103,10931,1687772⟩

theorem row49_1_valid : row49_1.valid := by decide +kernel

theorem row49_1_ready : row49_1.ready :=
  ready49 (A:=115) (D:=6) (m:=39) (k:=70) row49_1_valid (by decide +kernel)

theorem row49_1_bound {n s7 s5 s2 : ℕ} (hn : 2^100000000 ≤ n)
    (h7 : s7 < 8) (h5 : s5 < 8) (h2 : s2 < 8)
    (d7 : top n 8 7 ∣ n-s7) (d5 : top n 8 5 ∣ n-s5) (d2 : top n 8 2 ∣ n-s2)
    (hap : s5+s2 = 2*s7) (hne : s5 ≠ s2) :
    let L := low 8 1000000 n
    min (L 7) 637230 + min (L 5) 638310 + min (L 2) 412358 < 1687772 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s7) (j:=s5) (l:=s2) row49_1_valid row49_1_ready hn h7 h5 h2 d7 d5 d2 hap hne
    simp only [CostRow.value,row49_1] at ht
    exact ht

def row49_2 : CostRow :=
  ⟨7,5,2,68,80,120,684229,665785,430107,
   971334446112864535459730953411759453321203419526069760625906204869452142602604249088,
   798014776357632100555205073827190590452734977772323263789957273317136896142586589737155891289720625061669110652337440779033572816032859765536259298,
   358422,1474,1749102⟩

theorem row49_2_valid : row49_2.valid := by decide +kernel

theorem row49_2_ready : row49_2.ready :=
  ready49 (A:=42) (D:=2) (m:=15) (k:=25) row49_2_valid (by decide +kernel)

theorem row49_2_bound {n s7 s5 s2 : ℕ} (hn : 2^100000000 ≤ n)
    (h7 : s7 < 8) (h5 : s5 < 8) (h2 : s2 < 8)
    (d7 : top n 8 7 ∣ n-s7) (d5 : top n 8 5 ∣ n-s5) (d2 : top n 8 2 ∣ n-s2)
    (hap : s5+s2 = 2*s7) (hne : s5 ≠ s2) :
    let L := low 8 1000000 n
    min (L 7) 684229 + min (L 5) 665785 + min (L 2) 430107 < 1749102 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s7) (j:=s5) (l:=s2) row49_2_valid row49_2_ready hn h7 h5 h2 d7 d5 d2 hap hne
    simp only [CostRow.value,row49_2] at ht
    exact ht

def row49_3 : CostRow :=
  ⟨7,5,2,80,100,150,686814,710069,458715,
   273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728,
   5418534192562371038926590882467829601293939810764337273872928469499951970414744144121751848612378589870902728486110687030604189787656551269483048238142753192299586240388794674930,
   305810,2062,1805570⟩

theorem row49_3_valid : row49_3.valid := by decide +kernel

theorem row49_3_ready : row49_3.ready :=
  ready49 (A:=51) (D:=1) (m:=19) (k:=31) row49_3_valid (by decide +kernel)

theorem row49_3_bound {n s7 s5 s2 : ℕ} (hn : 2^100000000 ≤ n)
    (h7 : s7 < 8) (h5 : s5 < 8) (h2 : s2 < 8)
    (d7 : top n 8 7 ∣ n-s7) (d5 : top n 8 5 ∣ n-s5) (d2 : top n 8 2 ∣ n-s2)
    (hap : s5+s2 = 2*s7) (hne : s5 ≠ s2) :
    let L := low 8 1000000 n
    min (L 7) 686814 + min (L 5) 710069 + min (L 2) 458715 < 1805570 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s7) (j:=s5) (l:=s2) row49_3_valid row49_3_ready hn h7 h5 h2 d7 d5 d2 hap hne
    simp only [CostRow.value,row49_3] at ht
    exact ht

def row49_4 : CostRow :=
  ⟨7,5,2,96,104,156,774442,693909,448275,
   573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656,
   2002486675812677918193927989385409755644705008168473176348018069001949314463849522957463009799052459726654188404112545845931300909866175141701279387063459049049375018602900497483943508165323940,
   287356,2363,1835674⟩

theorem row49_4_valid : row49_4.valid := by decide +kernel

theorem row49_4_ready : row49_4.ready :=
  ready49 (A:=55) (D:=3) (m:=21) (k:=31) row49_4_valid (by decide +kernel)

theorem row49_4_bound {n s7 s5 s2 : ℕ} (hn : 2^100000000 ≤ n)
    (h7 : s7 < 8) (h5 : s5 < 8) (h2 : s2 < 8)
    (d7 : top n 8 7 ∣ n-s7) (d5 : top n 8 5 ∣ n-s5) (d2 : top n 8 2 ∣ n-s2)
    (hap : s5+s2 = 2*s7) (hne : s5 ≠ s2) :
    let L := low 8 1000000 n
    min (L 7) 774442 + min (L 5) 693909 + min (L 2) 448275 < 1835674 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s7) (j:=s5) (l:=s2) row49_4_valid row49_4_ready hn h7 h5 h2 d7 d5 d2 hap hne
    simp only [CostRow.value,row49_4] at ht
    exact ht

end Erdos699.Peaks.Eight.AP
