module

public import Erdos699.EightAPEven

/-!
# Asymmetric exponents in the middle-seed comparison
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.MiddleTwo
open Slots Nine AP
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 200000
set_option maxRecDepth 16000

def middle0 : CostRow :=
  ⟨2,3,7,196,200,100,535519,866099,767036,
   150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994043838464,
   230339025023027727273026489563155058510689902709622430423930555691095614098071216084893879491645245703838356554161872366432831472778937974740008654616369446652134503808431246599844908483453872937881750244140625000000000000000000,
   273224,2911,2063619⟩

theorem middle0_valid : middle0.valid := by decide +kernel

theorem middle0_ready : middle0.ready :=
  ready8 (A:=106) (D:=6) (m:=36) (k:=64) middle0_valid (by decide +kernel)

theorem middle0_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 535519 + min (L 3) 866099 + min (L 7) 767036 < 2063619 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) middle0_valid middle0_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,middle0] at ht
    exact ht

def middle15 : CostRow :=
  ⟨2,3,7,144,120,60,549618,725937,642905,
   7410693711188236507108543040556026102609279018600996098525285376506440296955904,
   26349120844937106026801812989091871736760990531109060583363231716565834845551052889892760821235076346995692373952752865013619779557868752116572822128,
   381679,1397,1881850⟩

theorem middle15_valid : middle15.valid := by decide +kernel

theorem middle15_ready : middle15.ready :=
  ready8 (A:=69) (D:=9) (m:=21) (k:=39) middle15_valid (by decide +kernel)

theorem middle15_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 549618 + min (L 3) 725937 + min (L 7) 642905 < 1881850 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) middle15_valid middle15_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,middle15] at ht
    exact ht

def middle24 : CostRow :=
  ⟨2,3,7,178,120,60,626760,669702,593103,
   31082702275611665134711390509176302506278509424834232340028998555822468563283335970816,
   199447115752499287043149893194663460523972167505329834272301094607194769947211565331473626616578220162731091312829944014542635809781979953743091728384000000000,
   352112,1608,1851628⟩

theorem middle24_valid : middle24.valid := by decide +kernel

theorem middle24_ready : middle24.ready :=
  ready8 (A:=73) (D:=13) (m:=22) (k:=38) middle24_valid (by decide +kernel)

theorem middle24_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 626760 + min (L 3) 669702 + min (L 7) 593103 < 1851628 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) middle24_valid middle24_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,middle24] at ht
    exact ht

end Erdos699.Peaks.Eight.MiddleTwo
