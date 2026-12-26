module

public import Erdos699.NineGain111818
public import Erdos699.NineGainRows

/-!
# Three-prime bounds for the permutation (3,0,2,1)

Each scale uses the same coefficient divisor for the three forms
in direction (11,18,18) and the identity 81 = 32 + 49.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Gain

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 6000000

def data84 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 627 159489 10507 2395772 693779 879692 967127

theorem checked84 : data84.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common84 : data84.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data84.t by decide +kernel).trans hk)
    hs _ _ _

def cut84 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨693779,879692,0,967127⟩, 2395772⟩

theorem cut84_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut84.holds (levels n) :=
  row_holds data84 rfl rfl rfl (by decide +kernel) checked84 common84 hn hn9

def data88 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 635 157480 10678 2378187 685039 868609 954942

theorem checked88 : data88.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common88 : data88.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data88.t by decide +kernel).trans hk)
    hs _ _ _

def cut88 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨685039,868609,0,954942⟩, 2378187⟩

theorem cut88_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut88.holds (levels n) :=
  row_holds data88 rfl rfl rfl (by decide +kernel) checked88 common88 hn hn9

def data96 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 651 153609 11024 2344315 668202 847261 931472

theorem checked96 : data96.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common96 : data96.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data96.t by decide +kernel).trans hk)
    hs _ _ _

def cut96 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨668202,847261,0,931472⟩, 2344315⟩

theorem cut96_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut96.holds (levels n) :=
  row_holds data96 rfl rfl rfl (by decide +kernel) checked96 common96 hn hn9

def data98 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 655 152671 11111 2336106 664122 842086 925784

theorem checked98 : data98.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common98 : data98.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data98.t by decide +kernel).trans hk)
    hs _ _ _

def cut98 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨664122,842086,0,925784⟩, 2336106⟩

theorem cut98_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut98.holds (levels n) :=
  row_holds data98 rfl rfl rfl (by decide +kernel) checked98 common98 hn hn9

def data99 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 657 152207 11155 2332039 662100 839523 922966

theorem checked99 : data99.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common99 : data99.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data99.t by decide +kernel).trans hk)
    hs _ _ _

def cut99 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨662100,839523,0,922966⟩, 2332039⟩

theorem cut99_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut99.holds (levels n) :=
  row_holds data99 rfl rfl rfl (by decide +kernel) checked99 common99 hn hn9

def data100 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 659 151745 11199 2327996 660091 836975 920164

theorem checked100 : data100.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common100 : data100.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data100.t by decide +kernel).trans hk)
    hs _ _ _

def cut100 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨660091,836975,0,920164⟩, 2327996⟩

theorem cut100_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut100.holds (levels n) :=
  row_holds data100 rfl rfl rfl (by decide +kernel) checked100 common100 hn hn9

def data102 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 663 150829 11287 2319984 656108 831926 914613

theorem checked102 : data102.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common102 : data102.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data102.t by decide +kernel).trans hk)
    hs _ _ _

def cut102 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨656108,831926,0,914613⟩, 2319984⟩

theorem cut102_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut102.holds (levels n) :=
  row_holds data102 rfl rfl rfl (by decide +kernel) checked102 common102 hn hn9

def data103 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 665 150375 11331 2316015 654135 829423 911862

theorem checked103 : data103.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common103 : data103.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data103.t by decide +kernel).trans hk)
    hs _ _ _

def cut103 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨654135,829423,0,911862⟩, 2316015⟩

theorem cut103_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut103.holds (levels n) :=
  row_holds data103 rfl rfl rfl (by decide +kernel) checked103 common103 hn hn9

def data104 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 667 149925 11375 2312069 652173 826936 909128

theorem checked104 : data104.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common104 : data104.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data104.t by decide +kernel).trans hk)
    hs _ _ _

def cut104 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨652173,826936,0,909128⟩, 2312069⟩

theorem cut104_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut104.holds (levels n) :=
  row_holds data104 rfl rfl rfl (by decide +kernel) checked104 common104 hn hn9

def data105 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 669 149476 11419 2308146 650224 824464 906410

theorem checked105 : data105.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common105 : data105.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data105.t by decide +kernel).trans hk)
    hs _ _ _

def cut105 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨650224,824464,0,906410⟩, 2308146⟩

theorem cut105_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut105.holds (levels n) :=
  row_holds data105 rfl rfl rfl (by decide +kernel) checked105 common105 hn hn9

def data106 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 671 149031 11463 2304247 648286 822007 903708

theorem checked106 : data106.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common106 : data106.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data106.t by decide +kernel).trans hk)
    hs _ _ _

def cut106 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨648286,822007,0,903708⟩, 2304247⟩

theorem cut106_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut106.holds (levels n) :=
  row_holds data106 rfl rfl rfl (by decide +kernel) checked106 common106 hn hn9

def data107 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 673 148588 11508 2300371 646359 819564 901023

theorem checked107 : data107.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common107 : data107.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data107.t by decide +kernel).trans hk)
    hs _ _ _

def cut107 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨646359,819564,0,901023⟩, 2300371⟩

theorem cut107_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut107.holds (levels n) :=
  row_holds data107 rfl rfl rfl (by decide +kernel) checked107 common107 hn hn9

def data108 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 675 148148 11552 2296518 644444 817136 898353

theorem checked108 : data108.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common108 : data108.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data108.t by decide +kernel).trans hk)
    hs _ _ _

def cut108 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨644444,817136,0,898353⟩, 2296518⟩

theorem cut108_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut108.holds (levels n) :=
  row_holds data108 rfl rfl rfl (by decide +kernel) checked108 common108 hn hn9

def data109 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 677 147710 11597 2292688 642540 814722 895699

theorem checked109 : data109.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common109 : data109.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data109.t by decide +kernel).trans hk)
    hs _ _ _

def cut109 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨642540,814722,0,895699⟩, 2292688⟩

theorem cut109_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut109.holds (levels n) :=
  row_holds data109 rfl rfl rfl (by decide +kernel) checked109 common109 hn hn9

def data110 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 679 147275 11641 2288881 640648 812322 893061

theorem checked110 : data110.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common110 : data110.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data110.t by decide +kernel).trans hk)
    hs _ _ _

def cut110 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨640648,812322,0,893061⟩, 2288881⟩

theorem cut110_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut110.holds (levels n) :=
  row_holds data110 rfl rfl rfl (by decide +kernel) checked110 common110 hn hn9

def data111 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 681 146842 11686 2285096 638766 809936 890438

theorem checked111 : data111.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common111 : data111.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data111.t by decide +kernel).trans hk)
    hs _ _ _

def cut111 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨638766,809936,0,890438⟩, 2285096⟩

theorem cut111_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut111.holds (levels n) :=
  row_holds data111 rfl rfl rfl (by decide +kernel) checked111 common111 hn hn9

def data112 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 683 146412 11731 2281332 636896 807565 887831

theorem checked112 : data112.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common112 : data112.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data112.t by decide +kernel).trans hk)
    hs _ _ _

def cut112 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨636896,807565,0,887831⟩, 2281332⟩

theorem cut112_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut112.holds (levels n) :=
  row_holds data112 rfl rfl rfl (by decide +kernel) checked112 common112 hn hn9

def data113 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 685 145985 11776 2277591 635036 805207 885238

theorem checked113 : data113.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common113 : data113.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data113.t by decide +kernel).trans hk)
    hs _ _ _

def cut113 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨635036,805207,0,885238⟩, 2277591⟩

theorem cut113_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut113.holds (levels n) :=
  row_holds data113 rfl rfl rfl (by decide +kernel) checked113 common113 hn hn9

def data114 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 687 145560 11821 2273872 633187 802863 882661

theorem checked114 : data114.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common114 : data114.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data114.t by decide +kernel).trans hk)
    hs _ _ _

def cut114 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨633187,802863,0,882661⟩, 2273872⟩

theorem cut114_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut114.holds (levels n) :=
  row_holds data114 rfl rfl rfl (by decide +kernel) checked114 common114 hn hn9

def data115 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 689 145137 11866 2270174 631349 800532 880099

theorem checked115 : data115.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common115 : data115.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data115.t by decide +kernel).trans hk)
    hs _ _ _

def cut115 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨631349,800532,0,880099⟩, 2270174⟩

theorem cut115_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut115.holds (levels n) :=
  row_holds data115 rfl rfl rfl (by decide +kernel) checked115 common115 hn hn9

def data116 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 691 144717 11911 2266498 629522 798215 877552

theorem checked116 : data116.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common116 : data116.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data116.t by decide +kernel).trans hk)
    hs _ _ _

def cut116 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨629522,798215,0,877552⟩, 2266498⟩

theorem cut116_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut116.holds (levels n) :=
  row_holds data116 rfl rfl rfl (by decide +kernel) checked116 common116 hn hn9

def data117 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 693 144300 11956 2262843 627705 795911 875019

theorem checked117 : data117.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common117 : data117.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data117.t by decide +kernel).trans hk)
    hs _ _ _

def cut117 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨627705,795911,0,875019⟩, 2262843⟩

theorem cut117_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut117.holds (levels n) :=
  row_holds data117 rfl rfl rfl (by decide +kernel) checked117 common117 hn hn9

def data118 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 695 143884 12001 2259209 625899 793621 872501

theorem checked118 : data118.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common118 : data118.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data118.t by decide +kernel).trans hk)
    hs _ _ _

def cut118 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨625899,793621,0,872501⟩, 2259209⟩

theorem cut118_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut118.holds (levels n) :=
  row_holds data118 rfl rfl rfl (by decide +kernel) checked118 common118 hn hn9

def data119 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 697 143472 12047 2255596 624103 791344 869998

theorem checked119 : data119.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common119 : data119.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data119.t by decide +kernel).trans hk)
    hs _ _ _

def cut119 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨624103,791344,0,869998⟩, 2255596⟩

theorem cut119_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut119.holds (levels n) :=
  row_holds data119 rfl rfl rfl (by decide +kernel) checked119 common119 hn hn9

def data120 : Three.Data :=
  make 33 54 54 254371 184893 41914731194 699 143061 12092 2252004 622317 789080 867508

theorem checked120 : data120.gained 41914731194 1000000 100000000 := by decide +kernel

theorem common120 : data120.commonGain 41914731194 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111818 ((show 59574 ≤ data120.t by decide +kernel).trans hk)
    hs _ _ _

def cut120 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨622317,789080,0,867508⟩, 2252004⟩

theorem cut120_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut120.holds (levels n) :=
  row_holds data120 rfl rfl rfl (by decide +kernel) checked120 common120 hn hn9

end Erdos699.Peaks.Nine.Gain
