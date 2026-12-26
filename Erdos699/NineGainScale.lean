module

public import Erdos699.NineGain111421
public import Erdos699.NineGainRows

/-!
# Varying the scale of the three-prime estimate

These rows share the common factor for direction (11, 14, 21).
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Gain

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3000000

def data3 : Three.Data :=
  make 33 42 63 230069 152750 1284089 641 156006 10791 2366594 585023 949493 919726

theorem checked3 : data3.gained 1284089 1000000 100000000 := by decide +kernel

theorem common3 : data3.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ data3.t by decide +kernel).trans hk)
    hs _ _ _

def cut3 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨585023,949493,0,919726⟩, 2366594⟩

theorem cut3_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut3.holds (levels n) :=
  row_holds data3 rfl rfl rfl (by decide +kernel) checked3 common3 hn hn9

def data4 : Three.Data :=
  make 33 42 63 230069 152750 1284089 658 151975 11161 2331287 569908 924962 895964

theorem checked4 : data4.gained 1284089 1000000 100000000 := by decide +kernel

theorem common4 : data4.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ data4.t by decide +kernel).trans hk)
    hs _ _ _

def cut4 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨569908,924962,0,895964⟩, 2331287⟩

theorem cut4_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut4.holds (levels n) :=
  row_holds data4 rfl rfl rfl (by decide +kernel) checked4 common4 hn hn9

def data5 : Three.Data :=
  make 33 42 63 230069 152750 1284089 662 151057 11249 2323243 566465 919374 890550

theorem checked5 : data5.gained 1284089 1000000 100000000 := by decide +kernel

theorem common5 : data5.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ data5.t by decide +kernel).trans hk)
    hs _ _ _

def cut5 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨566465,919374,0,890550⟩, 2323243⟩

theorem cut5_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut5.holds (levels n) :=
  row_holds data5 rfl rfl rfl (by decide +kernel) checked5 common5 hn hn9

def data6 : Three.Data :=
  make 33 42 63 230069 152750 1284089 664 150602 11293 2319258 564759 916604 887868

theorem checked6 : data6.gained 1284089 1000000 100000000 := by decide +kernel

theorem common6 : data6.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ data6.t by decide +kernel).trans hk)
    hs _ _ _

def cut6 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨564759,916604,0,887868⟩, 2319258⟩

theorem cut6_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut6.holds (levels n) :=
  row_holds data6 rfl rfl rfl (by decide +kernel) checked6 common6 hn hn9

def data7 : Three.Data :=
  make 33 42 63 230069 152750 1284089 665 150375 11315 2317274 563909 915226 886533

theorem checked7 : data7.gained 1284089 1000000 100000000 := by decide +kernel

theorem common7 : data7.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ data7.t by decide +kernel).trans hk)
    hs _ _ _

def cut7 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨563909,915226,0,886533⟩, 2317274⟩

theorem cut7_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut7.holds (levels n) :=
  row_holds data7 rfl rfl rfl (by decide +kernel) checked7 common7 hn hn9

def data8 : Three.Data :=
  make 33 42 63 230069 152750 1284089 666 150150 11337 2315296 563063 913852 885202

theorem checked8 : data8.gained 1284089 1000000 100000000 := by decide +kernel

theorem common8 : data8.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ data8.t by decide +kernel).trans hk)
    hs _ _ _

def cut8 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨563063,913852,0,885202⟩, 2315296⟩

theorem cut8_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut8.holds (levels n) :=
  row_holds data8 rfl rfl rfl (by decide +kernel) checked8 common8 hn hn9

def data9 : Three.Data :=
  make 33 42 63 230069 152750 1284089 674 148367 11515 2299685 556379 903005 874695

theorem checked9 : data9.gained 1284089 1000000 100000000 := by decide +kernel

theorem common9 : data9.commonGain 1284089 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111421 ((show 36231 ≤ data9.t by decide +kernel).trans hk)
    hs _ _ _

def cut9 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨556379,903005,0,874695⟩, 2299685⟩

theorem cut9_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut9.holds (levels n) :=
  row_holds data9 rfl rfl rfl (by decide +kernel) checked9 common9 hn hn9

end Erdos699.Peaks.Nine.Gain
