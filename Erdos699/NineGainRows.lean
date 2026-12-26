module

public import Erdos699.NineGain
public import Erdos699.NineGain799
public import Erdos699.NineGain111620
public import Erdos699.NineCombineJoint

/-!
# Three strengthened rows from the identity 81 = 32 + 49

The three Padé bases follow the order 3, 2, 7. The row coordinates are
always 2, 3, 5, 7. Neither the 5-position nor a choice of sign is fixed.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Gain
open Combine

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

/-- The rational estimates are rounded up after division by the common factor. -/
def make (x y z M N L j t s C cap2 cap3 cap7 : ℕ) : Three.Data :=
  let A := 81
  let B := 32
  let D := 49
  let T := 1000
  let denE := (M-T*A)^y * (M-T*B)^z * T^x * L
  let denG := (N-T*D)^x * (N-T*A)^y * T^z * L
  let E := (D^(y+z)*M^(x+y+z) + denE - 1) / denE
  let G := (B^(x+y)*N^(z+x+y) + denG - 1) / denG
  ⟨⟨3,4,cap3⟩, ⟨2,5,cap2⟩, ⟨7,2,cap7⟩, x,y,z,T,M,N,E,G,2^j,t,s,C⟩

def row (u : Three.Data) : Row :=
  ⟨⟨1,1,0,1⟩, ⟨u.b.cap,u.a.cap,0,u.c.cap⟩, u.C⟩

theorem row_holds {n L : ℕ} (u : Three.Data)
    (ha : u.a.p = 3) (hb : u.b.p = 2) (hc : u.c.p = 7)
    (hC : 1000000 + u.b.cap ≤ u.C) (hr : u.gained L 1000000 100000000)
    (hcom : u.commonGain L) (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    (row u).holds (levels n) := by
  have hv := u.any_positions_gain ha hb hc hC hr hcom hn hn9
  clear hn
  unfold Three.Data.value at hv
  rw [ha, hb, hc] at hv
  simp only [row, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self,
    Nat.add_zero]
  rw [Nat.add_comm (min (low 9 1000000 n 2) u.b.cap)]
  exact hv

def data0 : Three.Data :=
  make 70 90 90 215287 191556 (2281285334^2) 1225 81632 36192 2284243 653061 828062 825018

theorem checked0 : data0.gained (2281285334^2) 1000000 100000000 := by decide +kernel

theorem common0 : data0.commonGain (2281285334^2) := by
  intro k s hk hs
  exact Fourteen.Factors.gain799_twice ((show 20000 ≤ data0.t by decide +kernel).trans hk)
    hs _ _ _

def cut0 : Row := ⟨⟨1,1,0,1⟩, ⟨653061,828062,0,825018⟩, 2284243⟩

theorem cut0_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut0.holds (levels n) :=
  row_holds data0 rfl rfl rfl (by decide +kernel) checked0 common0 hn hn9

def data1 : Three.Data :=
  make 33 48 60 243522 165337 1350636 649 154083 11080 2371576 624036 908483 934343

theorem checked1 : data1.gained 1350636 1000000 100000000 := by decide +kernel

theorem common1 : data1.commonGain 1350636 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111620 ((show 35460 ≤ data1.t by decide +kernel).trans hk)
    hs _ _ _

def cut1 : Row := ⟨⟨1,1,0,1⟩, ⟨624036,908483,0,934343⟩, 2371576⟩

theorem cut1_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut1.holds (levels n) :=
  row_holds data1 rfl rfl rfl (by decide +kernel) checked1 common1 hn hn9

def data2 : Three.Data :=
  make 33 48 60 243522 165337 1350636 670 149253 11544 2328587 604477 880009 905057

theorem checked2 : data2.gained 1350636 1000000 100000000 := by decide +kernel

theorem common2 : data2.commonGain 1350636 := by
  intro k s hk hs
  exact Fourteen.Factors.gain111620 ((show 35460 ≤ data2.t by decide +kernel).trans hk)
    hs _ _ _

def cut2 : Row := ⟨⟨1,1,0,1⟩, ⟨604477,880009,0,905057⟩, 2328587⟩

theorem cut2_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    cut2.holds (levels n) :=
  row_holds data2 rfl rfl rfl (by decide +kernel) checked2 common2 hn hn9

def rows : List Row := [cut0, cut1, cut2]

theorem rows_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    RowsHold (levels n) rows :=
  RowsHold.cons (cut0_holds hn hn9) <|
    RowsHold.cons (cut1_holds hn hn9) <|
      RowsHold.cons (cut2_holds hn hn9) (RowsHold.nil _)

end Erdos699.Peaks.Nine.Gain
